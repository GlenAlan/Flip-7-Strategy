import CardProofs.Certificate

/-!
# The single-round model, solved and certified

**Model R** is one player's round with Freeze and Flip Three left out of the deck (they
are played on opponents), Second Chances in, at most one copy of each modifier, and a
duplicate thrown away with a Second Chance not tracked. A full deck then has 79 number
cards (one 0, `n` copies of each `n` from 1 to 12), the six modifiers `+2 +4 +6 +8 +10 x2`
and three Second Chances: 88 cards.

A state is the hand (13 number bits and 6 modifier bits), the number of Second Chances
drawn so far and whether one is held; or a finished round with its score. Hitting draws
a card in proportion to the copies left; staying banks the score. This is a
`DecProblem` with 4,194,476 states, two actions and 20 card types.

`table` is computed by one backward sweep (most cards first). `allOk` checks, for every
state, the conditions of `opt_eq_of_certificate`: the Bellman equation with exact
rational arithmetic, and that every move of positive probability lowers the rank. It
also checks that the start value lies in `(22.2317, 22.2318)`. `allOk = true` is
established by `native_decide`, which trusts the compiler: it adds one axiom saying that
the compiled check returned `true` (`#print axioms` lists it). Everything else is checked
by the kernel.

**Results.** The best expected score of a Model R round is `table start`, between 22.2317
and 22.2318 (it is 22.23177...) (`opt_start_bounds`); no policy does better
(`no_policy_beats`) and the greedy policy attains it (`greedy_attains`).
-/

namespace CardProofs

namespace ModelR

/-- Slots for live states: 2^19 hands times 8 (Second Chances drawn 0..3, one held). -/
def KL : ℕ := 2 ^ 19 * 8

/-- All states: live slots, then "round over with score `x`" for `x ≤ 171`. -/
def K : ℕ := KL + 172

theorem K_pos : 0 < K := by norm_num [K, KL]

/-- Set bits of `m` below bit `k`. -/
def popc (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => popc m k + if m.testBit k then 1 else 0

/-- Sum of the indices of the set bits of `m` below bit `k`. -/
def nsum (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => nsum m k + if m.testBit k then k else 0

/-- Bonus of the `+N` modifiers in a hand (bits 13 to 17 are `+2` to `+10`). -/
def bsum (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => bsum m j + if m.testBit (13 + j) then 2 * (j + 1) else 0

def numCount (m : ℕ) : ℕ := popc m 13
def modCount (m : ℕ) : ℕ := popc (m >>> 13) 6

/-- Round score of a hand: numbers (doubled with `x2`, bit 18), plus bonuses, plus 15
for seven numbers. -/
def score (m : ℕ) : ℕ :=
  nsum m 13 * (if m.testBit 18 then 2 else 1) + bsum m 5 + if numCount m = 7 then 15 else 0

/-- Copies of number `c` in a full deck. -/
def copies (c : ℕ) : ℕ := if c = 0 then 1 else c

/-- Live slot of hand `m`, `d` Second Chances drawn, holding one (`h = 1`) or not. -/
def idx (m d h : ℕ) : ℕ := m * 8 + d * 2 + h

def terminal (s : ℕ) : Bool := KL ≤ s || 7 ≤ numCount (s / 8)

def payoffN (s : ℕ) : ℕ := if KL ≤ s then s - KL else score (s / 8)

/-- Twice the cards that can still be drawn, plus the Second Chance held, plus one;
zero when the round is over. -/
def rank (s : ℕ) : ℕ :=
  if terminal s then 0
  else 2 * (16 - (numCount (s / 8) + modCount (s / 8) + s % 8 / 2)) + s % 2 + 1

/-- Copies left of card type `i` (13 numbers, 6 modifiers, Second Chance). -/
def count (s i : ℕ) : ℕ :=
  let m := s / 8
  if i < 13 then copies i - (if m.testBit i then 1 else 0)
  else if i < 19 then (if m.testBit i then 0 else 1)
  else 3 - s % 8 / 2

def csum (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => csum s i + count s i

/-- Cards left in the deck. -/
def deck (s : ℕ) : ℕ := csum s 20

/-- The state after drawing card type `i`. A duplicate uses up a held Second Chance
(the duplicate goes back, untracked) or ends the round with 0. -/
def nextHit (s i : ℕ) : ℕ :=
  let m := s / 8
  let d := s % 8 / 2
  let h := s % 2
  if i < 13 then
    if m.testBit i then (if h = 1 then idx m d 0 else KL) else idx (m ||| 1 <<< i) d h
  else if i < 19 then idx (m ||| 1 <<< i) d h
  else idx m (d + 1) 1

def pr (s : ℕ) (a : Bool) (i : ℕ) : ℚ :=
  if terminal s then (if i = 0 then 1 else 0)
  else if a then (count s i : ℚ) / (deck s : ℚ)
  else (if i = 0 then 1 else 0)

def nxt (s : ℕ) (a : Bool) (i : ℕ) : ℕ :=
  if terminal s then s else if a then nextHit s i else KL + score (s / 8)

/-- Model R as a decision problem: action `true` = hit, `false` = stay. -/
def P : DecProblem (Fin K) Bool (Fin 20) where
  payoff s := (payoffN s.val : ℚ)
  p s a i := pr s.val a i.val
  next s a i := ⟨nxt s.val a i.val % K, Nat.mod_lt _ K_pos⟩
  p_nonneg s a i := by
    unfold pr
    split_ifs <;> positivity

/-- Values of every state, by one backward sweep: hands in decreasing order (every
draw adds a bit), and within a hand more Second Chances drawn first and "not holding"
before "holding". -/
def buildTable : Array ℚ := Id.run do
  let mut t : Array ℚ := Array.replicate K 0
  for x in [0:172] do
    t := t.set! (KL + x) (x : ℚ)
  for k in [0:2 ^ 19] do
    let m := 2 ^ 19 - 1 - k
    for dd in [0:4] do
      let d := 3 - dd
      for h in [0:2] do
        let s := idx m d h
        if terminal s then
          t := t.set! s (payoffN s : ℚ)
        else
          let mut acc : ℚ := 0
          for i in [0:20] do
            let c := count s i
            if c ≠ 0 then
              acc := acc + (c : ℚ) * t[nextHit s i % K]!
          t := t.set! s (max (acc / (deck s : ℚ)) (score m : ℚ))
  return t

def table : Array ℚ := buildTable

def V (s : Fin K) : ℚ := table[s.val]!

/-- The start of a round: empty hand, no Second Chance drawn. -/
def start : Fin K := ⟨0, K_pos⟩

/-- The certificate conditions at one state. -/
def checkState (s : Fin K) : Bool :=
  if rank s.val = 0 then decide (V s = P.payoff s)
  else
    decide (V s = (Finset.univ : Finset Bool).sup' Finset.univ_nonempty (P.Q V s)) &&
      decide (∀ a : Bool, ∀ i : Fin 20, P.p s a i ≠ 0 → rank (P.next s a i).val < rank s.val)

def allOk : Bool :=
  allBelow (fun n => if h : n < K then checkState ⟨n, h⟩ else true) K &&
    decide ((222317 : ℚ) / 10000 < V start ∧ V start < 222318 / 10000)

-- `native_decide` is deliberate here: the kernel cannot evaluate a check over four
-- million states with exact fractions in reasonable time.
set_option linter.style.native false in
/-- The compiled check passes. -/
theorem allOk_true : allOk = true := by native_decide

theorem check_all (s : Fin K) : checkState s = true := by
  have h := allOk_true
  simp only [allOk, Bool.and_eq_true] at h
  have := allBelow_spec h.1 s.val s.isLt
  simpa [s.isLt] using this

theorem start_bounds : (222317 : ℚ) / 10000 < V start ∧ V start < 222318 / 10000 := by
  have h := allOk_true
  simp only [allOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem terminal_of_rank_zero {s : ℕ} (h : rank s = 0) : terminal s = true := by
  by_contra ht
  simp [rank, ht] at h

theorem certificate_term (s : Fin K) (h0 : rank s.val = 0) :
    V s = P.payoff s ∧ (∀ a i, P.next s a i = s) ∧ ∀ a, ∑ i, P.p s a i = 1 := by
  have hc := check_all s
  have ht := terminal_of_rank_zero h0
  simp only [checkState, h0, ite_true, decide_eq_true_eq] at hc
  refine ⟨hc, fun a i => ?_, fun a => ?_⟩
  · apply Fin.ext
    change nxt s.val a i.val % K = s.val
    simp only [nxt, ht, ite_true]
    exact Nat.mod_eq_of_lt s.isLt
  · change ∑ i : Fin 20, pr s.val a i.val = 1
    simp only [pr, ht, ite_true]
    rw [Fin.sum_univ_succ]
    simp

theorem certificate_live (s : Fin K) (hpos : 0 < rank s.val) :
    V s = (Finset.univ : Finset Bool).sup' Finset.univ_nonempty (P.Q V s) ∧
      ∀ a i, P.p s a i ≠ 0 → rank (P.next s a i).val < rank s.val := by
  have hc := check_all s
  simp only [checkState, Nat.pos_iff_ne_zero.mp hpos, ite_false, Bool.and_eq_true,
    decide_eq_true_eq] at hc
  exact hc

/-- **The table is the optimal value** from every state, given enough moves. -/
theorem opt_eq_V (n : ℕ) (s : Fin K) (hn : rank s.val ≤ n) : P.opt n s = V s :=
  DecProblem.opt_eq_of_certificate (P := P) V (fun s => rank s.val)
    certificate_term certificate_live n s hn

theorem rank_start : rank start.val = 33 := by
  simp [rank, terminal, start, numCount, modCount, popc, KL]

/-- **The best expected score of a Model R round lies between 22.2317 and 22.2318.** -/
theorem opt_start_bounds (n : ℕ) (hn : 33 ≤ n) :
    (222317 : ℚ) / 10000 < P.opt n start ∧ P.opt n start < 222318 / 10000 := by
  rw [opt_eq_V n start (by rw [rank_start]; exact hn)]
  exact start_bounds

/-- No policy does better than the table. -/
theorem no_policy_beats (π : DPolicy (Fin K) Bool) (n : ℕ) (hn : 33 ≤ n) :
    P.val π n start ≤ V start :=
  (DecProblem.val_le_opt π n start).trans (opt_eq_V n start (by rw [rank_start]; exact hn)).le

/-- The greedy policy for the backward-induction values attains it. -/
theorem greedy_attains (n : ℕ) (hn : 33 ≤ n) : P.val P.greedy n start = V start :=
  (DecProblem.val_greedy n start).trans (opt_eq_V n start (by rw [rank_start]; exact hn))

end ModelR

end CardProofs
