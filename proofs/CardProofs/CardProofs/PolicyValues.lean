import CardProofs.ModelRFacts

/-!
# The values of simple rules in the full round

`ModelR.lean` proves the value of the best policy with a table of exact fractions. Here a table of
whole numbers is enough. It holds the values times `10 ^ 10`, rounded down, and a general lemma
bounds the error: if a table satisfies the equation of a policy (or the Bellman equation) up to `ε`
at every state, it is within `rank * ε` of the true value (`val_near_of_certificate`,
`opt_near_of_certificate`). The rank of the first state is 33, so the error is at most 33 units in
the tenth decimal.

One compiled check (`allGood_true`) covers the best policy and the six rules of the table in the
paper: `lookAhead_bounds`, `thresholds_bounds`, `stop25_bounds`, `numbersRule_bounds`,
`steep_bounds`, `stop25plain_bounds` and, again, the best policy (`opt_bounds`). The loss of looking
one card ahead is between 0.030255 and 0.030257 points (`lookAhead_loss`).

Like `ModelR.lean` it trusts the compiler for the check over all 4,194,476 states. It does not use
the check of `ModelR.lean`.
-/

open Finset

namespace CardProofs

namespace DecProblem

variable {σ α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι] {P : DecProblem σ α ι}

/-- Two tables that differ by at most `δ` at every state that can follow give nearly the same
average. -/
theorem abs_Q_sub_le {f g : σ → ℚ} {s : σ} {a : α} {δ : ℚ} (hδ : 0 ≤ δ)
    (hsum : ∑ i, P.p s a i ≤ 1)
    (h : ∀ i, P.p s a i ≠ 0 → |f (P.next s a i) - g (P.next s a i)| ≤ δ) :
    |P.Q f s a - P.Q g s a| ≤ δ := by
  unfold Q
  rw [← Finset.sum_sub_distrib]
  calc |∑ i, (P.p s a i * f (P.next s a i) - P.p s a i * g (P.next s a i))|
      ≤ ∑ i, |P.p s a i * f (P.next s a i) - P.p s a i * g (P.next s a i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, P.p s a i * δ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (P.p_nonneg s a i)]
        by_cases h0 : P.p s a i = 0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_left (h i h0) (P.p_nonneg s a i)
    _ = (∑ i, P.p s a i) * δ := by rw [Finset.sum_mul]
    _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hsum hδ
    _ = δ := one_mul δ

/-- **An approximate certificate for a fixed policy.** -/
theorem val_near_of_certificate (π : σ → α) (T : σ → ℚ) (rank : σ → ℕ) {ε : ℚ} (hε : 0 ≤ ε)
    (hterm : ∀ s, rank s = 0 →
      T s = P.payoff s ∧ (∀ a i, P.next s a i = s) ∧ ∀ a, ∑ i, P.p s a i = 1)
    (hlive : ∀ s, 0 < rank s → |P.Q T s (π s) - T s| ≤ ε ∧ ∑ i, P.p s (π s) i ≤ 1 ∧
      ∀ i, P.p s (π s) i ≠ 0 → rank (P.next s (π s) i) < rank s) :
    ∀ n s, rank s ≤ n → |P.val (fun _ => π) n s - T s| ≤ rank s * ε := by
  intro n
  induction n with
  | zero =>
    intro s hs
    have h0 : rank s = 0 := Nat.le_zero.mp hs
    simp [val, (hterm s h0).1, h0]
  | succ n ih =>
    intro s hs
    rcases Nat.eq_zero_or_pos (rank s) with h0 | hpos
    · obtain ⟨_, hnext, hsum⟩ := hterm s h0
      have hQ : P.val (fun _ => π) (n + 1) s = P.val (fun _ => π) n s := by
        simp only [val, Q, hnext, ← Finset.sum_mul, hsum, one_mul]
      rw [hQ]
      exact ih s (by omega)
    · obtain ⟨hnear, hsum, hdec⟩ := hlive s hpos
      have hr : (1 : ℚ) ≤ rank s := by exact_mod_cast hpos
      have h1 : |P.Q (P.val (fun _ => π) n) s (π s) - P.Q T s (π s)| ≤ (rank s - 1) * ε := by
        refine abs_Q_sub_le (mul_nonneg (by linarith) hε) hsum fun i hi => ?_
        have hlt := hdec i hi
        refine (ih _ (by omega)).trans (mul_le_mul_of_nonneg_right ?_ hε)
        have : (rank (P.next s (π s) i) : ℚ) + 1 ≤ rank s := by exact_mod_cast hlt
        linarith
      change |P.Q (P.val (fun _ => π) n) s (π s) - T s| ≤ _
      calc |P.Q (P.val (fun _ => π) n) s (π s) - T s|
          ≤ |P.Q (P.val (fun _ => π) n) s (π s) - P.Q T s (π s)| + |P.Q T s (π s) - T s| :=
            abs_sub_le _ _ _
        _ ≤ (rank s - 1) * ε + ε := add_le_add h1 hnear
        _ = rank s * ε := by ring

/-- **An approximate certificate for the best policy.** -/
theorem opt_near_of_certificate (T : σ → ℚ) (rank : σ → ℕ) {ε : ℚ} (hε : 0 ≤ ε)
    (hterm : ∀ s, rank s = 0 →
      T s = P.payoff s ∧ (∀ a i, P.next s a i = s) ∧ ∀ a, ∑ i, P.p s a i = 1)
    (hlive : ∀ s, 0 < rank s →
      |(univ : Finset α).sup' univ_nonempty (P.Q T s) - T s| ≤ ε ∧
      ∀ a, ∑ i, P.p s a i ≤ 1 ∧ ∀ i, P.p s a i ≠ 0 → rank (P.next s a i) < rank s) :
    ∀ n s, rank s ≤ n → |P.opt n s - T s| ≤ rank s * ε := by
  intro n
  induction n with
  | zero =>
    intro s hs
    have h0 : rank s = 0 := Nat.le_zero.mp hs
    simp [opt, (hterm s h0).1, h0]
  | succ n ih =>
    intro s hs
    rcases Nat.eq_zero_or_pos (rank s) with h0 | hpos
    · obtain ⟨_, hnext, hsum⟩ := hterm s h0
      have hQ : P.opt (n + 1) s = P.opt n s := by
        have hQf : P.Q (P.opt n) s = fun _ => P.opt n s := by
          funext a
          simp only [Q, hnext, ← Finset.sum_mul, hsum a, one_mul]
        simp only [opt]
        rw [hQf]
        exact Finset.sup'_const _ _
      rw [hQ]
      exact ih s (by omega)
    · obtain ⟨hnear, hall⟩ := hlive s hpos
      have hr : (1 : ℚ) ≤ rank s := by exact_mod_cast hpos
      have hQ : ∀ a, |P.Q (P.opt n) s a - P.Q T s a| ≤ (rank s - 1) * ε := fun a => by
        refine abs_Q_sub_le (mul_nonneg (by linarith) hε) (hall a).1 fun i hi => ?_
        have hlt := (hall a).2 i hi
        refine (ih _ (by omega)).trans (mul_le_mul_of_nonneg_right ?_ hε)
        have : (rank (P.next s a i) : ℚ) + 1 ≤ rank s := by exact_mod_cast hlt
        linarith
      have hsup : |(univ : Finset α).sup' univ_nonempty (P.Q (P.opt n) s) -
          (univ : Finset α).sup' univ_nonempty (P.Q T s)| ≤ (rank s - 1) * ε := by
        rw [abs_le]
        constructor
        · have : (univ : Finset α).sup' univ_nonempty (P.Q T s) ≤
              (univ : Finset α).sup' univ_nonempty (P.Q (P.opt n) s) + (rank s - 1) * ε :=
            Finset.sup'_le _ _ fun a ha => by
              have h1 := (abs_le.1 (hQ a)).1
              have h2 := Finset.le_sup' (P.Q (P.opt n) s) ha
              linarith
          linarith
        · have : (univ : Finset α).sup' univ_nonempty (P.Q (P.opt n) s) ≤
              (univ : Finset α).sup' univ_nonempty (P.Q T s) + (rank s - 1) * ε :=
            Finset.sup'_le _ _ fun a ha => by
              have h1 := (abs_le.1 (hQ a)).2
              have h2 := Finset.le_sup' (P.Q T s) ha
              linarith
          linarith
      change |(univ : Finset α).sup' univ_nonempty (P.Q (P.opt n) s) - T s| ≤ _
      calc _ ≤ |(univ : Finset α).sup' univ_nonempty (P.Q (P.opt n) s) -
              (univ : Finset α).sup' univ_nonempty (P.Q T s)| +
            |(univ : Finset α).sup' univ_nonempty (P.Q T s) - T s| := abs_sub_le _ _ _
        _ ≤ (rank s - 1) * ε + ε := add_le_add hsup hnear
        _ = rank s * ε := by ring

end DecProblem

namespace ModelR

open DecProblem

/-! ### The rules -/

/-- Sum of the numbers held. -/
def numSum (s : ℕ) : ℕ := nsum (s / 8) 13

/-- Sum of the squares of the set bits of `m` below bit `k`. -/
def sqsum (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sqsum m k + if m.testBit k then k * k else 0

/-- The cards that can be drawn from `s`: copies left and the state they lead to, for the first
`k` of the 20 kinds of card. -/
def succs (s : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | i + 1 => (count s i, nextHit s i % K) :: succs s i

/-- The sum of (copies) * (value of the next state). -/
def total (f : ℕ → ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (c, n) :: l => total f l + c * f n

/-- **Look one card ahead**: draw iff the average score after one more card exceeds the score. -/
def lookAhead (s : ℕ) : Bool :=
  decide (score (s / 8) * deck s < total payoffN (succs s 20))

/-- Thresholds for two to six numbers: draw with a Second Chance, with fewer than two numbers, or
below the threshold. -/
def threshold (t2 t3 t4 t5 t6 : ℕ) (s : ℕ) : Bool :=
  s % 2 == 1 || decide (numSum s < match numCount (s / 8) with
    | 0 => 1000 | 1 => 1000 | 2 => t2 | 3 => t3 | 4 => t4 | 5 => t5 | _ => t6)

/-- The rule of the numbers-only round, `s (s - k) < 650 - Q`, and draw with a Second Chance. -/
def numbersRule (s : ℕ) : Bool :=
  let m := s / 8
  let k := numCount m - if m.testBit 0 then 1 else 0
  s % 2 == 1 || decide (numSum s * (numSum s - k) + sqsum m 13 < 650)

/-- The rules of the table: 0 is the best policy and is treated apart. -/
def rule (j s : ℕ) : Bool :=
  match j with
  | 1 => lookAhead s
  | 2 => threshold 23 24 25 27 35 s
  | 3 => threshold 25 25 25 25 25 s
  | 4 => numbersRule s
  | 5 => threshold 25 27 29 31 40 s
  | _ => decide (numSum s < 25)

/-! ### The table -/

/-- The values are stored times this number. -/
def S : ℕ := 10 ^ 10

/-- The entry of a live state `s` for rule `j`, from the entries of later states. `l` lists the
cards, `N` counts them and `stay` is the value of stopping. -/
def entry (t : Array ℕ) (s : ℕ) (l : List (ℕ × ℕ)) (N stay j : ℕ) : ℕ :=
  if j = 0 then max (total (fun n => t[7 * n]!) l / N) stay
  else if rule j s then total (fun n => t[7 * n + j]!) l / N else stay

def buildValues (hands : ℕ) : Array ℕ := Id.run do
  let mut t : Array ℕ := Array.replicate (7 * K) 0
  for x in [0:172] do
    for j in [0:7] do
      t := t.set! (7 * (KL + x) + j) (S * x)
  for k in [0:hands] do
    let m := 2 ^ 19 - 1 - k
    for dd in [0:4] do
      for h in [0:2] do
        let s := idx m (3 - dd) h
        if terminal s then
          for j in [0:7] do
            t := t.set! (7 * s + j) (S * payoffN s)
        else
          let l := succs s 20
          let N := deck s
          let stay := S * score m
          for j in [0:7] do
            let e := entry t s l N stay j
            t := t.set! (7 * s + j) e
  return t

/-- The table satisfies every equation at the state `s`, up to rounding, and every card leads to a
state of smaller rank. -/
def goodState (t : Array ℕ) (s : ℕ) : Bool :=
  if terminal s then allBelow (fun j => t[7 * s + j]! == S * payoffN s) 7
  else
    let l := succs s 20
    let N := deck s
    let stay := S * score (s / 8)
    let r := rank s
    allBelow (fun j => t[7 * s + j]! == entry t s l N stay j) 7 &&
      l.all fun x => x.1 == 0 || decide (rank x.2 < r)

def values : Array ℕ := buildValues (2 ^ 19)

/-- The entries of the first state, in units of the sixth decimal after rounding down. -/
def startOk (t : Array ℕ) (j lo : ℕ) : Bool :=
  decide (lo * 10 ^ 4 + 100 < t[j]! ∧ t[j]! + 100 < (lo + 1) * 10 ^ 4)

def allGood : Bool :=
  allBelow (goodState values) K && (startOk values 0 22231771 && startOk values 1 22201515 &&
    startOk values 2 22172906 && startOk values 3 22133291 && startOk values 4 22108328 &&
    startOk values 5 21749627 && startOk values 6 21017026)

-- `native_decide` is deliberate here, as in `ModelR.lean`.
set_option linter.style.native false in
/-- The compiled check passes. -/
theorem allGood_true : allGood = true := by native_decide

/-! ### From the check to the theorems -/

/-- The table as fractions. -/
def T (j : ℕ) (s : Fin K) : ℚ := (values[7 * s.val + j]! : ℚ) / S

theorem S_pos : (0 : ℚ) < S := by norm_num [S]

theorem good (s : Fin K) : goodState values s.val = true := by
  have h := allGood_true
  simp only [allGood, Bool.and_eq_true] at h
  exact allBelow_spec h.1 s.val s.isLt

theorem T_terminal (j : ℕ) (hj : j < 7) (s : Fin K) (ht : terminal s.val = true) :
    T j s = P.payoff s := by
  have h := good s
  simp only [goodState, ht, ite_true] at h
  have := allBelow_spec h j hj
  simp only [beq_iff_eq] at this
  have hS := S_pos.ne'
  rw [T, this, P_payoff]
  push_cast
  field_simp

theorem terminal_facts (s : Fin K) (ht : terminal s.val = true) :
    (∀ a i, P.next s a i = s) ∧ ∀ a, ∑ i, P.p s a i = 1 := by
  refine ⟨fun a i => ?_, fun a => ?_⟩
  · apply Fin.ext
    rw [P_next]
    simp only [nxt, ht, ite_true]
    exact Nat.mod_eq_of_lt s.isLt
  · simp only [P_p, pr, ht, ite_true]
    rw [Fin.sum_univ_succ]
    simp

theorem total_succs (f : ℕ → ℕ) (s : ℕ) :
    ∀ k, total f (succs s k) = ∑ i ∈ range k, count s i * f (nextHit s i % K)
  | 0 => by simp [total, succs]
  | k + 1 => by rw [succs, total, total_succs f s k, sum_range_succ]

theorem mem_succs (s : ℕ) {i : ℕ} : ∀ {k}, i < k → (count s i, nextHit s i % K) ∈ succs s k
  | 0, h => absurd h (Nat.not_lt_zero i)
  | k + 1, h => by
    rw [succs]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · exact List.mem_cons_of_mem _ (mem_succs s h)
    · rw [h]; exact List.mem_cons_self

/-- The value of drawing under a table `f`. -/
theorem Q_hit (f : ℕ → ℕ) (F : Fin K → ℚ) (c : ℚ) (hF : ∀ s : Fin K, F s = f s.val / c)
    (s : Fin K) (ht : terminal s.val = false) :
    P.Q F s true = total f (succs s.val 20) / deck s.val / c := by
  unfold DecProblem.Q
  rw [total_succs, ← Fin.sum_univ_eq_sum_range (fun i => count s.val i * f (nextHit s.val i % K))]
  push_cast
  rw [Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hF, P_p, P_next]
  simp only [pr, nxt, ht, Bool.false_eq_true, ite_false, ite_true]
  ring

theorem stay_next (s : Fin K) (ht : terminal s.val = false) :
    ∃ t : Fin K, terminal t.val = true ∧ P.payoff t = (score (s.val / 8) : ℚ) ∧
      ∀ i, P.next s false i = t := by
  obtain ⟨_, h6⟩ := live_lt ht
  have hsc := score_le _ h6
  have hlt : KL + score (s.val / 8) < K := by unfold K; omega
  refine ⟨⟨KL + score (s.val / 8), hlt⟩, by simp [terminal], by simp [P_payoff, payoffN], ?_⟩
  intro i
  rw [P_next]
  apply Fin.ext
  simp only [nxt, ht, Bool.false_eq_true, ite_false]
  exact Nat.mod_eq_of_lt hlt

theorem sum_p (s : Fin K) (ht : terminal s.val = false) (a : Bool) : ∑ i, P.p s a i = 1 := by
  have hD : (deck s.val : ℚ) ≠ 0 := by exact_mod_cast (deck_pos s.val).ne'
  cases a
  · simp only [P_p, pr, ht, Bool.false_eq_true, ite_false]
    rw [Fin.sum_univ_succ]
    simp
  · simp only [P_p, pr, ht, Bool.false_eq_true, ite_false, ite_true]
    rw [← Finset.sum_div, sum_count, div_self hD]

theorem Q_stay_eq (F : Fin K → ℚ) (hF : ∀ t : Fin K, terminal t.val = true → F t = P.payoff t)
    (s : Fin K) (ht : terminal s.val = false) : P.Q F s false = score (s.val / 8) := by
  obtain ⟨t, h1, h2, h3⟩ := stay_next s ht
  unfold DecProblem.Q
  simp only [h3, ← Finset.sum_mul, sum_p s ht, one_mul, hF t h1, h2]

theorem live_facts (s : Fin K) (ht : terminal s.val = false) :
    (∀ j < 7, values[7 * s.val + j]! =
      entry values s.val (succs s.val 20) (deck s.val) (S * score (s.val / 8)) j) ∧
    ∀ a i, P.p s a i ≠ 0 → rank (P.next s a i).val < rank s.val := by
  have h := good s
  simp only [goodState, ht, Bool.false_eq_true, ite_false, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  refine ⟨fun j hj => by simpa using allBelow_spec h.1 j hj, fun a i hp => ?_⟩
  cases a
  · obtain ⟨t, h1, _, h3⟩ := stay_next s ht
    rw [h3, rank_zero h1]
    exact rank_pos ht
  · rw [P_p] at hp
    simp only [pr, ht, Bool.false_eq_true, ite_false, ite_true] at hp
    have hc : count s.val i.val ≠ 0 := fun h0 => hp (by simp [h0])
    have := (h.2 _ (mem_succs s.val i.isLt)).resolve_left hc
    rw [P_next]
    simpa only [nxt, ht, Bool.false_eq_true, ite_false, ite_true] using this

/-- Rounding down changes an average by less than one unit. -/
theorem round_near (q N : ℕ) (hN : 0 < N) : |(q : ℚ) / N / S - ((q / N : ℕ) : ℚ) / S| ≤ 1 / S := by
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  have h1 : ((q / N : ℕ) : ℚ) ≤ q / N := Nat.cast_div_le
  have h2 : (q : ℚ) / N < ((q / N : ℕ) : ℚ) + 1 := by
    rw [div_lt_iff₀ hN']
    have := Nat.lt_mul_div_succ q hN
    have : q < (q / N + 1) * N := by rw [mul_comm]; exact this
    exact_mod_cast this
  rw [← sub_div, abs_div, abs_of_pos S_pos, abs_of_nonneg (sub_nonneg.2 h1)]
  exact div_le_div_of_nonneg_right (by linarith) S_pos.le

theorem T_stay (s : Fin K) : ((S * score (s.val / 8) : ℕ) : ℚ) / S = score (s.val / 8) := by
  have := S_pos.ne'
  push_cast
  field_simp

/-- The value of each rule is within 33 units of the tenth decimal of its table. -/
theorem val_near (j : ℕ) (h0 : j ≠ 0) (hj : j < 7) (n : ℕ) (s : Fin K) (hn : rank s.val ≤ n) :
    |P.val (fun _ s => rule j s.val) n s - T j s| ≤ rank s.val * (1 / S) := by
  refine val_near_of_certificate (fun s : Fin K => rule j s.val) (T j) (fun s => rank s.val)
    (div_nonneg zero_le_one S_pos.le) (fun s h => ?_) (fun s h => ?_) n s hn
  · have ht := terminal_of_rank_zero h
    exact ⟨T_terminal j hj s ht, terminal_facts s ht⟩
  · have ht : terminal s.val = false := by
      by_contra hc
      rw [rank_zero (by simpa using hc)] at h
      exact absurd h (lt_irrefl 0)
    obtain ⟨he, hr⟩ := live_facts s ht
    refine ⟨?_, (sum_p s ht _).le, hr _⟩
    have hT : T j s = _ := congrArg (fun x : ℕ => (x : ℚ) / S) (he j hj)
    rw [hT]
    simp only [entry, h0, ite_false]
    cases hd : rule j s.val
    · simp only [Bool.false_eq_true, ite_false]
      rw [Q_stay_eq (T j) (fun t h => T_terminal j hj t h) s ht, T_stay, sub_self, abs_zero]
      exact div_nonneg zero_le_one S_pos.le
    · simp only [ite_true]
      rw [Q_hit (fun n => values[7 * n + j]!) (T j) S (fun _ => rfl) s ht]
      exact round_near _ _ (deck_pos s.val)

/-- The optimal value is within 33 units of the tenth decimal of its table. -/
theorem opt_near (n : ℕ) (s : Fin K) (hn : rank s.val ≤ n) :
    |P.opt n s - T 0 s| ≤ rank s.val * (1 / S) := by
  refine opt_near_of_certificate (T 0) (fun s => rank s.val)
    (div_nonneg zero_le_one S_pos.le) (fun s h => ?_) (fun s h => ?_) n s hn
  · have ht := terminal_of_rank_zero h
    exact ⟨T_terminal 0 (by norm_num) s ht, terminal_facts s ht⟩
  · have ht : terminal s.val = false := by
      by_contra hc
      rw [rank_zero (by simpa using hc)] at h
      exact absurd h (lt_irrefl 0)
    obtain ⟨he, hr⟩ := live_facts s ht
    refine ⟨?_, fun a => ⟨(sum_p s ht a).le, hr a⟩⟩
    have hT : T 0 s = _ := congrArg (fun x : ℕ => (x : ℚ) / S) (he 0 (by norm_num))
    have hsup : (univ : Finset Bool).sup' univ_nonempty (P.Q (T 0) s) =
        max (P.Q (T 0) s true) (P.Q (T 0) s false) := by
      refine le_antisymm (Finset.sup'_le _ _ fun a _ => ?_) (max_le ?_ ?_)
      · cases a
        · exact le_max_right _ _
        · exact le_max_left _ _
      · exact Finset.le_sup' _ (mem_univ _)
      · exact Finset.le_sup' _ (mem_univ _)
    rw [hsup, hT]
    simp only [entry, ite_true]
    rw [Q_stay_eq (T 0) (fun t h => T_terminal 0 (by norm_num) t h) s ht,
      Q_hit (fun n => values[7 * n]!) (T 0) S (fun _ => rfl) s ht, Nat.cast_max,
      ← max_div_div_right S_pos.le, T_stay]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    exact round_near _ _ (deck_pos s.val)

theorem bounds_of_near {x t : ℚ} {a lo : ℕ} (h : |x - t| ≤ 33 * (1 / S)) (ht : t = (a : ℚ) / S)
    (hs : lo * 10 ^ 4 + 100 < a ∧ a + 100 < (lo + 1) * 10 ^ 4) :
    (lo : ℚ) / 10 ^ 6 < x ∧ x < (lo + 1) / 10 ^ 6 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have h3 : ((lo * 10 ^ 4 + 100 : ℕ) : ℚ) < a := by exact_mod_cast hs.1
  have h4 : ((a + 100 : ℕ) : ℚ) < ((lo + 1) * 10 ^ 4 : ℕ) := by exact_mod_cast hs.2
  push_cast at h3 h4
  have hS : (S : ℚ) = 10 ^ 10 := by norm_num [S]
  rw [ht, hS] at h1 h2
  constructor <;> linarith

theorem rank_start_cast : ((rank start.val : ℕ) : ℚ) = 33 := by rw [rank_start]; norm_num

theorem rule_bounds (j lo : ℕ) (h0 : j ≠ 0) (hj : j < 7) (hs : startOk values j lo = true) (n : ℕ)
    (hn : 33 ≤ n) : (lo : ℚ) / 10 ^ 6 < P.val (fun _ s => rule j s.val) n start ∧
      P.val (fun _ s => rule j s.val) n start < (lo + 1) / 10 ^ 6 := by
  have h := val_near j h0 hj n start (by rw [rank_start]; exact hn)
  rw [rank_start_cast] at h
  refine bounds_of_near (a := values[j]!) h ?_ (of_decide_eq_true hs)
  simp [T, start]

theorem start_checks : startOk values 0 22231771 = true ∧ startOk values 1 22201515 = true ∧
    startOk values 2 22172906 = true ∧ startOk values 3 22133291 = true ∧
    startOk values 4 22108328 = true ∧ startOk values 5 21749627 = true ∧
    startOk values 6 21017026 = true := by
  have h := allGood_true
  simp only [allGood, Bool.and_eq_true] at h
  tauto

/-! ### The results -/

/-- `lookAhead` is the one-card look-ahead rule of the problem: in a live state it draws iff one
draw and then stopping has a higher expected score than stopping at once. -/
theorem lookAhead_iff (s : Fin K) (ht : terminal s.val = false) :
    lookAhead s.val = true ↔ P.Q P.payoff s false < P.Q P.payoff s true := by
  have hD : (0 : ℚ) < deck s.val := by exact_mod_cast deck_pos s.val
  rw [Q_stay_eq P.payoff (fun _ _ => rfl) s ht,
    Q_hit payoffN P.payoff 1 (fun s => by rw [P_payoff, div_one]) s ht, div_one, lt_div_iff₀ hD,
    lookAhead, decide_eq_true_eq]
  exact_mod_cast Iff.rfl

/-- **The best expected score of the full round**, again: between 22.231771 and 22.231772. -/
theorem opt_bounds (n : ℕ) (hn : 33 ≤ n) :
    (22231771 : ℚ) / 10 ^ 6 < P.opt n start ∧ P.opt n start < 22231772 / 10 ^ 6 := by
  have h := opt_near n start (by rw [rank_start]; exact hn)
  rw [rank_start_cast] at h
  have := bounds_of_near (a := values[0]!) (lo := 22231771) h (by simp [T, start])
    (of_decide_eq_true start_checks.1)
  norm_num at this ⊢
  exact this

/-- **Looking one card ahead** is worth between 22.201515 and 22.201516. -/
theorem lookAhead_bounds (n : ℕ) (hn : 33 ≤ n) :
    (22201515 : ℚ) / 10 ^ 6 < P.val (fun _ s => lookAhead s.val) n start ∧
      P.val (fun _ s => lookAhead s.val) n start < 22201516 / 10 ^ 6 := by
  have := rule_bounds 1 22201515 (by norm_num) (by norm_num) start_checks.2.1 n hn
  norm_num at this ⊢
  exact this

/-- **The price of looking only one card ahead** is between 0.030255 and 0.030257 points. -/
theorem lookAhead_loss (n : ℕ) (hn : 33 ≤ n) :
    (30255 : ℚ) / 10 ^ 6 < P.opt n start - P.val (fun _ s => lookAhead s.val) n start ∧
      P.opt n start - P.val (fun _ s => lookAhead s.val) n start < 30257 / 10 ^ 6 := by
  obtain ⟨h1, h2⟩ := opt_bounds n hn
  obtain ⟨h3, h4⟩ := lookAhead_bounds n hn
  constructor <;> linarith

/-- **Thresholds 23, 24, 25, 27, 35** are worth between 22.172906 and 22.172907. -/
theorem thresholds_bounds (n : ℕ) (hn : 33 ≤ n) :
    (22172906 : ℚ) / 10 ^ 6 < P.val (fun _ s => threshold 23 24 25 27 35 s.val) n start ∧
      P.val (fun _ s => threshold 23 24 25 27 35 s.val) n start < 22172907 / 10 ^ 6 := by
  have := rule_bounds 2 22172906 (by norm_num) (by norm_num) start_checks.2.2.1 n hn
  norm_num at this ⊢
  exact this

/-- **One threshold of 25** is worth between 22.133291 and 22.133292. -/
theorem stop25_bounds (n : ℕ) (hn : 33 ≤ n) :
    (22133291 : ℚ) / 10 ^ 6 < P.val (fun _ s => threshold 25 25 25 25 25 s.val) n start ∧
      P.val (fun _ s => threshold 25 25 25 25 25 s.val) n start < 22133292 / 10 ^ 6 := by
  have := rule_bounds 3 22133291 (by norm_num) (by norm_num) start_checks.2.2.2.1 n hn
  norm_num at this ⊢
  exact this

/-- **The rule of the numbers-only round** is worth between 22.108328 and 22.108329. -/
theorem numbersRule_bounds (n : ℕ) (hn : 33 ≤ n) :
    (22108328 : ℚ) / 10 ^ 6 < P.val (fun _ s => numbersRule s.val) n start ∧
      P.val (fun _ s => numbersRule s.val) n start < 22108329 / 10 ^ 6 := by
  have := rule_bounds 4 22108328 (by norm_num) (by norm_num) start_checks.2.2.2.2.1 n hn
  norm_num at this ⊢
  exact this

/-- **Thresholds 27, 29, 31, 40** for three to six numbers. With two numbers the sum is below 25, so
the rule draws. -/
theorem steep_bounds (n : ℕ) (hn : 33 ≤ n) :
    (21749627 : ℚ) / 10 ^ 6 < P.val (fun _ s => threshold 25 27 29 31 40 s.val) n start ∧
      P.val (fun _ s => threshold 25 27 29 31 40 s.val) n start < 21749628 / 10 ^ 6 := by
  have := rule_bounds 5 21749627 (by norm_num) (by norm_num) start_checks.2.2.2.2.2.1 n hn
  norm_num at this ⊢
  exact this

/-- **One threshold of 25, without using a Second Chance to draw.** -/
theorem stop25plain_bounds (n : ℕ) (hn : 33 ≤ n) :
    (21017026 : ℚ) / 10 ^ 6 < P.val (fun _ s => decide (numSum s.val < 25)) n start ∧
      P.val (fun _ s => decide (numSum s.val < 25)) n start < 21017027 / 10 ^ 6 := by
  have := rule_bounds 6 21017026 (by norm_num) (by norm_num) start_checks.2.2.2.2.2.2 n hn
  norm_num at this ⊢
  exact this

end ModelR

end CardProofs

