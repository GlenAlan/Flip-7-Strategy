import CardProofs.ModelR

/-!
# Free hits and forced draws in Model R

Two results the write-up first proved on paper, now checked for the encoded Model R of
`ModelR.lean`.

* `hit_optimal_of_free`: in every live state where you hold a Second Chance, or hold no
  number cards, hitting is an optimal action. The proof follows the paper: every card you
  can draw leaves your stay score at least where it was, so drawing once and then playing
  on is worth at least staying now. It uses the certificate theorems of `ModelR.lean`
  only to know that the table `V` is the optimal value and is at least the stay score;
  the card-by-card argument is checked by the kernel for every state at once.
* `forced_le_V`: being forced to hit `m` times (a Flip Three is `m = 3`; a forced draw
  stops early if the round ends) and then playing optimally is worth at most the
  optimal value. This rests on `DecProblem.forced_le_opt`, which holds in any finite
  decision problem.

Through `ModelR.check_all` these theorems inherit the one extra axiom of
`native_decide` (see `ModelR.lean`); `DecProblem.forced_le_opt` does not use it.
-/

open Finset

namespace CardProofs

namespace DecProblem

variable {σ α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι] (P : DecProblem σ α ι)

/-- Value when forced to take action `a` for `m` more moves (while moves are left), then
playing optimally. -/
def forced (a : α) : ℕ → ℕ → σ → ℚ
  | 0, n, s => P.opt n s
  | _ + 1, 0, s => P.payoff s
  | m + 1, n + 1, s => P.Q (forced a m n) s a

variable {P}

/-- **A forced action never helps.** Being made to take action `a` for `m` moves and
then playing optimally is worth at most the optimal value. -/
theorem forced_le_opt (a : α) : ∀ m n s, P.forced a m n s ≤ P.opt n s := by
  intro m
  induction m with
  | zero => intro n s; simp [forced]
  | succ m ih =>
    intro n s
    cases n with
    | zero => simp [forced, opt]
    | succ n =>
      change P.Q (P.forced a m n) s a ≤ P.opt (n + 1) s
      exact le_trans (Q_mono (ih n) s a) (Q_le_opt n s a)

end DecProblem

namespace ModelR

open DecProblem

/-! ### Bits of a hand -/

theorem one_shl (i : ℕ) : 1 <<< i = 2 ^ i := by simp [Nat.shiftLeft_eq]

theorem testBit_or_pow (m i k : ℕ) :
    (m ||| 2 ^ i).testBit k = (m.testBit k || decide (i = k)) := by
  rw [Nat.testBit_or, Nat.testBit_two_pow]

theorem popc_or (m i : ℕ) (hi : m.testBit i = false) :
    ∀ k, popc (m ||| 2 ^ i) k = popc m k + if i < k then 1 else 0
  | 0 => by simp [popc]
  | k + 1 => by
    rw [popc, popc, popc_or m i hi k, testBit_or_pow]
    by_cases hk : i = k
    · subst hk
      simp [hi]
    · have h1 : decide (i = k) = false := by simp [hk]
      rw [h1, Bool.or_false]
      split_ifs <;> omega

theorem nsum_or (m i : ℕ) (hi : m.testBit i = false) :
    ∀ k, nsum (m ||| 2 ^ i) k = nsum m k + if i < k then i else 0
  | 0 => by simp [nsum]
  | k + 1 => by
    rw [nsum, nsum, nsum_or m i hi k, testBit_or_pow]
    by_cases hk : i = k
    · subst hk
      simp [hi]
    · have h1 : decide (i = k) = false := by simp [hk]
      rw [h1, Bool.or_false]
      split_ifs <;> omega

theorem bsum_or (m i : ℕ) (hi : m.testBit i = false) :
    ∀ j, bsum (m ||| 2 ^ i) j = bsum m j + if 13 ≤ i ∧ i < 13 + j then 2 * (i - 12) else 0
  | 0 => by simp [bsum]
  | j + 1 => by
    rw [bsum, bsum, bsum_or m i hi j, testBit_or_pow]
    by_cases hk : i = 13 + j
    · subst hk
      simp [hi]
      omega
    · have h1 : decide (i = 13 + j) = false := by simp [hk]
      rw [h1, Bool.or_false]
      split_ifs <;> omega

theorem popc_mono (m : ℕ) : ∀ {j k}, j ≤ k → popc m j ≤ popc m k
  | j, 0, h => by rw [Nat.le_zero.mp h]
  | j, k + 1, h => by
    rcases Nat.lt_or_eq_of_le h with h' | h'
    · have := popc_mono m (Nat.le_of_lt_succ h')
      rw [popc]
      omega
    · rw [h']

theorem popc_pos (m i k : ℕ) (hb : m.testBit i = true) (hk : i < k) : 0 < popc m k := by
  have h1 : popc m (i + 1) ≤ popc m k := popc_mono m hk
  have h2 : popc m (i + 1) = popc m i + 1 := by rw [popc, hb]; rfl
  omega

/-- With `c` numbers among the first `k`, their sum is at most `c (2k - c - 1) / 2`. -/
theorem nsum_bound (m : ℕ) :
    ∀ k, 2 * nsum m k + popc m k * (popc m k + 1) ≤ 2 * popc m k * k
  | 0 => by simp [nsum, popc]
  | k + 1 => by
    have ih := nsum_bound m k
    rw [nsum, popc]
    split_ifs <;> nlinarith

theorem bsum_bound (m : ℕ) : ∀ j, bsum m j ≤ j * (j + 1)
  | 0 => by simp [bsum]
  | j + 1 => by
    have ih := bsum_bound m j
    rw [bsum]
    split_ifs <;> nlinarith

/-- A hand with at most six numbers scores at most 144, so staying lands on a state. -/
theorem score_le (m : ℕ) (h6 : numCount m ≤ 6) : score m ≤ 144 := by
  have hn := nsum_bound m 13
  have hb := bsum_bound m 5
  have hn' : nsum m 13 ≤ 57 := by
    unfold numCount at h6
    interval_cases (popc m 13) <;> omega
  unfold score
  have h7 : numCount m ≠ 7 := by omega
  rw [ite_eq_right h7]
  split_ifs <;> omega

/-- Adding a card to a hand of at most six numbers never lowers its score. -/
theorem score_le_or (m i : ℕ) (hi : m.testBit i = false) (h6 : numCount m ≤ 6) :
    score m ≤ score (m ||| 2 ^ i) := by
  unfold score numCount at *
  rw [nsum_or m i hi, bsum_or m i hi, popc_or m i hi, testBit_or_pow]
  have h7 : popc m 13 ≠ 7 := by omega
  rw [ite_eq_right h7]
  cases hm : m.testBit 18 <;> by_cases h18 : i = 18 <;> simp [h18] <;> split_ifs <;> omega

/-! ### The problem `P` -/

theorem P_p (s : Fin K) (a : Bool) (i : Fin 20) : P.p s a i = pr s.val a i.val := rfl

theorem P_next (s : Fin K) (a : Bool) (i : Fin 20) :
    P.next s a i = ⟨nxt s.val a i.val % K, Nat.mod_lt _ K_pos⟩ := rfl

theorem P_payoff (s : Fin K) : P.payoff s = (payoffN s.val : ℚ) := rfl

theorem rank_pos {s : ℕ} (ht : terminal s = false) : 0 < rank s := by
  simp [rank, ht]

theorem rank_zero {s : ℕ} (ht : terminal s = true) : rank s = 0 := by
  simp [rank, ht]

theorem live_lt {s : ℕ} (ht : terminal s = false) : s < KL ∧ numCount (s / 8) ≤ 6 := by
  simp only [terminal, Bool.or_eq_false_iff, decide_eq_false_iff_not] at ht
  omega

/-- The live slot of a hand reads back as that hand. -/
theorem payoffN_idx (m d h : ℕ) (hm : m < 2 ^ 19) (hd : d ≤ 3) (hh : h ≤ 1) :
    idx m d h < K ∧ payoffN (idx m d h) = score m := by
  unfold idx payoffN
  have hK : KL = 4194304 := by norm_num [KL]
  have h19 : (2 : ℕ) ^ 19 = 524288 := by norm_num
  constructor
  · unfold K
    omega
  · rw [ite_eq_right (by omega)]
    congr 1
    omega

/-- Staying is worth exactly your score. -/
theorem Q_stay (s : Fin K) (ht : terminal s.val = false) :
    P.Q V s false = (score (s.val / 8) : ℚ) := by
  obtain ⟨hs, h6⟩ := live_lt ht
  have hsc := score_le _ h6
  have hlt : KL + score (s.val / 8) < K := by unfold K; omega
  set t : Fin K := ⟨KL + score (s.val / 8), hlt⟩ with ht_def
  have hnext : ∀ i : Fin 20, P.next s false i = t := by
    intro i
    rw [P_next]
    apply Fin.ext
    simp only [nxt, ht, Bool.false_eq_true, ite_false, ht_def]
    exact Nat.mod_eq_of_lt hlt
  have htt : terminal t.val = true := by simp [terminal, ht_def]
  have hVt : V t = (score (s.val / 8) : ℚ) := by
    rw [(certificate_term t (rank_zero htt)).1, P_payoff]
    simp [payoffN, ht_def]
  unfold DecProblem.Q
  simp only [hnext, hVt, P_p, pr, ht, Bool.false_eq_true, ite_false]
  rw [Fin.sum_univ_succ]
  simp

/-- The table is never below the score you could bank by staying. -/
theorem payoffN_le_V (t : Fin K) : (payoffN t.val : ℚ) ≤ V t := by
  cases ht : terminal t.val
  · obtain ⟨hs, _⟩ := live_lt ht
    have hv := (certificate_live t (rank_pos ht)).1
    have hle : P.Q V t false ≤ V t := by
      rw [hv]
      exact Finset.le_sup' (P.Q V t) (mem_univ false)
    rw [Q_stay t ht] at hle
    simpa [payoffN, Nat.not_le.mpr hs] using hle
  · rw [(certificate_term t (rank_zero ht)).1, P_payoff]

theorem csum_eq (s : ℕ) : ∀ n, csum s n = ∑ i ∈ range n, count s i
  | 0 => by simp [csum]
  | n + 1 => by rw [csum, csum_eq s n, sum_range_succ]

theorem sum_count (s : ℕ) : ∑ i : Fin 20, (count s i.val : ℚ) = (deck s : ℚ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (count s i : ℚ)) 20, deck, csum_eq]
  push_cast
  rfl

theorem deck_pos (s : ℕ) : 0 < deck s := by
  have h12 : 11 ≤ count s 12 := by
    have h : count s 12 = 12 - (if (s / 8).testBit 12 then 1 else 0) := by
      simp [count, copies]
    rw [h]
    split <;> omega
  have hle : count s 12 ≤ deck s := by
    rw [deck, csum_eq]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le (count s i))
      (mem_range.mpr (by norm_num))
  omega

/-- **Every card you can draw leaves your stay score at least where it was**, when you
hold a Second Chance or no numbers. -/
theorem score_le_next (s : Fin K) (ht : terminal s.val = false)
    (hfree : s.val % 2 = 1 ∨ numCount (s.val / 8) = 0) (i : Fin 20)
    (hc : count s.val i.val ≠ 0) :
    score (s.val / 8) ≤ payoffN (nxt s.val true i.val % K) := by
  obtain ⟨hs, h6⟩ := live_lt ht
  have hK : KL = 4194304 := by norm_num [KL]
  have h19 : (2 : ℕ) ^ 19 = 524288 := by norm_num
  set m := s.val / 8 with hm_def
  have hm : m < 2 ^ 19 := by omega
  have hd : s.val % 8 / 2 ≤ 3 := by omega
  have hh : s.val % 2 ≤ 1 := by omega
  have hidx : idx m (s.val % 8 / 2) (s.val % 2) = s.val := by unfold idx; omega
  have hi20 := i.isLt
  -- Adding card `j` (not yet held) to the hand.
  have add : ∀ j, j < 19 → m.testBit j = false →
      score m ≤ payoffN (idx (m ||| 1 <<< j) (s.val % 8 / 2) (s.val % 2) % K) := by
    intro j hj hb
    rw [one_shl]
    have hm' : m ||| 2 ^ j < 2 ^ 19 :=
      Nat.or_lt_two_pow hm (Nat.pow_lt_pow_right (by norm_num) hj)
    obtain ⟨hlt, hp⟩ := payoffN_idx _ _ _ hm' hd hh
    rw [Nat.mod_eq_of_lt hlt, hp]
    exact score_le_or m j hb h6
  simp only [nxt, ht, Bool.false_eq_true, ite_false, ite_true, nextHit]
  rw [← hm_def]
  by_cases hnum : i.val < 13
  · rw [ite_eq_left hnum]
    cases hb : m.testBit i.val
    · rw [ite_eq_right (by simp)]
      exact add i.val (by omega) hb
    · rw [ite_eq_left rfl]
      have h1 : s.val % 2 = 1 := by
        rcases hfree with h | h
        · exact h
        · have := popc_pos m i.val 13 hb hnum
          unfold numCount at h
          omega
      rw [ite_eq_left h1]
      obtain ⟨hlt, hp⟩ := payoffN_idx m _ 0 hm hd (by norm_num)
      rw [Nat.mod_eq_of_lt hlt, hp]
  · rw [ite_eq_right hnum]
    by_cases hmod : i.val < 19
    · rw [ite_eq_left hmod]
      have hb : m.testBit i.val = false := by
        by_contra hb'
        simp only [Bool.not_eq_false] at hb'
        apply hc
        simp [count, hnum, hmod, ← hm_def, hb']
      exact add i.val hmod hb
    · rw [ite_eq_right hmod]
      have h19' : i.val = 19 := by omega
      have hd3 : s.val % 8 / 2 + 1 ≤ 3 := by
        have : count s.val i.val = 3 - s.val % 8 / 2 := by simp [count, hnum, hmod]
        omega
      obtain ⟨hlt, hp⟩ := payoffN_idx m _ 1 hm hd3 (by norm_num)
      rw [Nat.mod_eq_of_lt hlt, hp]

/-- Hitting is worth at least staying when you hold a Second Chance or no numbers. -/
theorem Q_stay_le_Q_hit (s : Fin K) (ht : terminal s.val = false)
    (hfree : s.val % 2 = 1 ∨ numCount (s.val / 8) = 0) :
    P.Q V s false ≤ P.Q V s true := by
  rw [Q_stay s ht]
  have hD : (0 : ℚ) < deck s.val := by exact_mod_cast deck_pos s.val
  have hterm : ∀ i : Fin 20, (count s.val i.val : ℚ) / deck s.val * score (s.val / 8) ≤
      P.p s true i * V (P.next s true i) := by
    intro i
    rw [P_p]
    simp only [pr, ht, Bool.false_eq_true, ite_false, ite_true]
    have hnn : (0 : ℚ) ≤ (count s.val i.val : ℚ) / deck s.val := by positivity
    by_cases hc : count s.val i.val = 0
    · simp [hc]
    · apply mul_le_mul_of_nonneg_left _ hnn
      calc (score (s.val / 8) : ℚ) ≤ payoffN (nxt s.val true i.val % K) := by
            exact_mod_cast score_le_next s ht hfree i hc
        _ ≤ V (P.next s true i) := by rw [P_next]; exact payoffN_le_V _
  have hsum : ∑ i : Fin 20, (count s.val i.val : ℚ) / deck s.val * score (s.val / 8) =
      score (s.val / 8) := by
    rw [← Finset.sum_mul, ← Finset.sum_div, sum_count, div_self hD.ne', one_mul]
  rw [← hsum]
  exact Finset.sum_le_sum fun i _ => hterm i

/-- **Free hits.** In every live Model R state where you hold a Second Chance, or hold no
number cards, hitting is an optimal action: with `n + 1` moves left (enough to finish the
round), hitting and then playing optimally attains the optimal value. -/
theorem hit_optimal_of_free (n : ℕ) (s : Fin K) (hn : rank s.val ≤ n + 1)
    (ht : terminal s.val = false) (hfree : s.val % 2 = 1 ∨ numCount (s.val / 8) = 0) :
    P.Q (P.opt n) s true = P.opt (n + 1) s := by
  obtain ⟨hv, hdec⟩ := certificate_live s (rank_pos ht)
  have hQ : ∀ a, P.Q (P.opt n) s a = P.Q V s a := by
    intro a
    unfold DecProblem.Q
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hp : P.p s a i = 0
    · simp [hp]
    · have := hdec a i hp
      rw [opt_eq_V n _ (by omega)]
  have hmax : V s = P.Q V s true := by
    rw [hv]
    refine le_antisymm (Finset.sup'_le _ _ fun a _ => ?_) (Finset.le_sup' _ (mem_univ true))
    cases a
    · exact Q_stay_le_Q_hit s ht hfree
    · exact le_rfl
  rw [hQ, ← hmax, opt_eq_V (n + 1) s hn]

/-- **A Flip Three never raises your expected round score.** Being made to hit `m` times
(three for a Flip Three; the forced draws stop if the round ends) and then playing
optimally is worth at most the optimal value. -/
theorem forced_le_V (m n : ℕ) (s : Fin K) (hn : rank s.val ≤ n) :
    P.forced true m n s ≤ V s := by
  rw [← opt_eq_V n s hn]
  exact forced_le_opt true m n s

end ModelR

end CardProofs
