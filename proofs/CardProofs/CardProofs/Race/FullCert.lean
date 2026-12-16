import CardProofs.Race.FullRound

/-!
# The checks for the full round are sound
-/

open Finset

namespace FullRound

open CardProofs CardProofs.ModelR Race

/-! ### The distribution -/

theorem KL_even : KL % 2 = 0 := by norm_num [KL]

theorem order_lt {i : ℕ} (h : i < KL) : order i < KL := by
  have := KL_even
  unfold order
  split_ifs <;> omega

theorem size_sweep (pol : ℕ → Bool) : ∀ n i A, (sweep pol n i A).size = A.size
  | 0, _, _ => rfl
  | n + 1, i, A => by rw [sweep, size_sweep pol n, size_visit]

theorem dot_sweep (G : Good) (π : Fin K → Bool) (x : ℕ) (pol : ℕ → Bool)
    (hpol : ∀ s : Fin K, terminal s.val = false → pol s.val = π s) : ∀ n i A, i + n ≤ KL →
    A.size = K → dot (prob π x) (sweep pol n i A) ≤ dot (prob π x) A
  | 0, _, _, _, _ => le_rfl
  | n + 1, i, A, h, hA => by
    rw [sweep]
    exact (dot_sweep G π x pol hpol n (i + 1) _ (by omega) (by rw [size_visit, hA])).trans
      (dot_visit G π x pol hpol _ (order_lt (by omega)) A hA)

theorem round_prob (G : Good) (π : Fin K → Bool) (x : ℕ) :
    (round π x).toReal = (prob π x 0 : ℝ) := by
  unfold round
  rw [play_toReal, W_stable G (ind x) π _ start rfl 33 rank_start']
  simp only [prob, K_pos, dite_true]
  rfl

theorem rd_replicate (N s : ℕ) : rd (Array.replicate N 0) s = 0 := by
  by_cases h : s < N <;> simp [rd, Array.getD, h]

theorem dot_start (u : ℕ → ℚ) (N D : ℕ) (hN : 0 < N) :
    dot u ((Array.replicate N 0).modify 0 fun _ => D) = D * u 0 := by
  rw [dot_modify _ _ _ _ (by simpa using hN), rd_replicate, Nat.cast_zero, sub_zero]
  have : dot u (Array.replicate N 0) = 0 := by
    unfold dot
    exact sum_eq_zero fun s _ => by rw [rd_replicate]; simp
  rw [this, zero_add]

theorem size_start (N D : ℕ) : ((Array.replicate N 0).modify 0 fun _ => D).size = N := by simp

theorem size_hist (pol : ℕ → Bool) (D : ℕ) : (hist pol D).size = K := by
  unfold hist
  rw [size_sweep, size_start]

theorem dot_hist (G : Good) (π : Fin K → Bool) (pol : ℕ → Bool) (D : ℕ)
    (hpol : ∀ s : Fin K, terminal s.val = false → pol s.val = π s) (x : ℕ) :
    dot (prob π x) (hist pol D) ≤ D * prob π x 0 := by
  unfold hist
  rw [← dot_start _ K D K_pos]
  exact dot_sweep G π x pol hpol KL 0 _ (by omega) (size_start K D)

theorem hist_le (G : Good) (π : Fin K → Bool) (pol : ℕ → Bool) (D : ℕ)
    (hpol : ∀ s : Fin K, terminal s.val = false → pol s.val = π s) (x : ℕ) (hx : x < 172) :
    (rd (hist pol D) (KL + x) : ℝ) ≤ D * (round π x).toReal := by
  have h1 := dot_hist G π pol D hpol x
  have h2 : (rd (hist pol D) (KL + x) : ℚ) ≤ dot (prob π x) (hist pol D) := by
    have hlt : KL + x < K := by unfold K; omega
    have hs := size_hist pol D
    have h3 : prob π x (KL + x) = 1 := by
      have := prob_term π x (done x hx) (terminal_done x hx)
      simpa [payoffN, done] using this
    unfold dot
    calc (rd (hist pol D) (KL + x) : ℚ) = rd (hist pol D) (KL + x) * prob π x (KL + x) := by
          rw [h3, mul_one]
      _ ≤ _ := single_le_sum (f := fun s => (rd (hist pol D) s : ℚ) * prob π x s)
          (fun s _ => mul_nonneg (Nat.cast_nonneg _) (prob_nonneg π x s))
          (mem_range.2 (by rw [hs]; exact hlt))
  rw [round_prob G]
  exact_mod_cast h2.trans h1

/-- Lower bounds for all probabilities that add up to 1 are the probabilities. -/
theorem eq_of_le (p : PMF ℕ) (L : List ℕ) (D : ℕ) (hD : 0 < D) (hsum : L.sum = D)
    (h : ∀ x < L.length, (L.getD x 0 : ℝ) ≤ D * (p x).toReal) (x : ℕ) :
    (p x).toReal * D = L.getD x 0 := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hp : ∀ s : Finset ℕ, ∑ x ∈ s, (p x).toReal ≤ 1 := by
    intro s
    rw [← ENNReal.toReal_sum fun x _ => p.apply_ne_top x]
    have := sum_le_tsum (f := p) s
    rw [p.tsum_coe] at this
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top this
  have hs : ∑ x ∈ range L.length, (L.getD x 0 : ℝ) = D := by
    rw [← hsum, ← Fin.sum_univ_getElem L, ← Fin.sum_univ_eq_sum_range (fun i => (L.getD i 0 : ℝ))]
    push_cast
    exact sum_congr rfl fun i _ => by simp
  have hle : ∀ x ∈ range L.length, (L.getD x 0 : ℝ) ≤ D * (p x).toReal :=
    fun x hx => h x (mem_range.1 hx)
  have h1 : ∑ x ∈ range L.length, (D : ℝ) * (p x).toReal ≤ D := by
    rw [← mul_sum]; exact mul_le_of_le_one_right hD'.le (hp _)
  have h2 := (sum_eq_sum_iff_of_le hle).1 (le_antisymm (sum_le_sum hle) (hs ▸ h1))
  by_cases hx : x < L.length
  · rw [h2 x (mem_range.2 hx), mul_comm]
  · rw [List.getD_eq_default _ _ (by omega), Nat.cast_zero, mul_eq_zero]
    left
    have h3 : ∑ y ∈ range L.length, (p y).toReal = 1 := by
      have : (D : ℝ) * ∑ y ∈ range L.length, (p y).toReal = D * 1 := by
        rw [mul_sum, ← sum_congr rfl h2, hs, mul_one]
      exact mul_left_cancel₀ hD'.ne' this
    have h4 := hp (insert x (range L.length))
    rw [sum_insert (by simpa using hx), h3] at h4
    have h5 : 0 ≤ (p x).toReal := ENNReal.toReal_nonneg
    linarith

theorem round_eq (G : Good) (π : Fin K → Bool) (pol : ℕ → Bool) (D : ℕ) (hD : 0 < D) (L : List ℕ)
    (hpol : ∀ s : Fin K, terminal s.val = false → pol s.val = π s) (h : histOk pol D L = true)
    (x : ℕ) : (round π x).toReal * D = L.getD x 0 := by
  simp only [histOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine eq_of_le _ L D hD h3 (fun x hx => ?_) x
  rw [← h1 x (by omega)]
  exact hist_le G π pol D hpol x (by omega)

/-! ### The optimal policy -/

/-- `∑ i < n, (copies of card i) * T[state after card i]`. -/
def acc (T : Array ℕ) (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    let c := count s i
    if c = 0 then acc T s i else acc T s i + c * rd T (nextHit s i % K)

/-- Fill the two tables for `n` states, the last ones first. -/
def fill (S : ℕ) : ℕ → Array ℕ → Array ℕ → Array ℕ × Array ℕ
  | 0, lo, hi => (lo, hi)
  | n + 1, lo, hi =>
    let s := order n
    if terminal s then
      let v := payoffN s * S
      fill S n (lo.modify s fun _ => v) (hi.modify s fun _ => v)
    else
      let d := deck s
      let v := score (s / 8) * S
      let a := max (acc lo s 20 / d) v
      let b := max ((acc hi s 20 + d - 1) / d) v
      fill S n (lo.modify s fun _ => a) (hi.modify s fun _ => b)

/-- Lower and upper bounds for the optimal value of every state, times `S`. -/
def table (S : ℕ) : Array ℕ × Array ℕ :=
  let init := Array.ofFn fun s : Fin K => if KL ≤ s.val then (s.val - KL) * S else 0
  fill S KL init init

/-- The optimal policy, from the lower bounds. -/
def rhoN (S : ℕ) (lo : Array ℕ) (s : ℕ) : Bool :=
  decide (score (s / 8) * S * deck s < acc lo s 20)

/-- What has to be checked at the state `s`. -/
def stateOk (S : ℕ) (lo hi : Array ℕ) (s : ℕ) : Bool :=
  if terminal s then decide (rd lo s ≤ payoffN s * S) && decide (payoffN s * S ≤ rd hi s)
  else
    let a := acc lo s 20
    let b := acc hi s 20
    let d := deck s
    let v := score (s / 8) * S * d
    let r := rank s
    decide (rd lo s * d ≤ max a v) && decide (max b v ≤ rd hi s * d) &&
      (decide (v < a) || decide (b ≤ v)) && decide (score (s / 8) < 172) &&
      (List.range 20).all fun i => count s i == 0 || decide (rank (nextHit s i % K) < r)

def tableOk (S : ℕ) (T : Array ℕ × Array ℕ) : Bool := allBelow (stateOk S T.1 T.2) K

section

variable {S : ℕ} {T : Array ℕ × Array ℕ}

theorem good (h : tableOk S T = true) : Good := by
  intro s ht
  have hs := allBelow_spec h s.val s.isLt
  simp only [stateOk, ht, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at hs
  exact ⟨fun i hc => (hs.2 i.val i.isLt).resolve_left hc, hs.1.2⟩

theorem acc_eq (A : Array ℕ) (s : ℕ) : ∀ n,
    acc A s n = ∑ i ∈ range n, count s i * rd A (nextHit s i % K)
  | 0 => rfl
  | i + 1 => by
    simp only [acc]
    rw [sum_range_succ, acc_eq A s i]
    split_ifs with h <;> simp [h]

theorem Q_hit {s : Fin K} (ht : terminal s.val = false) (f : Fin K → ℚ) :
    P.Q f s true * deck s.val = ∑ i : Fin 20, (count s.val i.val : ℚ) *
      f ⟨nextHit s.val i.val % K, Nat.mod_lt _ K_pos⟩ := by
  have hD : (deck s.val : ℚ) ≠ 0 := by exact_mod_cast (deck_pos s.val).ne'
  unfold DecProblem.Q
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [p_hit ht, next_hit ht]
  field_simp

theorem bounds (h : tableOk S T = true) : ∀ r, ∀ s : Fin K, rank s.val = r →
    (rd T.1 s.val : ℚ) ≤ S * Vopt s ∧ S * Vopt s ≤ rd T.2 s.val := by
  have G := good h
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro s hs
    have hc := allBelow_spec h s.val s.isLt
    cases ht : terminal s.val
    · simp only [stateOk, ht, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, h5⟩ := hc
      have hD : (0 : ℚ) < deck s.val := by exact_mod_cast deck_pos s.val
      have hS : (0 : ℚ) ≤ S := by positivity
      have hb : ∀ i : Fin 20, count s.val i.val ≠ 0 →
          (rd T.1 (nextHit s.val i.val % K) : ℚ) ≤
            S * Vopt ⟨nextHit s.val i.val % K, Nat.mod_lt _ K_pos⟩ ∧
          S * Vopt ⟨nextHit s.val i.val % K, Nat.mod_lt _ K_pos⟩ ≤
            rd T.2 (nextHit s.val i.val % K) := fun i hi =>
        ih _ (by
          have h6 := (h5 i.val i.isLt).resolve_left hi
          change rank (nextHit s.val i.val % K) < r
          omega)
          ⟨nextHit s.val i.val % K, Nat.mod_lt _ K_pos⟩ rfl
      have ha : (acc T.1 s.val 20 : ℚ) ≤ S * (P.Q Vopt s true * deck s.val) := by
        rw [Q_hit ht, acc_eq, ← Fin.sum_univ_eq_sum_range
          (fun i => count s.val i * rd T.1 (nextHit s.val i % K)), mul_sum]
        push_cast
        refine sum_le_sum fun i _ => ?_
        by_cases hi : count s.val i.val = 0
        · simp [hi]
        · rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (hb i hi).1 (Nat.cast_nonneg _)
      have hb' : S * (P.Q Vopt s true * deck s.val) ≤ acc T.2 s.val 20 := by
        rw [Q_hit ht, acc_eq, ← Fin.sum_univ_eq_sum_range
          (fun i => count s.val i * rd T.2 (nextHit s.val i % K)), mul_sum]
        push_cast
        refine sum_le_sum fun i _ => ?_
        by_cases hi : count s.val i.val = 0
        · simp [hi]
        · rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (hb i hi).2 (Nat.cast_nonneg _)
      rw [Vopt_live G ht]
      constructor
      · refine le_of_mul_le_mul_right ?_ hD
        have h1' : (rd T.1 s.val : ℚ) * deck s.val ≤
            max (acc T.1 s.val 20 : ℚ) (score (s.val / 8) * S * deck s.val) := by exact_mod_cast h1
        refine h1'.trans (max_le ?_ ?_)
        · refine ha.trans ?_
          rw [mul_assoc]
          gcongr
          exact le_max_right _ _
        · rw [mul_comm (score (s.val / 8) : ℚ) S]
          gcongr
          exact le_max_left _ _
      · refine le_of_mul_le_mul_right ?_ hD
        have h2' : max (acc T.2 s.val 20 : ℚ) (score (s.val / 8) * S * deck s.val) ≤
            (rd T.2 s.val : ℚ) * deck s.val := by exact_mod_cast h2
        refine le_trans ?_ h2'
        rcases max_choice (score (s.val / 8) : ℚ) (P.Q Vopt s true) with hm | hm <;> rw [hm]
        · rw [mul_comm (S : ℚ)]; exact le_max_right _ _
        · rw [mul_assoc]; exact hb'.trans (le_max_left _ _)
    · simp only [stateOk, ht, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [Vopt_term ht, mul_comm]
      exact ⟨by exact_mod_cast hc.1, by exact_mod_cast hc.2⟩

/-- The program finds the optimal policy. -/
theorem rhoN_eq (h : tableOk S T = true) (hS : 0 < S) (s : Fin K) (ht : terminal s.val = false) :
    rhoN S T.1 s.val = rho s := by
  have G := good h
  have hc := allBelow_spec h s.val s.isLt
  simp only [stateOk, ht, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨-, h3⟩, -⟩, h5⟩ := hc
  have hD : (0 : ℚ) < deck s.val := by exact_mod_cast deck_pos s.val
  have hS' : (0 : ℚ) < S := by exact_mod_cast hS
  have hb : ∀ i : Fin 20, count s.val i.val ≠ 0 → _ := fun i hi =>
    bounds h _ ⟨nextHit s.val i.val % K, Nat.mod_lt _ K_pos⟩ rfl
  rw [rho_live G ht, rhoN, decide_eq_decide]
  constructor
  · intro h1
    have ha : (acc T.1 s.val 20 : ℚ) ≤ S * (P.Q Vopt s true * deck s.val) := by
      rw [Q_hit ht, acc_eq, ← Fin.sum_univ_eq_sum_range
        (fun i => count s.val i * rd T.1 (nextHit s.val i % K)), mul_sum]
      push_cast
      refine sum_le_sum fun i _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (bounds h _ _ rfl).1 (Nat.cast_nonneg _)
    have h1' : (score (s.val / 8) : ℚ) * S * deck s.val < acc T.1 s.val 20 := by exact_mod_cast h1
    have h2 : (score (s.val / 8) : ℚ) * (S * deck s.val) < P.Q Vopt s true * (S * deck s.val) := by
      nlinarith
    exact lt_of_mul_lt_mul_right h2 (by positivity)
  · intro h1
    refine h3.resolve_right fun h4 => ?_
    have hb' : S * (P.Q Vopt s true * deck s.val) ≤ acc T.2 s.val 20 := by
      rw [Q_hit ht, acc_eq, ← Fin.sum_univ_eq_sum_range
        (fun i => count s.val i * rd T.2 (nextHit s.val i % K)), mul_sum]
      push_cast
      refine sum_le_sum fun i _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (bounds h _ _ rfl).2 (Nat.cast_nonneg _)
    have h4' : (acc T.2 s.val 20 : ℚ) ≤ score (s.val / 8) * S * deck s.val := by exact_mod_cast h4
    have h6 : (score (s.val / 8) : ℚ) * (S * deck s.val) < P.Q Vopt s true * (S * deck s.val) :=
      mul_lt_mul_of_pos_right h1 (by positivity)
    nlinarith

end

/-- `thresholds` on codes. -/
def thresholdsN (t : ℕ → ℕ) (s : ℕ) : Bool :=
  decide (s % 2 = 1 ∨ numCount (s / 8) < 2 ∨ nsum (s / 8) 13 < t (numCount (s / 8)))

end FullRound
