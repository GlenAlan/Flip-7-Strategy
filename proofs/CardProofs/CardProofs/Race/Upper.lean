import CardProofs.Race.Cert

/-!
# An upper bound for the share

The sum of `share_ge` contains all races that end within `R` rounds. So the share is at most this sum
plus the chance that the race takes longer.
-/

open MeasureTheory ProbabilityTheory Finset

namespace Race

/-- Player 0 finishes at `(r, t)`, the opponents in `J` too, and the others are worse. -/
def Ev (goal m : ℕ) (k : ℕ × ℕ) (J : Finset (Fin m)) : Set (Fin (m + 1) → ℕ → ℕ) :=
  Set.pi Set.univ (Fin.cons (At goal k.1 k.2) fun j =>
    if j ∈ J then At goal k.1 k.2 else Worse goal k.1 k.2)

/-- Nobody has reached the goal after `R` rounds. -/
def Long (goal m R : ℕ) : Set (Fin (m + 1) → ℕ → ℕ) :=
  Set.pi Set.univ fun _ => {x | total x R < goal}

theorem measurableSet_Ev (goal m : ℕ) (k : ℕ × ℕ) (J : Finset (Fin m)) :
    MeasurableSet (Ev goal m k J) := by
  refine MeasurableSet.univ_pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · exact measurableSet_At _ _ _
  · simp only [Fin.cons_succ]
    split_ifs
    · exact measurableSet_At _ _ _
    · exact measurableSet_Worse _ _ _

theorem measurableSet_Long (goal m R : ℕ) : MeasurableSet (Long goal m R) :=
  MeasurableSet.univ_pi fun _ => measurableSet_lt (measurable_total R) measurable_const

theorem prob_Ev (goal m : ℕ) (q p : PMF ℕ) (k : ℕ × ℕ) (J : Finset (Fin m)) :
    (law (against m q p)).real (Ev goal m k J) = (scores q).real (At goal k.1 k.2) *
      ((scores p).real (At goal k.1 k.2) ^ J.card *
        (scores p).real (Worse goal k.1 k.2) ^ (m - J.card)) := by
  simp only [Ev, law, measureReal_def, Measure.pi_pi]
  rw [ENNReal.toReal_prod, Fin.prod_univ_succ]
  simp only [against, Fin.cons_zero, Fin.cons_succ]
  congr 1
  have : ∀ j : Fin m, ((scores p) (if j ∈ J then At goal k.1 k.2 else Worse goal k.1 k.2)).toReal
      = if j ∈ J then ((scores p) (At goal k.1 k.2)).toReal
        else ((scores p) (Worse goal k.1 k.2)).toReal := fun j => by split_ifs <;> rfl
  simp_rw [this]
  rw [prod_ite]
  simp only [prod_const]
  congr 2
  · congr 1; ext; simp
  · have : (univ.filter fun j => j ∉ J) = Jᶜ := by ext; simp
    rw [this, card_compl, Fintype.card_fin]

theorem prob_Long (goal m R : ℕ) (q p : PMF ℕ) :
    (law (against m q p)).real (Long goal m R) =
      (scores q).real {x | total x R < goal} * (scores p).real {x | total x R < goal} ^ m := by
  simp only [Long, law, measureReal_def, Measure.pi_pi]
  rw [ENNReal.toReal_prod, Fin.prod_univ_succ]
  simp [against]

/-- The share is at most the sum over all results plus the chance of a long race. -/
theorem share_le_sum {goal m R T : ℕ} (hgoal : 0 < goal) (ω : Fin (m + 1) → ℕ → ℕ)
    (hT : ∀ r < R, total (ω 0) r < goal → total (ω 0) (r + 1) < T) :
    share goal 0 ω ≤ ∑ k ∈ range R ×ˢ Ico goal T, ∑ J ∈ (univ : Finset (Fin m)).powerset,
      (Ev goal m k J).indicator (fun _ => 1 / ((J.card : ℝ) + 1)) ω +
        (Long goal m R).indicator (fun _ => 1) ω := by
  classical
  have hnn : ∀ k J, 0 ≤ (Ev goal m k J).indicator (fun _ => 1 / ((J.card : ℝ) + 1)) ω :=
    fun k J => Set.indicator_nonneg (fun _ _ => by positivity) _
  have hsum : 0 ≤ ∑ k ∈ range R ×ˢ Ico goal T, ∑ J ∈ (univ : Finset (Fin m)).powerset,
      (Ev goal m k J).indicator (fun _ => 1 / ((J.card : ℝ) + 1)) ω :=
    sum_nonneg fun k _ => sum_nonneg fun J _ => hnn k J
  by_cases hL : ω ∈ Long goal m R
  · rw [Set.indicator_of_mem hL]
    linarith [share_le_one goal 0 ω]
  rw [Set.indicator_of_notMem hL, add_zero]
  have hR : Over goal ω R := by
    by_contra h
    refine hL fun i _ => ?_
    simp only [Set.mem_ofPred_eq]
    by_contra h2
    exact h ⟨i, not_lt.1 h2⟩
  have hex : ∃ r, Over goal ω r := ⟨R, hR⟩
  set s := Nat.find hex with hs
  have hs1 : Over goal ω s := Nat.find_spec hex
  have hs2 : ∀ r < s, ¬ Over goal ω r := fun r hr => Nat.find_min hex hr
  have hsR : s ≤ R := Nat.find_le hR
  have hs0 : s ≠ 0 := by
    intro h0
    obtain ⟨i, hi⟩ := hs1
    rw [h0] at hi
    simp [total] at hi
    omega
  obtain ⟨r, hr⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
  have hlow : ∀ i, total (ω i) r < goal := fun i => by
    by_contra h
    exact hs2 r (by omega) ⟨i, not_lt.1 h⟩
  rw [share_eq_shareAt hs1 hs2, hr]
  unfold shareAt
  split_ifs with hl
  swap
  · exact hsum
  -- player 0 is a leader
  have hmax : ∀ j, total (ω j) (r + 1) ≤ total (ω 0) (r + 1) := by
    simpa [leaders] using hl
  set t := total (ω 0) (r + 1) with ht
  have htg : goal ≤ t := by
    obtain ⟨i, hi⟩ := hs1
    rw [hr] at hi
    exact hi.trans (hmax i)
  let J : Finset (Fin m) := univ.filter fun j => total (ω j.succ) (r + 1) = t
  have hk : (r, t) ∈ range R ×ˢ Ico goal T :=
    mem_product.2 ⟨mem_range.2 (by simp only; omega), mem_Ico.2 ⟨htg, hT r (by omega) (hlow 0)⟩⟩
  have hmem : ω ∈ Ev goal m (r, t) J := by
    intro i _
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨hlow 0, rfl⟩
    · simp only [Fin.cons_succ]
      by_cases hj : total (ω j.succ) (r + 1) = t
      · rw [ite_eq_left (by simp [J, hj])]
        exact ⟨hlow _, hj⟩
      · rw [ite_eq_right (by simp [J, hj])]
        exact ⟨hlow _, lt_of_le_of_ne (hmax _) hj⟩
  have hlead : leaders ω (r + 1) = insert 0 (J.map (Fin.succEmb m)) := by
    ext i
    simp only [leaders, mem_filter, mem_univ, true_and, mem_insert, mem_map, Fin.coe_succEmb, J]
    constructor
    · intro h
      have hi : total (ω i) (r + 1) = t := le_antisymm (hmax i) (h 0)
      revert hi
      refine Fin.cases (fun _ => Or.inl rfl) (fun j hj => Or.inr ⟨j, hj, rfl⟩) i
    · rintro (rfl | ⟨j, hj, rfl⟩) j'
      · exact hmax j'
      · rw [hj]; exact hmax j'
  have h0 : (0 : Fin (m + 1)) ∉ J.map (Fin.succEmb m) := by simp [Fin.succ_ne_zero]
  have h1 := single_le_sum (f := fun k => ∑ J ∈ (univ : Finset (Fin m)).powerset,
    (Ev goal m k J).indicator (fun _ => 1 / ((J.card : ℝ) + 1)) ω)
    (fun k _ => sum_nonneg fun J _ => hnn k J) hk
  have h2 := single_le_sum (f := fun J =>
    (Ev goal m (r, t) J).indicator (fun _ => 1 / ((J.card : ℝ) + 1)) ω)
    (fun J _ => hnn (r, t) J) (mem_powerset.2 (subset_univ J))
  simp only [Set.indicator_of_mem hmem] at h2
  refine le_trans (le_of_eq ?_) (h2.trans h1)
  rw [hlead, card_insert_of_notMem h0, card_map]
  push_cast
  rfl

variable {goal : ℕ} {p q : PMF ℕ}

theorem bounded_ae {W : ℕ} (hW : ∀ i, W ≤ i → q i = 0) (m : ℕ) :
    ∀ᵐ ω ∂(law (against m q p)), ∀ r, ω 0 r < W := by
  have h1 : ∀ᵐ x ∂(scores q), ∀ r, x r < W := by
    rw [ae_all_iff]
    intro r
    have hbad : scores q {x | W ≤ x r} = 0 := by
      have : {x : ℕ → ℕ | W ≤ x r} = ⋃ i ∈ Set.Ici W, {x | x r = i} := by ext; simp
      rw [this]
      refine (measure_biUnion_null_iff (Set.to_countable _)).2 fun i hi => ?_
      have h := score_prob q r i
      rw [hW i hi, ENNReal.toReal_zero, measureReal_def, ENNReal.toReal_eq_zero_iff] at h
      exact h.resolve_right (measure_ne_top _ _)
    rw [ae_iff]
    simpa using hbad
  have h2 := (measurePreserving_eval (fun i : Fin (m + 1) => scores (against m q p i))
    0).quasiMeasurePreserving.ae (p := fun x => ∀ r, x r < W) (by simpa [against] using h1)
  exact h2

theorem share_le {m R W : ℕ} (hgoal : 0 < goal) (hW : ∀ i, W ≤ i → q i = 0) :
    ((m + 1 : ℕ) : ℝ) * winShare goal (against m q p) 0 ≤
      ∑ r ∈ range R, ∑ t ∈ Ico goal (goal + W), (scores q).real (At goal r t) *
        hsum (m + 1) ((scores p).real (Worse goal r t) + (scores p).real (At goal r t))
          ((scores p).real (Worse goal r t)) +
      ((m + 1 : ℕ) : ℝ) * ((scores q).real {x | total x R < goal} *
        (scores p).real {x | total x R < goal} ^ m) := by
  classical
  have hint : ∀ k J, Integrable ((Ev goal m k J).indicator fun _ => 1 / ((J.card : ℝ) + 1))
      (law (against m q p)) := fun k J =>
    (integrable_const _).indicator (measurableSet_Ev goal m k J)
  have hintL : Integrable ((Long goal m R).indicator fun _ => (1 : ℝ)) (law (against m q p)) :=
    (integrable_const _).indicator (measurableSet_Long goal m R)
  have hintS : Integrable (fun ω => ∑ k ∈ range R ×ˢ Ico goal (goal + W),
      ∑ J ∈ (univ : Finset (Fin m)).powerset,
        (Ev goal m k J).indicator (fun _ => 1 / ((J.card : ℝ) + 1)) ω) (law (against m q p)) :=
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun J _ => hint k J
  have hI := integral_mono_ae (μ := law (against m q p)) (integrable_share goal _ 0)
    (hintS.add hintL) (by
      filter_upwards [bounded_ae (p := p) hW m] with ω hω
      refine share_le_sum hgoal ω fun r _ h => ?_
      rw [total_succ]
      have := hω r
      omega)
  simp only [Pi.add_apply] at hI
  rw [integral_add hintS hintL, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun J _ => hint k J] at hI
  simp_rw [integral_finsetSum _ fun J _ => hint _ J,
    integral_indicator_const _ (measurableSet_Ev goal m _ _),
    integral_indicator_const _ (measurableSet_Long goal m R), prob_Ev, prob_Long, smul_eq_mul,
    mul_one] at hI
  have hn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_left hI hn).trans (le_of_eq ?_)
  rw [mul_add, sum_product, mul_sum]
  refine congrArg (· + _) (sum_congr rfl fun r _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_ties]
  simp only [mul_sum]
  refine sum_congr rfl fun J _ => ?_
  ring

/-! ### The computation -/

theorem rest_append : ∀ (L L' : List (ℝ × ℝ)) (v : ℝ), rest v (L ++ L') = rest (rest v L) L'
  | [], _, _ => rfl
  | (a, _) :: L, L', v => by simp only [List.cons_append, rest]; exact rest_append L L' _

theorem rest_realAt (r : ℕ) : ∀ w, rest ((scores p).real (Worse goal r (goal + w)))
    (realAt p q goal r w) = (scores p).real {x | total x (r + 1) < goal}
  | 0 => by simp [realAt, rest, worse_goal]
  | w + 1 => by
    rw [realAt, rest, ← add_assoc goal w 1, worse_succ, add_sub_cancel_right, rest_realAt r w]

theorem rest_realAll {W : ℕ} (hW : ∀ i, W ≤ i → p i = 0) : ∀ j r,
    rest ((scores p).real {x | total x r < goal}) (realAll p q goal W j r) =
      (scores p).real {x | total x (r + j) < goal}
  | 0, r => by simp [realAll, rest]
  | j + 1, r => by
    rw [realAll, rest_append, ← worse_top hW, rest_realAt, rest_realAll hW j (r + 1)]
    congr 2
    ext x
    rw [show r + 1 + j = r + (j + 1) by omega]

theorem swap_realAt (r : ℕ) : ∀ w, (realAt p q goal r w).map Prod.swap = realAt q p goal r w
  | 0 => rfl
  | w + 1 => by simp [realAt, swap_realAt r w]

theorem swap_realAll (W : ℕ) : ∀ j r, (realAll p q goal W j r).map Prod.swap = realAll q p goal W j r
  | 0, _ => rfl
  | j + 1, r => by simp [realAll, swap_realAt, swap_realAll W j]

/-- What is left of `v` after taking away the first entries. -/
def restN : ℕ → List (ℕ × ℕ) → ℕ
  | v, [] => v
  | v, (a, _) :: L => force (v - a) fun v' => restN v' L

theorem restN_eq {M : ℕ} : ∀ (L : List (ℕ × ℕ)) (v : ℕ), fits v L = true →
    (restN v L : ℝ) / M = rest (v / M) (L.map (scale M))
  | [], v, _ => rfl
  | (a, b) :: L, v, h => by
    simp only [fits, force_eq, Bool.and_eq_true, Nat.ble_eq] at h
    simp only [restN, force_eq, List.map_cons, scale, rest]
    rw [restN_eq L _ h.2, Nat.cast_sub h.1, sub_div]

/-- The program finds that the share with `n` players is smaller than `a / b`. -/
def upperOk (P Q : List ℕ) (D goal R W B n a b : ℕ) : Bool :=
  force (D ^ R) fun M => force (pack B P) fun Pp => force (pack B Q) fun Pq =>
    (fun L : List (ℕ × ℕ) => fits M L && fits M (L.map Prod.swap) &&
      Nat.blt (b * (sumN n M 0 L + n * (restN M (L.map Prod.swap) * restN M L ^ (n - 1))))
        (a * n * M ^ n))
      (pairs B goal W D Pp Pq R 1 1)

theorem upper_win {goal D : ℕ} {p q : PMF ℕ} {P Q : List ℕ} {R W B n a b : ℕ}
    (hgoal : 0 < goal) (hP : ∀ i, (p i).toReal * D = P.getD i 0)
    (hQ : ∀ i, (q i).toReal * D = Q.getD i 0)
    (hD : 0 < D) (hB : D ^ R < B) (hW : P.length ≤ W) (hW' : Q.length ≤ W) (hb : 0 < b)
    (h : upperOk P Q D goal R W B n a b = true) (i : Fin n) :
    winShare goal (Function.update (fun _ => p) i q) i < (a : ℝ) / b := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  have hM : 0 < D ^ R := by positivity
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hz : ∀ {p : PMF ℕ} {P : List ℕ}, (∀ i, (p i).toReal * D = P.getD i 0) → P.length ≤ W →
      ∀ i, W ≤ i → p i = 0 := by
    intro p P hP hW i hi
    have h1 := hP i
    rw [List.getD_eq_default _ _ (hW.trans hi), Nat.cast_zero, mul_eq_zero] at h1
    have h2 := h1.resolve_right hD'.ne'
    rw [ENNReal.toReal_eq_zero_iff] at h2
    exact h2.resolve_right (p.apply_ne_top i)
  have hpairs := pairs_eq hgoal hP hQ hD hB W R 0 (by omega)
  simp only [totals, Polynomial.eval_one] at hpairs
  simp only [upperOk, force_eq, Bool.and_eq_true, Nat.blt_eq] at h
  set L := pairs B goal W D (pack B P) (pack B Q) R 1 1 with hL
  obtain ⟨⟨hf1, hf2⟩, h3⟩ := h
  have hone : ((D ^ R : ℕ) : ℝ) / ((D ^ R : ℕ) : ℝ) = 1 := div_self (by exact_mod_cast hM.ne')
  have h1 : ∀ p : PMF ℕ, (scores p).real {x | total x 0 < goal} = 1 := by
    intro p
    have : {x : ℕ → ℕ | total x 0 < goal} = Set.univ := by ext x; simp [total, hgoal]
    rw [this]; simp
  have hs := sumN_eq (m + 1) hM L (D ^ R) 0 hf1
  rw [hone, Nat.cast_zero, zero_add, hpairs] at hs
  have hr1 := restN_eq (M := D ^ R) L (D ^ R) hf1
  rw [hone, hpairs, ← h1 p, rest_realAll (hz hP hW), zero_add] at hr1
  have hr2 := restN_eq (M := D ^ R) (L.map Prod.swap) (D ^ R) hf2
  have hsw : (L.map Prod.swap).map (scale (D ^ R)) = realAll q p goal W R 0 := by
    rw [← swap_realAll, ← hpairs, List.map_map, List.map_map]
    rfl
  rw [hone, hsw, ← h1 q, rest_realAll (hz hQ hW'), zero_add] at hr2
  have hle := share_le (p := p) (q := q) (m := m) (R := R) hgoal (hz hQ hW')
  have hsum := sumH_realAll (p := p) (q := q) (goal := goal) (hz hP hW) (m + 1) R 0
  rw [h1 p] at hsum
  simp only [zero_add] at hsum
  rw [← hsum, ← hr1, ← hr2] at hle
  rw [winShare_update goal p q i 0, ← against_eq, lt_div_iff₀ (by exact_mod_cast hb)]
  set w := winShare goal (against m q p) 0
  set M : ℝ := ((D ^ R : ℕ) : ℝ) with hMd
  have hMpos : 0 < M := by rw [hMd]; exact_mod_cast hM
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h4 : (b : ℝ) * (sumN (m + 1) (D ^ R) 0 L + (m + 1 : ℕ) * (restN (D ^ R) (L.map Prod.swap) *
      restN (D ^ R) L ^ m)) < a * (m + 1 : ℕ) * M ^ (m + 1) := by
    rw [Nat.add_sub_cancel] at h3
    rw [hMd]
    exact_mod_cast h3
  rw [hs] at h4
  have h5 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (b : ℝ) * M ^ (m + 1))
  have e : (b : ℝ) * M ^ (m + 1) * (sumH (m + 1) 1 (realAll p q goal W R 0) +
      ((m + 1 : ℕ) : ℝ) * ((restN (D ^ R) (L.map Prod.swap) : ℝ) / M * ((restN (D ^ R) L : ℝ) / M) ^ m)) =
      b * (M ^ (m + 1) * sumH (m + 1) 1 (realAll p q goal W R 0) + (m + 1 : ℕ) *
        (restN (D ^ R) (L.map Prod.swap) * restN (D ^ R) L ^ m)) := by
    rw [div_pow, pow_succ]
    field_simp
  rw [e] at h5
  have h6 := h5.trans_lt h4
  have h7 : (((m + 1 : ℕ) : ℝ) * M ^ (m + 1)) * (w * b) < (((m + 1 : ℕ) : ℝ) * M ^ (m + 1)) * a := by
    linarith
  exact lt_of_mul_lt_mul_left h7 (by positivity)

end Race
