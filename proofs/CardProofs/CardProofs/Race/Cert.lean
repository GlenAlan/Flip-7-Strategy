import CardProofs.Race.Bound

/-!
# The certificate for a race

`cert_sound`: if a finite computation with natural numbers returns `true`, then a player with score
distribution `q` wins more than `1 / n` against `n - 1` players with score distribution `p`, for every
`n ≥ n₀`. The numbers of players below `N` are checked one by one. For the others it is enough that
among the best results of a single run those of `q` are more likely than those of `p` by a fixed
factor (`tail_bound`).

The totals of one player after each round are found by multiplying polynomials. A polynomial is stored
as its value at a large number `B`, so that its coefficients are the digits in base `B`.
-/

open MeasureTheory ProbabilityTheory Finset Polynomial

namespace Race

/-! ### One player alone -/

variable {goal : ℕ} {p q : PMF ℕ}

theorem indep_total (p : PMF ℕ) (r : ℕ) :
    IndepFun (fun x : ℕ → ℕ => x r) (fun x => total x r) (scores p) := by
  have h : iIndepFun (fun (k : ℕ) (x : ℕ → ℕ) => x k) (scores p) :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have h2 := (h.indepFun_sum_range_succ (fun k => measurable_pi_apply k) r).symm
  convert h2 using 1
  funext x
  simp [total]

theorem score_prob (p : PMF ℕ) (r i : ℕ) :
    (scores p).real {x | x r = i} = (p i).toReal := by
  have h := (measurePreserving_eval_infinitePi (fun _ : ℕ => p.toMeasure) r).measure_preimage
    (measurableSet_singleton i).nullMeasurableSet
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i)] at h
  rw [measureReal_def, ← h]
  rfl

theorem at_eq (goal r t : ℕ) : (scores p).real (At goal r t) =
    ∑ k ∈ antidiagonal t, (p k.1).toReal *
      if k.2 < goal then (scores p).real {x | total x r = k.2} else 0 := by
  have hU : At goal r t = ⋃ k ∈ (antidiagonal t).filter (fun k => k.2 < goal),
      ({x | x r = k.1} ∩ {x | total x r = k.2}) := by
    ext x
    simp only [At, Set.mem_ofPred_eq, total_succ, Set.mem_iUnion, mem_filter, HasAntidiagonal.mem_antidiagonal,
      Set.mem_inter_iff, exists_prop, Prod.exists]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨x r, total x r, ⟨by omega, h1⟩, rfl, rfl⟩
    · rintro ⟨i, j, ⟨h1, h2⟩, h3, h4⟩
      exact ⟨by omega, by omega⟩
  have hm : ∀ k : ℕ × ℕ, MeasurableSet ({x : ℕ → ℕ | x r = k.1} ∩ {x | total x r = k.2}) :=
    fun k => (measurableSet_eq_fun (measurable_pi_apply r) measurable_const).inter
      (measurableSet_eq_fun (measurable_total r) measurable_const)
  rw [hU, measureReal_biUnion_finset ?_ fun k _ => hm k, sum_filter]
  · refine sum_congr rfl fun k _ => ?_
    split_ifs
    · have h := (indep_total p r).measure_inter_preimage_eq_mul {k.1} {k.2}
        (measurableSet_singleton _) (measurableSet_singleton _)
      rw [measureReal_def, ← score_prob p r k.1, measureReal_def, measureReal_def,
        ← ENNReal.toReal_mul]
      exact congrArg _ h
    · simp
  · intro k _ k' _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨h1, h2⟩ ⟨h3, h4⟩
    simp only [Set.mem_ofPred_eq] at h1 h2 h3 h4
    exact hne (Prod.ext (h1.symm.trans h3) (h2.symm.trans h4))

theorem total_eq_at {r t : ℕ} (ht : t < goal) :
    (scores p).real {x | total x (r + 1) = t} = (scores p).real (At goal r t) := by
  congr 1
  ext x
  simp only [At, Set.mem_ofPred_eq]
  constructor
  · intro h
    have := total_mono x (Nat.le_succ r)
    exact ⟨by rw [Nat.succ_eq_add_one] at this; omega, h⟩
  · exact fun h => h.2

theorem worse_succ (goal r t : ℕ) : (scores p).real (Worse goal r (t + 1)) =
    (scores p).real (Worse goal r t) + (scores p).real (At goal r t) := by
  rw [← measureReal_union ?_ (measurableSet_At _ _ _)]
  · congr 1
    ext x
    simp only [Worse, At, Set.mem_ofPred_eq, Set.mem_union]
    omega
  · rw [Set.disjoint_left]
    rintro x ⟨_, h1⟩ ⟨_, h2⟩
    omega

theorem worse_goal (goal r : ℕ) :
    (scores p).real (Worse goal r goal) = (scores p).real {x | total x (r + 1) < goal} := by
  congr 1
  ext x
  simp only [Worse, Set.mem_ofPred_eq]
  have := total_mono x (Nat.le_succ r)
  rw [Nat.succ_eq_add_one] at this
  omega

theorem worse_top {W : ℕ} (hW : ∀ i, W ≤ i → p i = 0) (goal r : ℕ) :
    (scores p).real (Worse goal r (goal + W)) = (scores p).real {x | total x r < goal} := by
  have hbad : scores p {x | W ≤ x r} = 0 := by
    have : {x : ℕ → ℕ | W ≤ x r} = ⋃ i ∈ Set.Ici W, {x | x r = i} := by ext; simp
    rw [this]
    refine (measure_biUnion_null_iff (Set.to_countable _)).2 fun i hi => ?_
    have h := score_prob p r i
    rw [hW i hi, ENNReal.toReal_zero, measureReal_def, ENNReal.toReal_eq_zero_iff] at h
    exact h.resolve_right (measure_ne_top _ _)
  have : (Worse goal r (goal + W) : Set (ℕ → ℕ)) =ᵐ[scores p] {x | total x r < goal} := by
    have hae : ∀ᵐ x ∂(scores p), ¬ W ≤ x r := by rw [ae_iff]; simpa using hbad
    filter_upwards [hae] with x hx
    constructor
    · intro h; exact h.1
    · intro h
      refine ⟨h, ?_⟩
      rw [total_succ]
      omega
  rw [measureReal_def, measureReal_def, measure_congr this]

/-! ### The sum over the results of a run -/

/-- The results of round `r + 1` from the best total down: chances of `p` and of `q`. -/
noncomputable def realAt (p q : PMF ℕ) (goal r : ℕ) : ℕ → List (ℝ × ℝ)
  | 0 => []
  | w + 1 => ((scores p).real (At goal r (goal + w)), (scores q).real (At goal r (goal + w))) ::
      realAt p q goal r w

/-- The same for `j` rounds after the first `r`. -/
noncomputable def realAll (p q : PMF ℕ) (goal W : ℕ) : ℕ → ℕ → List (ℝ × ℝ)
  | 0, _ => []
  | j + 1, r => realAt p q goal r W ++ realAll p q goal W j (r + 1)

/-- `v` is the chance that `p` has no result so far. -/
noncomputable def sumH (n : ℕ) : ℝ → List (ℝ × ℝ) → ℝ
  | _, [] => 0
  | v, (a, b) :: L => b * hsum n v (v - a) + sumH n (v - a) L

theorem sumH_realAt (n r : ℕ) (L : List (ℝ × ℝ)) : ∀ w,
    sumH n ((scores p).real (Worse goal r (goal + w))) (realAt p q goal r w ++ L) =
      ∑ t ∈ Ico goal (goal + w), (scores q).real (At goal r t) *
        hsum n ((scores p).real (Worse goal r t) + (scores p).real (At goal r t))
          ((scores p).real (Worse goal r t)) +
      sumH n ((scores p).real {x | total x (r + 1) < goal}) L
  | 0 => by simp [realAt, worse_goal]
  | w + 1 => by
    rw [realAt, List.cons_append, sumH, ← add_assoc goal w 1, worse_succ, add_sub_cancel_right,
      sumH_realAt n r L w, sum_Ico_succ_top (by omega)]
    ring

theorem sumH_realAll {W : ℕ} (hW : ∀ i, W ≤ i → p i = 0) (n : ℕ) : ∀ j r,
    sumH n ((scores p).real {x | total x r < goal}) (realAll p q goal W j r) =
      ∑ i ∈ range j, ∑ t ∈ Ico goal (goal + W), (scores q).real (At goal (r + i) t) *
        hsum n ((scores p).real (Worse goal (r + i) t) + (scores p).real (At goal (r + i) t))
          ((scores p).real (Worse goal (r + i) t))
  | 0, r => by simp [realAll, sumH]
  | j + 1, r => by
    rw [realAll, ← worse_top hW, sumH_realAt, sumH_realAll hW n j (r + 1), sum_range_succ', add_comm]
    simp only [add_zero, add_assoc, add_comm 1]

/-- The lower bound as a sum over the list. -/
theorem sumH_le_share {W : ℕ} (hgoal : 0 < goal) (hW : ∀ i, W ≤ i → p i = 0) (m R : ℕ) :
    sumH (m + 1) 1 (realAll p q goal W R 0) ≤
      ((m + 1 : ℕ) : ℝ) * winShare goal (against m q p) 0 := by
  have h1 : (scores p).real {x | total x 0 < goal} = 1 := by
    have : {x : ℕ → ℕ | total x 0 < goal} = Set.univ := by ext x; simp [total, hgoal]
    rw [this]; simp
  rw [← h1, sumH_realAll hW]
  simpa using share_ge goal m R (goal + W) q p

/-! ### All large numbers of players -/

theorem hsum_bounds {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (n : ℕ) :
    n * y ^ (n - 1) ≤ hsum n x y ∧ hsum n x y ≤ n * x ^ (n - 1) := by
  have hx := hy.trans hxy
  constructor
  · calc (n : ℝ) * y ^ (n - 1) = ∑ i ∈ range n, y ^ (n - 1) := by simp
      _ ≤ _ := sum_le_sum fun i hi => ?_
    have : n - 1 = i + (n - 1 - i) := by have := mem_range.1 hi; omega
    calc y ^ (n - 1) = y ^ i * y ^ (n - 1 - i) := by rw [← pow_add, ← this]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hxy i) (pow_nonneg hy _)
  · calc hsum n x y ≤ ∑ i ∈ range n, x ^ (n - 1) := sum_le_sum fun i hi => ?_
      _ = _ := by simp
    have : n - 1 = i + (n - 1 - i) := by have := mem_range.1 hi; omega
    calc x ^ i * y ^ (n - 1 - i) ≤ x ^ i * x ^ (n - 1 - i) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hxy _) (pow_nonneg hx _)
      _ = x ^ (n - 1) := by rw [← pow_add, ← this]

theorem hsum_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) : 0 ≤ hsum n x y :=
  sum_nonneg fun _ _ => by positivity

/-- Up to every result in the list, `q` is at least `c` times as likely as `p` to have had one. -/
def Dominates (c : ℝ) : ℝ → ℝ → List (ℝ × ℝ) → Prop
  | _, _, [] => True
  | v, s, (a, b) :: L => 0 ≤ a ∧ 0 ≤ v - a ∧ c * (1 - (v - a)) ≤ s + b ∧ Dominates c (v - a) (s + b) L

/-- The chance of no result left at the end of the list. -/
noncomputable def rest : ℝ → List (ℝ × ℝ) → ℝ
  | v, [] => v
  | v, (a, _) :: L => rest (v - a) L

theorem tail_bound {c : ℝ} (n : ℕ) : ∀ (L : List (ℝ × ℝ)) (v s : ℝ), 0 ≤ v → c * (1 - v) ≤ s →
    Dominates c v s L →
    c * (1 - rest v L ^ n) ≤
      sumH n v L + c * (1 - v ^ n) + (s - c * (1 - v)) * (n * v ^ (n - 1))
  | [], v, s, hv, hs, _ => by
    have : 0 ≤ (s - c * (1 - v)) * (n * v ^ (n - 1)) :=
      mul_nonneg (by linarith) (by positivity)
    simp only [rest, sumH]
    linarith
  | (a, b) :: L, v, s, hv, hs, ⟨ha, hva, hc, hL⟩ => by
    have ih := tail_bound n L (v - a) (s + b) hva hc hL
    obtain ⟨h1, h2⟩ := hsum_bounds hva (by linarith : v - a ≤ v) n
    have h3 : hsum n v (v - a) * a = v ^ n - (v - a) ^ n := by
      have := (Commute.all v (v - a)).geom_sum₂_mul n
      rw [sub_sub_cancel] at this
      exact this
    simp only [rest, sumH]
    have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ s - c * (1 - v))
    have h5 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ s + b - c * (1 - (v - a)))
    have h6 : c * (v ^ n - (v - a) ^ n) = c * (hsum n v (v - a) * a) := by rw [h3]
    linarith

/-! ### Computing with natural numbers -/

/-- `f x`, with `x` computed first. -/
@[inline] def force {α : Sort*} (x : ℕ) (f : ℕ → α) : α :=
  match x with
  | 0 => f 0
  | k + 1 => f (k + 1)

@[simp] theorem force_eq {α : Sort*} (x : ℕ) (f : ℕ → α) : force x f = f x := by
  cases x <;> rfl

/-- The polynomial with these coefficients. -/
noncomputable def poly : List ℕ → ℕ[X]
  | [] => 0
  | x :: L => C x + X * poly L

/-- Its value at `B`. -/
def pack (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: L => x + B * pack B L

theorem coeff_poly : ∀ (L : List ℕ) (t : ℕ), (poly L).coeff t = L.getD t 0
  | [], t => by simp [poly]
  | x :: L, 0 => by simp [poly]
  | x :: L, t + 1 => by simp [poly, coeff_X_mul, coeff_poly L t]

theorem eval_poly (B : ℕ) : ∀ L : List ℕ, (poly L).eval B = pack B L
  | [] => by simp [poly, pack]
  | x :: L => by simp [poly, pack, eval_poly B L]

theorem eval_eq_divX (f : ℕ[X]) (B : ℕ) : f.eval B = f.divX.eval B * B + f.coeff 0 := by
  conv_lhs => rw [← divX_mul_X_add f]
  simp

/-- The coefficients are the digits. -/
theorem digit {B : ℕ} : ∀ (t : ℕ) (f : ℕ[X]), (∀ i, f.coeff i < B) →
    f.eval B / B ^ t % B = f.coeff t
  | 0, f, h => by
    rw [pow_zero, Nat.div_one, eval_eq_divX, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (h 0)]
  | t + 1, f, h => by
    have hB : 0 < B := (Nat.zero_le _).trans_lt (h 0)
    rw [pow_succ', ← Nat.div_div_eq_div_mul, eval_eq_divX, mul_comm, Nat.mul_add_div hB,
      Nat.div_eq_of_lt (h 0), add_zero, digit t f.divX fun i => by rw [coeff_divX]; exact h _,
      coeff_divX]

/-- The terms of degree below `g`. -/
noncomputable def low (g : ℕ) (f : ℕ[X]) : ℕ[X] := ∑ t ∈ range g, monomial t (f.coeff t)

theorem coeff_low (g : ℕ) (f : ℕ[X]) (t : ℕ) :
    (low g f).coeff t = if t < g then f.coeff t else 0 := by
  simp [low, coeff_monomial, Finsupp.single_apply]

theorem eval_low {B : ℕ} (f : ℕ[X]) (h : ∀ i, f.coeff i < B) :
    ∀ g, f.eval B % B ^ g = (low g f).eval B
  | 0 => by simp [low, Nat.mod_one]
  | g + 1 => by
    have : (low (g + 1) f).eval B = (low g f).eval B + f.coeff g * B ^ g := by
      simp [low, sum_range_succ, eval_finsetSum]
    rw [Nat.mod_pow_succ, eval_low f h g, digit g f h, this, mul_comm]

/-- `totals r` has the coefficients `D ^ r * P(total after r rounds = t)`, `t < goal`. -/
noncomputable def totals (P : List ℕ) (goal : ℕ) : ℕ → ℕ[X]
  | 0 => 1
  | r + 1 => low goal (poly P * totals P goal r)

section

variable {P Q : List ℕ} {D : ℕ}

theorem coeff_step (hP : ∀ i, (p i).toReal * D = P.getD i 0) (r : ℕ)
    (h : ∀ t, ((totals P goal r).coeff t : ℝ) =
      if t < goal then D ^ r * (scores p).real {x | total x r = t} else 0) (t : ℕ) :
    ((poly P * totals P goal r).coeff t : ℝ) = D ^ (r + 1) * (scores p).real (At goal r t) := by
  rw [coeff_mul, at_eq, mul_sum]
  push_cast
  refine sum_congr rfl fun k _ => ?_
  rw [coeff_poly, ← hP, h]
  split_ifs <;> ring

theorem coeff_totals (hgoal : 0 < goal) (hP : ∀ i, (p i).toReal * D = P.getD i 0) : ∀ r t,
    ((totals P goal r).coeff t : ℝ) =
      if t < goal then D ^ r * (scores p).real {x | total x r = t} else 0
  | 0, t => by
    simp only [totals, coeff_one, pow_zero, one_mul]
    by_cases h : t = 0
    · subst h
      have : {x : ℕ → ℕ | total x 0 = 0} = Set.univ := by ext; simp [total]
      simp [hgoal, this]
    · have : {x : ℕ → ℕ | total x 0 = t} = ∅ := by ext; simp [total, Ne.symm h]
      simp [h, this]
  | r + 1, t => by
    rw [totals, coeff_low]
    split_ifs with ht
    · rw [coeff_step hP r (coeff_totals hgoal hP r), total_eq_at ht]
    · simp

theorem coeff_at (hgoal : 0 < goal) (hP : ∀ i, (p i).toReal * D = P.getD i 0) (r t : ℕ) :
    ((poly P * totals P goal r).coeff t : ℝ) = D ^ (r + 1) * (scores p).real (At goal r t) :=
  coeff_step hP r (coeff_totals hgoal hP r) t

theorem coeff_lt (hgoal : 0 < goal) (hP : ∀ i, (p i).toReal * D = P.getD i 0) {B R : ℕ}
    (hD : 0 < D) (hB : D ^ R < B) {r : ℕ} (hr : r < R) (t : ℕ) :
    (poly P * totals P goal r).coeff t < B := by
  refine lt_of_le_of_lt ?_ hB
  have h := coeff_at hgoal hP r t
  have h1 : (D : ℝ) ^ (r + 1) * (scores p).real (At goal r t) ≤ D ^ (r + 1) :=
    mul_le_of_le_one_right (by positivity) measureReal_le_one
  have h2 : (poly P * totals P goal r).coeff t ≤ D ^ (r + 1) := by exact_mod_cast h ▸ h1
  exact h2.trans (Nat.pow_le_pow_right hD hr)

/-- The results of one round in base `B`, times `s`, from the best total down. -/
def pairsAt (B goal Fp Fq s : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | w + 1 => (Fp / B ^ (goal + w) % B * s, Fq / B ^ (goal + w) % B * s) :: pairsAt B goal Fp Fq s w

/-- The results of `j` rounds. `Gp` and `Gq` are the totals below the goal before them, and `Pp`,
`Pq` the distributions of one score. -/
def pairs (B goal W D Pp Pq : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | j + 1, Gp, Gq =>
    force (Pp * Gp) fun Fp => force (Pq * Gq) fun Fq => force (D ^ j) fun s =>
      pairsAt B goal Fp Fq s W ++
        force (Fp % B ^ goal) fun Gp' => force (Fq % B ^ goal) fun Gq' =>
          pairs B goal W D Pp Pq j Gp' Gq'

/-- The pair as probabilities. -/
noncomputable def scale (M : ℕ) (k : ℕ × ℕ) : ℝ × ℝ := (k.1 / M, k.2 / M)

theorem pairsAt_eq (hgoal : 0 < goal) (hP : ∀ i, (p i).toReal * D = P.getD i 0)
    (hQ : ∀ i, (q i).toReal * D = Q.getD i 0) {B R : ℕ} (hD : 0 < D) (hB : D ^ R < B) {r j : ℕ}
    (hr : r + 1 + j = R) : ∀ w,
    (pairsAt B goal ((poly P * totals P goal r).eval B) ((poly Q * totals Q goal r).eval B)
      (D ^ j) w).map (scale (D ^ R)) = realAt p q goal r w
  | 0 => by simp [pairsAt, realAt]
  | w + 1 => by
    have hD' : (D : ℝ) ≠ 0 := by positivity
    rw [pairsAt, List.map_cons, pairsAt_eq hgoal hP hQ hD hB hr w, realAt,
      digit _ _ (coeff_lt hgoal hP hD hB (by omega)), digit _ _ (coeff_lt hgoal hQ hD hB (by omega))]
    congr 1
    simp only [scale]
    push_cast
    rw [coeff_at hgoal hP, coeff_at hgoal hQ, ← hr, pow_add _ (r + 1) j]
    congr 1 <;> field_simp

theorem pairs_eq (hgoal : 0 < goal) (hP : ∀ i, (p i).toReal * D = P.getD i 0)
    (hQ : ∀ i, (q i).toReal * D = Q.getD i 0) {B R : ℕ} (hD : 0 < D) (hB : D ^ R < B) (W : ℕ) :
    ∀ j r, r + j = R →
    (pairs B goal W D (pack B P) (pack B Q) j ((totals P goal r).eval B)
      ((totals Q goal r).eval B)).map (scale (D ^ R)) = realAll p q goal W j r
  | 0, r, _ => by simp [pairs, realAll]
  | j + 1, r, hr => by
    simp only [pairs, force_eq, realAll, List.map_append]
    rw [← eval_poly, ← eval_poly, ← eval_mul, ← eval_mul,
      pairsAt_eq hgoal hP hQ hD hB (by omega),
      eval_low _ (coeff_lt hgoal hP hD hB (by omega)), eval_low _ (coeff_lt hgoal hQ hD hB (by omega))]
    congr 1
    have := pairs_eq hgoal hP hQ hD hB W j (r + 1) (by omega)
    rw [← eval_poly, ← eval_poly] at this
    exact this

/-- `hsum` by recursion. -/
def hN (x y : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => x ^ n + y * hN x y n

theorem hN_eq (x y : ℕ) : ∀ n, hN x y n = hsum n x y
  | 0 => by simp [hN, hsum]
  | n + 1 => by
    rw [hN, hN_eq x y n, hsum, hsum, sum_range_succ, mul_sum, add_comm]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have : n + 1 - 1 - i = n - 1 - i + 1 := by have := mem_range.1 hi; omega
      rw [this, pow_succ]; ring
    · simp

/-- `sumH` in units of `M`; `s` collects the sum. -/
def sumN (n : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → ℕ
  | _, s, [] => s
  | v, s, (a, b) :: L => force (v - a) fun v' => force (s + b * hN v v' n) fun s' => sumN n v' s' L

/-- No result is more likely than what is left. -/
def fits : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | v, (a, _) :: L => force a fun a => Nat.ble a v && force (v - a) fun v' => fits v' L

theorem sumN_eq (n : ℕ) {M : ℕ} (hM : 0 < M) : ∀ (L : List (ℕ × ℕ)) (v s : ℕ),
    fits v L = true →
    (sumN n v s L : ℝ) = s + M ^ n * sumH n (v / M) (L.map (scale M))
  | [], v, s, _ => by simp [sumN, sumH]
  | (a, b) :: L, v, s, h => by
    simp only [fits, force_eq, Bool.and_eq_true, Nat.ble_eq] at h
    have hM' : (M : ℝ) ≠ 0 := by positivity
    simp only [sumN, force_eq, List.map_cons, scale, sumH]
    rw [sumN_eq n hM L _ _ h.2, hN_eq]
    have e1 : ((v - a : ℕ) : ℝ) / M = v / M - a / M := by rw [Nat.cast_sub h.1, sub_div]
    rw [e1]
    have e2 : (hsum n v (v - a) : ℝ) = M ^ n / M * hsum n ((v : ℝ) / M) (v / M - a / M) := by
      rcases n with _ | n
      · simp [hsum]
      · unfold hsum
        rw [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        have : n + 1 = i + (n + 1 - 1 - i) + 1 := by have := mem_range.1 hi; omega
        have e3 : (M : ℝ) ^ (n + 1) / M = M ^ i * M ^ (n + 1 - 1 - i) := by
          conv_lhs => rw [this, pow_succ, pow_add]
          field_simp
        rw [e3, ← sub_div, div_pow, div_pow]
        field_simp
    have e4 : ((hsum n v (v - a) : ℕ) : ℝ) = hsum n (v : ℝ) (v - a) := by
      unfold hsum
      push_cast [Nat.cast_sub h.1]
      rfl
    push_cast
    rw [e4, e2]
    field_simp
    ring

/-- The check for all large `n`, with `c = c₁ / c₂` and the best `k` results. -/
def tailN (M c₁ c₂ N : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, v, _, _ => Nat.blt (c₁ * v ^ N + c₂ * M ^ N) (c₁ * M ^ N)
  | _ + 1, _, _, [] => false
  | k + 1, v, s, (a, b) :: L =>
    force (v - a) fun v' => force (s + b) fun s' =>
      Nat.ble (c₁ * (M - v')) (c₂ * s') && tailN M c₁ c₂ N k v' s' L

theorem tailN_spec {M c₁ c₂ N : ℕ} (hM : 0 < M) (hc : 0 < c₂) :
    ∀ (k : ℕ) (L : List (ℕ × ℕ)) (v s : ℕ), v ≤ M → fits v L = true →
    tailN M c₁ c₂ N k v s L = true →
    Dominates ((c₁ : ℝ) / c₂) (v / M) (s / M) ((L.take k).map (scale M)) ∧
      0 ≤ rest (v / M) ((L.take k).map (scale M)) ∧ rest (v / M) ((L.take k).map (scale M)) ≤ 1 ∧
      1 < (c₁ : ℝ) / c₂ * (1 - rest (v / M) ((L.take k).map (scale M)) ^ N)
  | 0, L, v, s, hv, _, h => by
    simp only [tailN, Nat.blt_eq] at h
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hc' : (0 : ℝ) < c₂ := by exact_mod_cast hc
    simp only [List.take_zero, List.map_nil, Dominates, rest, true_and]
    refine ⟨by positivity, (div_le_one hM').2 (by exact_mod_cast hv), ?_⟩
    have h' : (c₁ : ℝ) * v ^ N + c₂ * M ^ N < c₁ * M ^ N := by exact_mod_cast h
    have hMN : (0 : ℝ) < M ^ N := by positivity
    rw [div_mul_eq_mul_div, lt_div_iff₀ hc', div_pow, one_mul, mul_sub, mul_one, mul_div_assoc',
      lt_sub_iff_add_lt', div_add' _ _ _ hMN.ne', div_lt_iff₀ hMN]
    linarith
  | k + 1, [], _, _, _, _, h => by simp [tailN] at h
  | k + 1, (a, b) :: L, v, s, hv, hf, h => by
    simp only [tailN, force_eq, Bool.and_eq_true, Nat.ble_eq] at h
    simp only [fits, force_eq, Bool.and_eq_true, Nat.ble_eq] at hf
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hc' : (0 : ℝ) < c₂ := by exact_mod_cast hc
    have ih := tailN_spec hM hc k L (v - a) (s + b) (by omega) hf.2 h.2
    have e1 : ((v - a : ℕ) : ℝ) / M = v / M - a / M := by rw [Nat.cast_sub hf.1, sub_div]
    have e2 : ((s + b : ℕ) : ℝ) / M = s / M + b / M := by rw [Nat.cast_add, add_div]
    rw [e1, e2] at ih
    simp only [List.take_succ_cons, List.map_cons, Dominates, rest]
    refine ⟨⟨by simp only [scale]; positivity, ?_, ?_, ih.1⟩, ih.2⟩
    · simp only [scale]; rw [← e1]; positivity
    · simp only [scale]
      rw [← e1, ← e2, div_mul_eq_mul_div, div_le_div_iff₀ hc' hM']
      have h1 : (c₁ : ℝ) * (M - (v - a : ℕ)) ≤ c₂ * (s + b : ℕ) := by
        have := h.1
        have e : ((M - (v - a) : ℕ) : ℝ) = M - (v - a : ℕ) := by rw [Nat.cast_sub (by omega)]
        rw [← e]
        exact_mod_cast this
      have e : (c₁ : ℝ) * (1 - ((v - a : ℕ) : ℝ) / M) * M = c₁ * (M - (v - a : ℕ)) := by
        field_simp
      rw [e]
      linarith

/-- The whole check. `P`, `Q`: the distributions times `D`. `R` rounds, totals below `goal + W`,
base `B`; `n₀ ≤ n < N` one by one; from `N` on with the best `k` results and the factor `c₁ / c₂`. -/
def cert (P Q : List ℕ) (D goal R W B n₀ N k c₁ c₂ : ℕ) : Bool :=
  force (D ^ R) fun M => force (pack B P) fun Pp => force (pack B Q) fun Pq =>
    (fun L : List (ℕ × ℕ) =>
      fits M L && tailN M c₁ c₂ N k M 0 L &&
        (List.range' n₀ (N - n₀)).all fun n => Nat.blt (M ^ n) (sumN n M 0 L))
      (pairs B goal W D Pp Pq R 1 1)

theorem sumH_take_le (n : ℕ) : ∀ (k : ℕ) (L : List (ℝ × ℝ)) (v : ℝ),
    (∀ x ∈ L, 0 ≤ x.2) → (∀ j, 0 ≤ rest v (L.take j)) → sumH n v (L.take k) ≤ sumH n v L
  | 0, L, v, hb, hv => by
    induction L generalizing v with
    | nil => simp
    | cons x L ih =>
      obtain ⟨a, b⟩ := x
      simp only [List.take_zero, sumH] at ih ⊢
      have h0 := hv 0
      have h1 := hv 1
      simp only [List.take_zero, rest, List.take_succ_cons] at h0 h1
      have := ih (v - a) (fun x hx => hb x (List.mem_cons_of_mem _ hx)) fun j => by
        simpa [rest] using hv (j + 1)
      have h2 := mul_nonneg (hb (a, b) List.mem_cons_self) (hsum_nonneg h0 h1 n)
      linarith
  | k + 1, [], v, _, _ => by simp
  | k + 1, (a, b) :: L, v, hb, hv => by
    simp only [List.take_succ_cons, sumH]
    have := sumH_take_le n k L (v - a) (fun x hx => hb x (List.mem_cons_of_mem _ hx)) fun j => by
      simpa [rest] using hv (j + 1)
    linarith

theorem fits_rest {M : ℕ} (hM : 0 < M) : ∀ (j : ℕ) (L : List (ℕ × ℕ)) (v : ℕ), fits v L = true →
    0 ≤ rest ((v : ℝ) / M) ((L.take j).map (scale M))
  | 0, L, v, _ => by simp only [List.take_zero, List.map_nil, rest]; positivity
  | j + 1, [], v, _ => by simp only [List.take_nil, List.map_nil, rest]; positivity
  | j + 1, (a, b) :: L, v, h => by
    simp only [fits, force_eq, Bool.and_eq_true, Nat.ble_eq] at h
    simp only [List.take_succ_cons, List.map_cons, rest, scale]
    rw [← sub_div, ← Nat.cast_sub h.1]
    exact fits_rest hM j L _ h.2

/-- The sum that the program computes is a lower bound for `n` times the share. -/
theorem sumN_le_share {R W B : ℕ} (hgoal : 0 < goal)
    (hP : ∀ i, (p i).toReal * D = P.getD i 0) (hQ : ∀ i, (q i).toReal * D = Q.getD i 0)
    (hD : 0 < D) (hB : D ^ R < B) (hW : P.length ≤ W) (m : ℕ)
    (hfit : fits (D ^ R) (pairs B goal W D (pack B P) (pack B Q) R 1 1) = true) :
    (sumN (m + 1) (D ^ R) 0 (pairs B goal W D (pack B P) (pack B Q) R 1 1) : ℝ) ≤
      ((D ^ R : ℕ) : ℝ) ^ (m + 1) * (((m + 1 : ℕ) : ℝ) * winShare goal (against m q p) 0) := by
  have hM : 0 < D ^ R := by positivity
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hp0 : ∀ i, W ≤ i → p i = 0 := by
    intro i hi
    have h1 := hP i
    rw [List.getD_eq_default _ _ (hW.trans hi), Nat.cast_zero, mul_eq_zero] at h1
    have h2 := h1.resolve_right hD'.ne'
    rw [ENNReal.toReal_eq_zero_iff] at h2
    exact h2.resolve_right (p.apply_ne_top i)
  have hpairs := pairs_eq hgoal hP hQ hD hB W R 0 (by omega)
  simp only [totals, eval_one] at hpairs
  have h2 := sumN_eq (m + 1) hM _ (D ^ R) 0 hfit
  rw [div_self (by exact_mod_cast hM.ne'), Nat.cast_zero, zero_add, hpairs] at h2
  rw [h2]
  exact mul_le_mul_of_nonneg_left (sumH_le_share hgoal hp0 m R) (by positivity)

/-- **The certificate is sound.** -/
theorem cert_sound {R W B n₀ N k c₁ c₂ : ℕ} (hgoal : 0 < goal)
    (hP : ∀ i, (p i).toReal * D = P.getD i 0) (hQ : ∀ i, (q i).toReal * D = Q.getD i 0)
    (hD : 0 < D) (hB : D ^ R < B) (hW : P.length ≤ W) (hc : 0 < c₂)
    (h : cert P Q D goal R W B n₀ N k c₁ c₂ = true) (m : ℕ) (hm : n₀ ≤ m + 1) :
    1 < ((m + 1 : ℕ) : ℝ) * winShare goal (against m q p) 0 := by
  have hM : 0 < D ^ R := by positivity
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hp0 : ∀ i, W ≤ i → p i = 0 := by
    intro i hi
    have h1 := hP i
    rw [List.getD_eq_default _ _ (hW.trans hi), Nat.cast_zero, mul_eq_zero] at h1
    have h2 := h1.resolve_right hD'.ne'
    rw [ENNReal.toReal_eq_zero_iff] at h2
    exact h2.resolve_right (p.apply_ne_top i)
  simp only [cert, force_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  obtain ⟨⟨hfit, htail⟩, hsmall⟩ := h
  have hpairs := pairs_eq hgoal hP hQ hD hB W R 0 (by omega)
  simp only [totals, eval_one] at hpairs
  refine lt_of_lt_of_le ?_ (sumH_le_share hgoal hp0 m R)
  rw [← hpairs]
  set L := pairs B goal W D (pack B P) (pack B Q) R 1 1
  have hone : ((D ^ R : ℕ) : ℝ) / ((D ^ R : ℕ) : ℝ) = 1 := div_self (by exact_mod_cast hM.ne')
  by_cases hN : m + 1 < N
  · have h1 := hsmall (m + 1) ⟨hm, by omega⟩
    have h2 := sumN_eq (m + 1) hM L (D ^ R) 0 hfit
    rw [hone, Nat.cast_zero, zero_add] at h2
    have h3 : (((D ^ R : ℕ) : ℝ)) ^ (m + 1) < sumN (m + 1) (D ^ R) 0 L := by exact_mod_cast h1
    rw [h2] at h3
    exact (lt_mul_iff_one_lt_right (by positivity)).1 h3
  · obtain ⟨h1, h2, h3, h4⟩ := tailN_spec hM hc k L _ 0 le_rfl hfit htail
    rw [hone] at h1 h2 h3 h4
    rw [Nat.cast_zero, zero_div] at h1
    have h5 := tail_bound (m + 1) _ 1 0 zero_le_one (by simp) h1
    simp only [one_pow, sub_self, mul_zero, add_zero, zero_mul] at h5
    have h6 : rest 1 ((L.take k).map (scale (D ^ R))) ^ (m + 1) ≤
        rest 1 ((L.take k).map (scale (D ^ R))) ^ N := pow_le_pow_of_le_one h2 h3 (by omega)
    have hcc : (0 : ℝ) ≤ (c₁ : ℝ) / c₂ := by positivity
    have h7 := mul_le_mul_of_nonneg_left (sub_le_sub_left h6 1) hcc
    have h8 : sumH (m + 1) 1 ((L.take k).map (scale (D ^ R))) ≤
        sumH (m + 1) 1 (L.map (scale (D ^ R))) := by
      rw [List.map_take]
      refine sumH_take_le _ k _ 1 ?_ ?_
      · intro x hx
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
        simp only [scale]; positivity
      · intro j
        rw [← List.map_take, ← hone]
        exact fits_rest hM j L _ hfit
    linarith

end

theorem against_eq (m : ℕ) (q p : PMF ℕ) :
    against m q p = Function.update (fun _ => p) 0 q := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [against]
  · simp [against, Fin.succ_ne_zero]

/-- `cert_sound` for any number `n ≥ n₀` of players and any seat `i`. -/
theorem cert_win {goal D : ℕ} {p q : PMF ℕ} {P Q : List ℕ} {R W B n₀ N k c₁ c₂ : ℕ}
    (hgoal : 0 < goal) (hP : ∀ i, (p i).toReal * D = P.getD i 0)
    (hQ : ∀ i, (q i).toReal * D = Q.getD i 0)
    (hD : 0 < D) (hB : D ^ R < B) (hW : P.length ≤ W) (hc : 0 < c₂)
    (h : cert P Q D goal R W B n₀ N k c₁ c₂ = true) {n : ℕ} (hn : n₀ ≤ n) (i : Fin n) :
    1 / (n : ℝ) < winShare goal (Function.update (fun _ => p) i q) i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  rw [winShare_update goal p q i 0, ← against_eq, div_lt_iff₀ (by positivity), mul_comm]
  exact cert_sound hgoal hP hQ hD hB hW hc h m hn

/-- The program finds that the share with `n` players is larger than `a / b`. -/
def boundOk (P Q : List ℕ) (D goal R W B n a b : ℕ) : Bool :=
  force (D ^ R) fun M => force (pack B P) fun Pp => force (pack B Q) fun Pq =>
    (fun L : List (ℕ × ℕ) => fits M L && Nat.blt (a * n * M ^ n) (b * sumN n M 0 L))
      (pairs B goal W D Pp Pq R 1 1)

theorem bound_win {goal D : ℕ} {p q : PMF ℕ} {P Q : List ℕ} {R W B n a b : ℕ}
    (hgoal : 0 < goal) (hP : ∀ i, (p i).toReal * D = P.getD i 0)
    (hQ : ∀ i, (q i).toReal * D = Q.getD i 0)
    (hD : 0 < D) (hB : D ^ R < B) (hW : P.length ≤ W) (hb : 0 < b)
    (h : boundOk P Q D goal R W B n a b = true) (i : Fin n) :
    (a : ℝ) / b < winShare goal (Function.update (fun _ => p) i q) i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  simp only [boundOk, force_eq, Bool.and_eq_true, Nat.blt_eq] at h
  have h1 := sumN_le_share hgoal hP hQ hD hB hW m h.1
  have h2 : ((a * (m + 1) * (D ^ R) ^ (m + 1) : ℕ) : ℝ) <
      ((b * sumN (m + 1) (D ^ R) 0 (pairs B goal W D (pack B P) (pack B Q) R 1 1) : ℕ) : ℝ) := by
    exact_mod_cast h.2
  rw [winShare_update goal p q i 0, ← against_eq, div_lt_iff₀ (by positivity)]
  set w := winShare goal (against m q p) 0
  set M : ℝ := ((D ^ R : ℕ) : ℝ) ^ (m + 1) with hM
  have hMpos : 0 < M := by positivity
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h3 := h2.trans_le ((Nat.cast_mul b _).le.trans (mul_le_mul_of_nonneg_left h1 hb'.le))
  have h4 : (((m + 1 : ℕ) : ℝ) * M) * a < (((m + 1 : ℕ) : ℝ) * M) * (w * b) := by
    have e : ((a * (m + 1) * (D ^ R) ^ (m + 1) : ℕ) : ℝ) = (((m + 1 : ℕ) : ℝ) * M) * a := by
      rw [hM]; push_cast; ring
    rw [e] at h3
    linarith
  exact lt_of_mul_lt_mul_left h4 (by positivity)

/-- The expected score. -/
noncomputable def mean (p : PMF ℕ) : ℝ := ∑' x, (p x).toReal * x

theorem mean_eq {D : ℕ} {p : PMF ℕ} {P : List ℕ} (hD : 0 < D)
    (hP : ∀ i, (p i).toReal * D = P.getD i 0) :
    mean p = ((∑ x ∈ range P.length, P.getD x 0 * x : ℕ) : ℝ) / D := by
  have hD' : (D : ℝ) ≠ 0 := by positivity
  have h : ∀ x, (p x).toReal = P.getD x 0 / D := fun x => by rw [← hP]; field_simp
  unfold mean
  rw [tsum_eq_sum (s := range P.length)]
  · push_cast
    rw [sum_div]
    exact sum_congr rfl fun x _ => by rw [h]; ring
  · intro x hx
    rw [h, List.getD_eq_default _ _ (by simpa using hx)]
    simp

end Race
