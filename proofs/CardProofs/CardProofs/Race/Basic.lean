import Mathlib

/-!
# A race to a fixed total

`n` players each add a random score in every round. All scores are independent, and those of
player `i` have the distribution `p i`. The race ends after the first round in which somebody
has at least `goal` points. The highest total then wins, and players who tie for it share the
win equally.
-/

open MeasureTheory ProbabilityTheory Finset

namespace Race

/-- Total of the scores `x 0, x 1, ...` after `r` rounds. -/
def total (x : ℕ → ℕ) (r : ℕ) : ℕ := ∑ k ∈ range r, x k

variable {n : ℕ}

/-- After `r` rounds somebody has at least `goal` points. `ω i k` is the score of player `i` in
round `k`. -/
def Over (goal : ℕ) (ω : Fin n → ℕ → ℕ) (r : ℕ) : Prop := ∃ i, goal ≤ total (ω i) r

/-- The players with the highest total after `r` rounds. -/
def leaders (ω : Fin n → ℕ → ℕ) (r : ℕ) : Finset (Fin n) :=
  univ.filter fun i => ∀ j, total (ω j) r ≤ total (ω i) r

open Classical in
/-- What player `i` gets: when the race ends, `1 / (number of leaders)` for a leader and `0` for
everybody else. A race that never ends has no winner. -/
noncomputable def share (goal : ℕ) (i : Fin n) (ω : Fin n → ℕ → ℕ) : ℝ :=
  if h : ∃ r, Over goal ω r then
    if i ∈ leaders ω (Nat.find h) then 1 / ((leaders ω (Nat.find h)).card : ℝ) else 0
  else 0

/-- The distribution of one player's scores: independent, each with distribution `p`. -/
noncomputable def scores (p : PMF ℕ) : Measure (ℕ → ℕ) :=
  Measure.infinitePi fun _ : ℕ => p.toMeasure

/-- The distribution of all scores: all independent, those of player `i` with distribution
`p i`. -/
noncomputable def law (p : Fin n → PMF ℕ) : Measure (Fin n → ℕ → ℕ) :=
  Measure.pi fun i => scores (p i)

/-- The expected share of the win of player `i`. -/
noncomputable def winShare (goal : ℕ) (p : Fin n → PMF ℕ) (i : Fin n) : ℝ :=
  ∫ ω, share goal i ω ∂(law p)

instance (p : PMF ℕ) : IsProbabilityMeasure (scores p) := by unfold scores; infer_instance

instance (p : Fin n → PMF ℕ) : IsProbabilityMeasure (law p) := by unfold law; infer_instance

/-! ### Totals -/

theorem total_succ (x : ℕ → ℕ) (r : ℕ) : total x (r + 1) = total x r + x r :=
  sum_range_succ _ _

theorem total_mono (x : ℕ → ℕ) : Monotone (total x) :=
  monotone_nat_of_le_succ fun r => by rw [total_succ]; omega

@[fun_prop]
theorem measurable_total (r : ℕ) : Measurable fun x : ℕ → ℕ => total x r := by
  unfold total; fun_prop

theorem measurableSet_over (goal r : ℕ) :
    MeasurableSet {ω : Fin n → ℕ → ℕ | Over goal ω r} := by
  have : {ω : Fin n → ℕ → ℕ | Over goal ω r} = ⋃ i, {ω | goal ≤ total (ω i) r} := by
    ext ω; simp [Over]
  rw [this]
  refine MeasurableSet.iUnion fun i => ?_
  exact measurableSet_le measurable_const ((measurable_total r).comp (measurable_pi_apply i))

open Classical in
/-- The share if the race is stopped after round `r`. -/
noncomputable def shareAt (i : Fin n) (r : ℕ) (ω : Fin n → ℕ → ℕ) : ℝ :=
  if i ∈ leaders ω r then 1 / ((leaders ω r).card : ℝ) else 0

theorem measurable_shareAt (i : Fin n) (r : ℕ) : Measurable (shareAt (n := n) i r) := by
  classical
  let f : (Fin n → ℕ) → ℝ := fun T =>
    if i ∈ univ.filter (fun i => ∀ j, T j ≤ T i) then
      1 / ((univ.filter (fun i => ∀ j, T j ≤ T i)).card : ℝ) else 0
  have hf : Measurable f := measurable_of_countable f
  have hg : Measurable fun ω : Fin n → ℕ → ℕ => fun j => total (ω j) r :=
    Measurable.of_eval fun j => (measurable_total r).comp (measurable_pi_apply j)
  have := hf.comp hg
  convert this using 1
  funext ω
  simp only [shareAt, leaders, f, Function.comp]
  congr

theorem share_eq_shareAt {goal : ℕ} {i : Fin n} {ω : Fin n → ℕ → ℕ} {r : ℕ}
    (h : Over goal ω r) (hlt : ∀ s < r, ¬ Over goal ω s) : share goal i ω = shareAt i r ω := by
  classical
  have hex : ∃ r, Over goal ω r := ⟨r, h⟩
  have hr : Nat.find hex = r := (Nat.find_eq_iff hex).2 ⟨h, hlt⟩
  unfold share shareAt
  rw [dite_eq_left hex, hr]

theorem measurable_share (goal : ℕ) (i : Fin n) : Measurable (share (n := n) goal i) := by
  classical
  have hE : MeasurableSet {ω : Fin n → ℕ → ℕ | ∃ r, Over goal ω r} := by
    have : {ω : Fin n → ℕ → ℕ | ∃ r, Over goal ω r} = ⋃ r, {ω | Over goal ω r} := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.iUnion fun r => measurableSet_over goal r
  let q : ℕ → (Fin n → ℕ → ℕ) → Prop := fun r ω => Over goal ω r ∨ ¬ ∃ r, Over goal ω r
  have hq : ∀ ω, ∃ r, q r ω := fun ω => by
    by_cases h : ∃ r, Over goal ω r
    · exact ⟨h.choose, Or.inl h.choose_spec⟩
    · exact ⟨0, Or.inr h⟩
  let f : ℕ → (Fin n → ℕ → ℕ) → ℝ := fun r ω => if ∃ r, Over goal ω r then shareAt i r ω else 0
  have hf : ∀ r, Measurable (f r) := fun r =>
    Measurable.ite hE (measurable_shareAt i r) measurable_const
  have hqm : ∀ r, MeasurableSet {ω | q r ω} := fun r =>
    (measurableSet_over goal r).union hE.compl
  have := Measurable.find hf hqm hq
  convert this using 1
  funext ω
  by_cases h : ∃ r, Over goal ω r
  · have hfind : Over goal ω (Nat.find (hq ω)) := by
      rcases Nat.find_spec (hq ω) with h1 | h1
      · exact h1
      · exact absurd h h1
    have hlt : ∀ s < Nat.find (hq ω), ¬ Over goal ω s := fun s hs hs' =>
      Nat.find_min (hq ω) hs (Or.inl hs')
    simp only [f, h, ite_true]
    exact share_eq_shareAt hfind hlt
  · simp only [f, h, ite_false]
    unfold share
    rw [dite_eq_right h]

theorem shareAt_nonneg (i : Fin n) (r : ℕ) (ω : Fin n → ℕ → ℕ) : 0 ≤ shareAt i r ω := by
  unfold shareAt; split_ifs <;> positivity

theorem sum_shareAt_le (r : ℕ) (ω : Fin n → ℕ → ℕ) : ∑ i, shareAt i r ω ≤ 1 := by
  classical
  unfold shareAt
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (leaders ω r).card with h | h
  · simp [h]
  · have : ((leaders ω r).card : ℝ) ≠ 0 := by positivity
    rw [mul_one_div_cancel this]

theorem leaders_nonempty [NeZero n] (ω : Fin n → ℕ → ℕ) (r : ℕ) : (leaders ω r).Nonempty := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image univ (fun i => total (ω i) r)
    ⟨(0 : Fin n), mem_univ _⟩
  exact ⟨i, by simp only [leaders, mem_filter, mem_univ, true_and]; exact fun j => hi j (mem_univ _)⟩

theorem sum_shareAt [NeZero n] (r : ℕ) (ω : Fin n → ℕ → ℕ) : ∑ i, shareAt i r ω = 1 := by
  classical
  unfold shareAt
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have h : 0 < (leaders ω r).card := (leaders_nonempty ω r).card_pos
  have : ((leaders ω r).card : ℝ) ≠ 0 := by positivity
  rw [mul_one_div_cancel this]

theorem share_nonneg (goal : ℕ) (i : Fin n) (ω : Fin n → ℕ → ℕ) : 0 ≤ share goal i ω := by
  by_cases h : ∃ r, Over goal ω r
  · classical
    rw [share_eq_shareAt (Nat.find_spec h) fun s hs => Nat.find_min h hs]
    exact shareAt_nonneg _ _ _
  · unfold share; rw [dite_eq_right h]

theorem sum_share_le (goal : ℕ) (ω : Fin n → ℕ → ℕ) : ∑ i, share goal i ω ≤ 1 := by
  by_cases h : ∃ r, Over goal ω r
  · classical
    simp_rw [share_eq_shareAt (Nat.find_spec h) fun s hs => Nat.find_min h hs]
    exact sum_shareAt_le _ _
  · have : ∀ i, share goal i ω = 0 := fun i => by unfold share; rw [dite_eq_right h]
    simp [this]

theorem share_le_one (goal : ℕ) (i : Fin n) (ω : Fin n → ℕ → ℕ) : share goal i ω ≤ 1 :=
  (single_le_sum (f := fun i => share goal i ω) (fun j _ => share_nonneg goal j ω)
    (mem_univ i)).trans (sum_share_le goal ω)

theorem integrable_share (goal : ℕ) (p : Fin n → PMF ℕ) (i : Fin n) :
    Integrable (share goal i) (law p) := by
  refine Integrable.of_bound (measurable_share goal i).aestronglyMeasurable 1 ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (share_nonneg goal i ω)]
  exact share_le_one goal i ω

/-! ### Equal players -/

/-- Renaming the players. -/
theorem share_comp (goal : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) (ω : Fin n → ℕ → ℕ) :
    share goal i (fun j => ω (σ j)) = share goal (σ i) ω := by
  classical
  have hO : ∀ r, Over goal (fun j => ω (σ j)) r ↔ Over goal ω r := fun r =>
    ⟨fun ⟨j, hj⟩ => ⟨σ j, hj⟩, fun ⟨j, hj⟩ => ⟨σ.symm j, by simpa using hj⟩⟩
  have hL : ∀ r, leaders ω r = (leaders (fun j => ω (σ j)) r).map σ.toEmbedding := by
    intro r
    ext j
    simp only [leaders, mem_map_equiv, mem_filter, mem_univ, true_and, Equiv.apply_symm_apply]
    exact ⟨fun h k => h _, fun h k => by simpa using h (σ.symm k)⟩
  by_cases h : ∃ r, Over goal ω r
  · have h1 := share_eq_shareAt (i := σ i) (Nat.find_spec h) fun s hs => Nat.find_min h hs
    have h2 := share_eq_shareAt (goal := goal) (i := i) (ω := fun j => ω (σ j))
      ((hO _).2 (Nat.find_spec h)) fun s hs hs' => Nat.find_min h hs ((hO _).1 hs')
    rw [h1, h2]
    unfold shareAt
    rw [hL, card_map]
    simp
  · have h' : ¬ ∃ r, Over goal (fun j => ω (σ j)) r := by simpa only [hO] using h
    unfold share
    rw [dite_eq_right h, dite_eq_right h']

/-- Renaming the players does not change the race. -/
theorem winShare_perm (goal : ℕ) (p : Fin n → PMF ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    winShare goal (fun j => p (σ j)) i = winShare goal p (σ i) := by
  unfold winShare law
  have hm := measurePreserving_piCongrLeft (fun j : Fin n => scores (p j)) σ
  have := hm.integral_comp' (g := share (n := n) goal (σ i))
  rw [← this]
  congr 1
  funext ω
  have e : (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℕ → ℕ) σ) ω = fun k => ω (σ.symm k) := by
    funext k
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℕ → ℕ) σ ω (σ.symm k)
    simpa using this
  rw [e, share_comp]
  simp

theorem winShare_const (goal : ℕ) (p : PMF ℕ) (i j : Fin n) :
    winShare goal (fun _ => p) i = winShare goal (fun _ => p) j := by
  simpa using winShare_perm goal (fun _ => p) (Equiv.swap i j) i

/-- One player `i` with score distribution `q` among players with `p`: it does not matter which. -/
theorem winShare_update (goal : ℕ) (p q : PMF ℕ) (i j : Fin n) :
    winShare goal (Function.update (fun _ => p) i q) i =
      winShare goal (Function.update (fun _ => p) j q) j := by
  have h := winShare_perm goal (Function.update (fun _ => p) j q) (Equiv.swap i j) i
  rw [Equiv.swap_apply_left] at h
  rw [← h]
  congr 1
  funext k
  by_cases hk : k = i
  · subst hk; simp
  · have : Equiv.swap i j k ≠ j := fun h' => hk (by
      have := congrArg (Equiv.swap i j) h'
      simpa using this)
    simp [hk, this]

/-- A score distribution with a chance of a positive score reaches every total. -/
theorem finishes (p : PMF ℕ) (hp : p 0 ≠ 1) (goal : ℕ) :
    ∀ᵐ x ∂(scores p), ∃ r, goal ≤ total x r := by
  have hz : ∀ m, scores p {x | ∀ k, m ≤ k → x k = 0} = 0 := by
    intro m
    have hp1 : p 0 < 1 := lt_of_le_of_ne (p.coe_le_one 0) hp
    have hle : ∀ j : ℕ, scores p {x | ∀ k, m ≤ k → x k = 0} ≤ p 0 ^ j := by
      intro j
      have hsub : {x : ℕ → ℕ | ∀ k, m ≤ k → x k = 0} ⊆
          Set.pi (Finset.Ico m (m + j) : Set ℕ) (fun _ => ({0} : Set ℕ)) := by
        intro x hx k hk
        simp only [coe_Ico, Set.mem_Ico] at hk
        exact hx k hk.1
      refine (measure_mono hsub).trans ?_
      unfold scores
      rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
      simp [PMF.toMeasure_apply_singleton]
    have hlim := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp1
    exact le_antisymm (ge_of_tendsto' hlim hle) zero_le
  have hU : scores p (⋃ m, {x | ∀ k, m ≤ k → x k = 0}) = 0 := measure_iUnion_null hz
  refine measure_mono_null ?_ hU
  intro x hx
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_le] at hx
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  -- a bounded nondecreasing sequence of natural numbers is constant in the end
  obtain ⟨M, ⟨m, rfl⟩, hM⟩ : ∃ M ∈ Set.range (total x), ∀ r, total x r ≤ M := by
    have hb : BddAbove (Set.range (total x)) := ⟨goal, by rintro _ ⟨r, rfl⟩; exact (hx r).le⟩
    exact ⟨_, Nat.sSup_mem ⟨_, ⟨0, rfl⟩⟩ hb, fun r => le_csSup hb ⟨r, rfl⟩⟩
  refine ⟨m, fun k hk => ?_⟩
  have h1 := hM (k + 1)
  have h2 := total_mono x hk
  rw [total_succ] at h1
  omega

/-- **Equal players win equally often**: each has the share `1 / n`. -/
theorem winShare_equal [NeZero n] (goal : ℕ) (p : PMF ℕ) (hp : p 0 ≠ 1) (i : Fin n) :
    winShare goal (fun _ => p) i = 1 / n := by
  have hsum : ∑ j, winShare goal (fun _ : Fin n => p) j = 1 := by
    unfold winShare
    rw [← integral_finsetSum _ fun j _ => integrable_share goal _ j]
    have h0 : ∀ᵐ ω ∂(law fun _ : Fin n => p), ∃ r, goal ≤ total (ω 0) r :=
      (measurePreserving_eval (fun _ : Fin n => scores p) 0).quasiMeasurePreserving.ae
        (finishes p hp goal)
    have h1 : ∀ᵐ ω ∂(law fun _ : Fin n => p), ∑ j, share goal j ω = 1 := by
      filter_upwards [h0] with ω hω
      classical
      have h : ∃ r, Over goal ω r := ⟨hω.choose, 0, hω.choose_spec⟩
      simp_rw [share_eq_shareAt (Nat.find_spec h) fun s hs => Nat.find_min h hs]
      exact sum_shareAt _ _
    rw [integral_congr_ae h1]
    simp
  have hall : ∀ j, winShare goal (fun _ : Fin n => p) j = winShare goal (fun _ => p) i :=
    fun j => winShare_const goal p j i
  simp only [hall, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp
  linarith

end Race
