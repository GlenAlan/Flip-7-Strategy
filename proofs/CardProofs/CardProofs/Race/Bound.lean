import CardProofs.Race.Basic

/-!
# A computable lower bound for the share of one player against equal opponents

Run one player alone. Let `(r + 1, t)` be the number of rounds that the player needs and the total
then. In the race, the player with the fewest rounds wins, and among these the one with the highest
total. While nobody has reached the goal the totals of the players are independent, so the share
of a player is a sum over the pairs `(r, t)`.
-/

open MeasureTheory ProbabilityTheory Finset

namespace Race

/-- The player passes the goal in round `r + 1`, with total `t`. -/
def At (goal r t : ℕ) : Set (ℕ → ℕ) := {x | total x r < goal ∧ total x (r + 1) = t}

/-- The player has not passed the goal after `r` rounds and has less than `t` after `r + 1`. -/
def Worse (goal r t : ℕ) : Set (ℕ → ℕ) := {x | total x r < goal ∧ total x (r + 1) < t}

/-- `x ^ (n - 1) + x ^ (n - 2) * y + ... + y ^ (n - 1)`. -/
def hsum {R : Type*} [Semiring R] (n : ℕ) (x y : R) : R :=
  ∑ i ∈ range n, x ^ i * y ^ (n - 1 - i)

theorem measurableSet_At (goal r t : ℕ) : MeasurableSet (At goal r t) :=
  (measurableSet_lt (measurable_total r) measurable_const).inter
    (measurable_total (r + 1) (measurableSet_singleton t))

theorem measurableSet_Worse (goal r t : ℕ) : MeasurableSet (Worse goal r t) :=
  (measurableSet_lt (measurable_total r) measurable_const).inter
    (measurableSet_lt (measurable_total (r + 1)) measurable_const)

/-- Averaging `1 / (1 + ties)` over the number of ties. -/
theorem sum_ties (m : ℕ) (a u : ℝ) :
    ((m + 1 : ℕ) : ℝ) * ∑ J ∈ (univ : Finset (Fin m)).powerset,
      1 / ((J.card : ℝ) + 1) * (a ^ J.card * u ^ (m - J.card)) = hsum (m + 1) (u + a) u := by
  rw [sum_powerset_apply_card (fun j => 1 / ((j : ℝ) + 1) * (a ^ j * u ^ (m - j)))]
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : ((m + 1 : ℕ) : ℝ) * ∑ j ∈ range (m + 1),
      (m.choose j : ℝ) * (1 / ((j : ℝ) + 1) * (a ^ j * u ^ (m - j))) =
      ∑ j ∈ range (m + 1), ((m + 1).choose (j + 1) : ℝ) * (a ^ j * u ^ (m - j)) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have h : ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) = ((m + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq m j
    have hj : ((j : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    push_cast at h ⊢
    linear_combination (a ^ j * u ^ (m - j)) * h
  rw [h1]
  by_cases ha : a = 0
  · subst ha
    rw [sum_eq_single 0]
    · simp only [hsum, add_zero, pow_zero, one_mul, zero_add, Nat.choose_one_right, Nat.sub_zero]
      rw [sum_congr rfl (g := fun _ => u ^ m)]
      · simp
      · intro i hi
        rw [← pow_add]
        congr 1
        have := mem_range.1 hi
        omega
    · intro j _ hj
      simp [hj]
    · simp
  · apply mul_right_cancel₀ ha
    have e1 : hsum (m + 1) (u + a) u * a = (u + a) ^ (m + 1) - u ^ (m + 1) := by
      have := (Commute.all (u + a) u).geom_sum₂_mul (m + 1)
      rw [add_sub_cancel_left] at this
      exact this
    rw [e1, add_comm u a, add_pow, sum_range_succ' _ (m + 1), sum_mul]
    simp only [pow_zero, Nat.sub_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
      add_sub_cancel_right]
    refine sum_congr rfl fun j _ => ?_
    have : m + 1 - (j + 1) = m - j := by omega
    rw [this]
    ring

/-- One player with score distribution `q` and `m` opponents with score distribution `p`. -/
noncomputable def against (m : ℕ) (q p : PMF ℕ) : Fin (m + 1) → PMF ℕ :=
  Fin.cons q fun _ => p

/-- **Lower bound for the share of player 0**: the rounds up to `R` and the totals below `T`. -/
theorem share_ge (goal m R T : ℕ) (q p : PMF ℕ) :
    ∑ r ∈ range R, ∑ t ∈ Ico goal T, (scores q).real (At goal r t) *
        hsum (m + 1) ((scores p).real (Worse goal r t) + (scores p).real (At goal r t))
          ((scores p).real (Worse goal r t)) ≤
      ((m + 1 : ℕ) : ℝ) * winShare goal (against m q p) 0 := by
  classical
  -- the event that player 0 finishes at `(r, t)` and exactly the opponents in `J` tie
  let E : ℕ × ℕ → Finset (Fin m) → Set (Fin (m + 1) → ℕ → ℕ) := fun k J =>
    Set.pi Set.univ (Fin.cons (At goal k.1 k.2)
      fun j => if j ∈ J then At goal k.1 k.2 else Worse goal k.1 k.2)
  have hEm : ∀ k J, MeasurableSet (E k J) := by
    intro k J
    refine MeasurableSet.univ_pi fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact measurableSet_At _ _ _
    · simp only [Fin.cons_succ]
      split_ifs
      · exact measurableSet_At _ _ _
      · exact measurableSet_Worse _ _ _
  have hEp : ∀ k J, (law (against m q p)).real (E k J) = (scores q).real (At goal k.1 k.2) *
      ((scores p).real (At goal k.1 k.2) ^ J.card *
        (scores p).real (Worse goal k.1 k.2) ^ (m - J.card)) := by
    intro k J
    simp only [E, law, measureReal_def, Measure.pi_pi]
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
  -- pointwise bound
  have hpt : ∀ ω, ∑ k ∈ range R ×ˢ Ico goal T, ∑ J ∈ (univ : Finset (Fin m)).powerset,
      (E k J).indicator (fun _ => 1 / ((J.card : ℝ) + 1)) ω ≤ share goal 0 ω := by
    intro ω
    -- an event that occurs decides the race
    have key : ∀ k J, goal ≤ k.2 → ω ∈ E k J →
        (Over goal ω (k.1 + 1) ∧ ∀ s < k.1 + 1, ¬ Over goal ω s) ∧ total (ω 0) (k.1 + 1) = k.2 ∧
          J = univ.filter (fun j => total (ω (Fin.succ j)) (k.1 + 1) = k.2) ∧
          leaders ω (k.1 + 1) = insert 0 (J.map (Fin.succEmb m)) := by
      intro k J hk hω
      have h0 : ω 0 ∈ At goal k.1 k.2 := hω 0 (Set.mem_univ _)
      have hs : ∀ j : Fin m, ω j.succ ∈ if j ∈ J then At goal k.1 k.2 else Worse goal k.1 k.2 :=
        fun j => hω j.succ (Set.mem_univ _)
      have hlow : ∀ i, total (ω i) k.1 < goal := by
        intro i
        refine Fin.cases h0.1 (fun j => ?_) i
        have := hs j
        split_ifs at this <;> exact this.1
      have hJ : ∀ j : Fin m, (j ∈ J ↔ total (ω j.succ) (k.1 + 1) = k.2) := by
        intro j
        have := hs j
        split_ifs at this with hj
        · exact iff_of_true hj this.2
        · exact iff_of_false hj (ne_of_lt this.2)
      have hle : ∀ i, total (ω i) (k.1 + 1) ≤ k.2 := by
        intro i
        refine Fin.cases h0.2.le (fun j => ?_) i
        have := hs j
        split_ifs at this
        · exact this.2.le
        · exact this.2.le
      refine ⟨⟨⟨0, by rw [h0.2]; exact hk⟩, ?_⟩, h0.2, ?_, ?_⟩
      · rintro s hs' ⟨i, hi⟩
        have := total_mono (ω i) (Nat.le_of_lt_succ hs')
        have := hlow i
        omega
      · ext j; simp [hJ]
      · ext i
        simp only [leaders, mem_filter, mem_univ, true_and, mem_insert, mem_map, Fin.coe_succEmb]
        constructor
        · intro h
          have hi : total (ω i) (k.1 + 1) = k.2 := le_antisymm (hle i) (h0.2 ▸ h 0)
          revert hi
          refine Fin.cases (fun _ => Or.inl rfl) (fun j hj => Or.inr ⟨j, (hJ j).2 hj, rfl⟩) i
        · rintro (rfl | ⟨j, hj, rfl⟩) j'
          · rw [h0.2]; exact hle j'
          · rw [(hJ j).1 hj]; exact hle j'
    by_cases h : ∃ k ∈ range R ×ˢ Ico goal T, ∃ J, ω ∈ E k J
    · obtain ⟨k, hk, J, hJ⟩ := h
      have hg : ∀ k ∈ range R ×ˢ Ico goal T, goal ≤ k.2 := fun k hk =>
        (mem_Ico.1 (mem_product.1 hk).2).1
      obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := key k J (hg k hk) hJ
      have huniq : ∀ k' ∈ range R ×ˢ Ico goal T, ∀ J', ω ∈ E k' J' → k' = k ∧ J' = J := by
        intro k' hk' J' hJ'
        obtain ⟨⟨h1', h2'⟩, h3', h4', -⟩ := key k' J' (hg k' hk') hJ'
        have e1 : k'.1 = k.1 := by
          rcases lt_trichotomy k'.1 k.1 with h | h | h
          · exact absurd h1' (h2 _ (by omega))
          · exact h
          · exact absurd h1 (h2' _ (by omega))
        have e2 : k'.2 = k.2 := by rw [← h3, ← h3', e1]
        refine ⟨Prod.ext e1 e2, ?_⟩
        rw [h4, h4', e1, e2]
      rw [sum_eq_single_of_mem k hk, sum_eq_single_of_mem J (mem_powerset.2 (subset_univ _)),
        Set.indicator_of_mem hJ, share_eq_shareAt h1 h2]
      · unfold shareAt
        rw [h5]
        have h0 : (0 : Fin (m + 1)) ∉ J.map (Fin.succEmb m) := by simp [Fin.succ_ne_zero]
        simp [card_insert_of_notMem h0]
      · intro J' _ hne
        exact Set.indicator_of_notMem (fun h' => hne (huniq k hk J' h').2) _
      · intro k' hk' hne
        exact sum_eq_zero fun J' _ =>
          Set.indicator_of_notMem (fun h' => hne (huniq k' hk' J' h').1) _
    · push Not at h
      rw [sum_eq_zero]
      · exact share_nonneg _ _ _
      · exact fun k hk => sum_eq_zero fun J _ => Set.indicator_of_notMem (h k hk J) _
  -- integrate
  have hint : ∀ k J, Integrable ((E k J).indicator fun _ => 1 / ((J.card : ℝ) + 1))
      (law (against m q p)) := fun k J => (integrable_const _).indicator (hEm k J)
  have hI := integral_mono (μ := law (against m q p))
    (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun J _ => hint k J)
    (integrable_share goal _ 0) hpt
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun J _ => hint k J] at hI
  simp_rw [integral_finsetSum _ fun J _ => hint _ J, integral_indicator_const _ (hEm _ _),
    hEp, smul_eq_mul] at hI
  have hn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hI hn)
  rw [← sum_product', mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_ties, mul_left_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun J _ => ?_
  ring

end Race
