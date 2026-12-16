import CardProofs.Race.Basic

/-!
# The race on any probability space

`winShare` is defined on one particular space. This theorem says that it is the expected share for
any random scores that are independent and have the given distributions.
-/

open MeasureTheory ProbabilityTheory Finset

namespace Race

theorem winShare_of_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (goal : ℕ) (p : Fin n → PMF ℕ) (X : Fin n → ℕ → Ω → ℕ)
    (hm : ∀ i k, Measurable (X i k)) (hi : iIndepFun (fun (ik : Fin n × ℕ) => X ik.1 ik.2) μ)
    (hl : ∀ i k, μ.map (X i k) = (p i).toMeasure) (i : Fin n) :
    ∫ ω, share goal i (fun j k => X j k ω) ∂μ = winShare goal p i := by
  have h1 := hi.map_fun_eq_infinitePi_map fun (ik : Fin n × ℕ) => hm ik.1 ik.2
  simp_rw [hl] at h1
  have h2 := Measure.infinitePi_map_curry (fun (i : Fin n) (_ : ℕ) => (p i).toMeasure)
  rw [← h1, Measure.map_map (by fun_prop) (by fun_prop), Measure.infinitePi_eq_pi] at h2
  have h3 : μ.map (fun ω j k => X j k ω) = law p := h2
  unfold winShare
  rw [← h3, integral_map (by fun_prop) (measurable_share goal i).aestronglyMeasurable]

end Race
