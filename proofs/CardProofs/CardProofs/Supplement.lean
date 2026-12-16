import CardProofs.Stopping

/-!
# Two further facts used in the supplement

* `forced_eq_opt_iff`: being forced to draw loses nothing if and only if drawing is
  optimal at every forced draw that can occur.
* `fixedPoint_of_mapsTo`: a contraction that maps a nonempty closed set `B` into itself has
  exactly one fixed point in `B`, and it lies in the image of `B`. `fixedPoint_Icc` and
  `fixedPoint_Icc_prod` state it for an interval and for a pair of intervals. This is the
  step from "the program maps the interval into itself" to "the value lies in it".
-/

open Set
open scoped NNReal

namespace CardProofs

namespace StopProblem

variable {σ ι : Type*} [Fintype ι]

/-- With `n` draws allowed of which `m` are forced, drawing is optimal at each forced draw
that can occur. -/
def DrawsOptimal (P : StopProblem σ ι) : ℕ → ℕ → σ → Prop
  | 0, _, _ => True
  | _ + 1, 0, _ => True
  | m + 1, n + 1, s =>
    P.opt (n + 1) s = P.E s (P.opt n) ∧ ∀ i, 0 < P.p s i → DrawsOptimal P m n (P.next s i)

variable {P : StopProblem σ ι}

/-- If the average of `f` after a draw equals that of a larger `g`, the two agree at every
outcome of positive weight. -/
theorem eq_of_E_eq {s : σ} {f g : σ → ℚ} (h : ∀ i, f (P.next s i) ≤ g (P.next s i))
    (he : P.E s f = P.E s g) : ∀ i, 0 < P.p s i → f (P.next s i) = g (P.next s i) := by
  intro i hi
  have hle : ∀ j ∈ Finset.univ, P.p s j * f (P.next s j) ≤ P.p s j * g (P.next s j) :=
    fun j _ => mul_le_mul_of_nonneg_left (h j) (P.p_nonneg s j)
  have := (Finset.sum_eq_sum_iff_of_le hle).1 he i (Finset.mem_univ i)
  exact mul_left_cancel₀ hi.ne' this

/-- **When a forced draw costs nothing.** -/
theorem forced_eq_opt_iff : ∀ m n s, P.forced m n s = P.opt n s ↔ P.DrawsOptimal m n s := by
  intro m
  induction m with
  | zero => intro n s; simp [forced, DrawsOptimal]
  | succ m ih =>
    intro n s
    cases n with
    | zero => simp [forced, opt, DrawsOptimal]
    | succ n =>
      have hle : P.E s (P.forced m n) ≤ P.E s (P.opt n) := E_mono fun i => forced_le_opt m n _
      have hopt : P.E s (P.opt n) ≤ P.opt (n + 1) s := le_max_right _ _
      simp only [forced, DrawsOptimal]
      constructor
      · intro h
        have h1 : P.E s (P.forced m n) = P.E s (P.opt n) :=
          le_antisymm hle (hopt.trans h.symm.le)
        exact ⟨h.symm.trans h1, fun i hi =>
          (ih n _).1 (eq_of_E_eq (fun j => forced_le_opt m n _) h1 i hi)⟩
      · rintro ⟨h1, h2⟩
        rw [h1]
        exact E_congr fun i hi => (ih n _).2 (h2 i hi)

end StopProblem

/-- **A contraction of a closed set has one fixed point there, inside the image.** -/
theorem fixedPoint_of_mapsTo {α : Type*} [MetricSpace α] [CompleteSpace α] {B : Set α}
    (hB : IsClosed B) (hne : B.Nonempty) {g : α → α} (hg : MapsTo g B B) {q : ℝ≥0}
    (hq : q < 1) (hlip : LipschitzOnWith q g B) :
    ∃ r ∈ g '' B, g r = r ∧ ∀ r' ∈ B, g r' = r' → r' = r := by
  obtain ⟨x, hx⟩ := hne
  have hc : ContractingWith q (hg.restrict g B B) :=
    ⟨hq, fun x y => hlip x.2 y.2⟩
  obtain ⟨r, hrB, hr, -⟩ := hc.exists_fixedPoint' hB.isComplete hg hx (edist_ne_top _ _)
  refine ⟨r, ⟨r, hrB, hr⟩, hr, fun r' hr' he => ?_⟩
  have h1 : dist r' r ≤ q * dist r' r := by
    have := hlip.dist_le_mul r' hr' r hrB
    rwa [he, hr.eq] at this
  have hq' : (q : ℝ) < 1 := by exact_mod_cast hq
  have h2 : dist r' r ≤ 0 := by nlinarith [dist_nonneg (x := r') (y := r)]
  exact dist_le_zero.1 h2

/-- The case of one interval. -/
theorem fixedPoint_Icc {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ} (hg : MapsTo g (Icc a b) (Icc a b))
    {q : ℝ≥0} (hq : q < 1) (hlip : LipschitzOnWith q g (Icc a b)) :
    ∃ r ∈ g '' Icc a b, g r = r ∧ ∀ r' ∈ Icc a b, g r' = r' → r' = r :=
  fixedPoint_of_mapsTo isClosed_Icc (nonempty_Icc.2 hab) hg hq hlip

/-- The case of a pair of intervals. The distance of two pairs is the larger of the two
differences. -/
theorem fixedPoint_Icc_prod {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {g : ℝ × ℝ → ℝ × ℝ}
    (hg : MapsTo g (Icc a b ×ˢ Icc c d) (Icc a b ×ˢ Icc c d)) {q : ℝ≥0} (hq : q < 1)
    (hlip : LipschitzOnWith q g (Icc a b ×ˢ Icc c d)) :
    ∃ r ∈ g '' (Icc a b ×ˢ Icc c d),
      g r = r ∧ ∀ r' ∈ Icc a b ×ˢ Icc c d, g r' = r' → r' = r :=
  fixedPoint_of_mapsTo (isClosed_Icc.prod isClosed_Icc)
    ((nonempty_Icc.2 hab).prod (nonempty_Icc.2 hcd)) hg hq hlip

end CardProofs
