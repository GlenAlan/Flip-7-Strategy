import Mathlib

/-!
# Finite-horizon stopping problems

In every state you may *stop* and collect a payoff, or *draw*: a random outcome
`i` happens with weight `p s i` and moves you to `next s i`. A policy says, with `n`
draws still allowed, whether to draw. We prove:

* `val_le_opt`, `val_greedy`: backward induction gives the optimal value, and the
  greedy policy for it attains it (so it is optimal among all policies).
* `ola_optimal`: if the problem is *monotone* (whenever the one-step look-ahead rule
  says stop, it also says stop in every state a draw can lead to), then the one-step
  look-ahead rule is optimal.
* `opt_draw_of_no_loss`: if drawing once and then stopping is at least as good as
  stopping now, drawing is optimal.
* `forced_le_opt`: being forced to draw some number of times, then playing optimally,
  is never better than playing optimally from the start.
* `val_eq_opt_of_no_gain`: a policy that no single change of decision improves (followed
  by the policy itself) is optimal.

Weights only need to be nonnegative for these proofs.
-/

open Finset

namespace CardProofs

/-- A stopping problem with states `σ` and draw outcomes `ι`. -/
structure StopProblem (σ ι : Type*) [Fintype ι] where
  /-- Payoff for stopping. -/
  stop : σ → ℚ
  /-- Weight (probability) of outcome `i` when drawing. -/
  p : σ → ι → ℚ
  /-- State after outcome `i`. -/
  next : σ → ι → σ
  p_nonneg : ∀ s i, 0 ≤ p s i

/-- A (Markov) policy: with `n` draws still allowed in state `s`, draw iff `true`. -/
abbrev Policy (σ : Type*) := ℕ → σ → Bool

namespace StopProblem

variable {σ ι : Type*} [Fintype ι] (P : StopProblem σ ι)

/-- Expected value of `f` after one draw from `s`. -/
def E (s : σ) (f : σ → ℚ) : ℚ := ∑ i, P.p s i * f (P.next s i)

/-- Value of following `π` from `s` with at most `n` more draws. -/
def val (π : Policy σ) : ℕ → σ → ℚ
  | 0, s => P.stop s
  | n + 1, s => if π (n + 1) s then P.E s (val π n) else P.stop s

/-- Optimal value with at most `n` more draws (backward induction). -/
def opt : ℕ → σ → ℚ
  | 0, s => P.stop s
  | n + 1, s => max (P.stop s) (P.E s (opt n))

/-- Draw iff drawing beats stopping, given optimal play afterwards. -/
def greedy : Policy σ
  | 0, _ => false
  | n + 1, s => decide (P.stop s < P.E s (P.opt n))

/-- One-step look-ahead: draw iff drawing once and then stopping beats stopping now. -/
def ola : Policy σ := fun _ s => decide (P.stop s < P.E s P.stop)

/-- States where the one-step look-ahead rule stops. -/
def StopSet (s : σ) : Prop := P.E s P.stop ≤ P.stop s

/-- Monotone: from a state where the look-ahead rule stops, every outcome of positive
weight leads to a state where it stops too. -/
def Monotone : Prop := ∀ s i, P.StopSet s → 0 < P.p s i → P.StopSet (P.next s i)

variable {P}

theorem E_mono {s : σ} {f g : σ → ℚ} (h : ∀ i, f (P.next s i) ≤ g (P.next s i)) :
    P.E s f ≤ P.E s g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (P.p_nonneg s i)

/-- Outcomes of weight zero do not matter. -/
theorem E_congr {s : σ} {f g : σ → ℚ}
    (h : ∀ i, 0 < P.p s i → f (P.next s i) = g (P.next s i)) : P.E s f = P.E s g := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (P.p_nonneg s i).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul, zero_mul]
  · rw [h i hpos]

theorem stop_le_opt (n : ℕ) (s : σ) : P.stop s ≤ P.opt n s := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

/-- No policy beats backward induction. -/
theorem val_le_opt (π : Policy σ) : ∀ n s, P.val π n s ≤ P.opt n s := by
  intro n
  induction n with
  | zero => intro s; exact le_rfl
  | succ n ih =>
    intro s
    simp only [val, opt]
    split
    · exact le_trans (E_mono fun i => ih _) (le_max_right _ _)
    · exact le_max_left _ _

/-- The greedy policy attains the optimal value. -/
theorem val_greedy : ∀ n s, P.val P.greedy n s = P.opt n s := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    have hfun : P.val P.greedy n = P.opt n := funext ih
    simp only [val, opt, greedy, hfun, decide_eq_true_eq]
    split
    · next h => exact (max_eq_right h.le).symm
    · next h => exact (max_eq_left (not_lt.mp h)).symm

/-- Optimality: the greedy policy is at least as good as any policy. -/
theorem greedy_optimal (π : Policy σ) (n : ℕ) (s : σ) :
    P.val π n s ≤ P.val P.greedy n s := by
  rw [val_greedy]; exact val_le_opt π n s

/-- In a monotone problem, wherever the look-ahead rule stops, stopping is optimal. -/
theorem opt_eq_stop (hm : P.Monotone) : ∀ n s, P.StopSet s → P.opt n s = P.stop s := by
  intro n
  induction n with
  | zero => intro s _; rfl
  | succ n ih =>
    intro s hs
    have hE : P.E s (P.opt n) = P.E s P.stop :=
      E_congr fun i hi => ih _ (hm s i hs hi)
    simp only [opt, hE]
    exact max_eq_left hs

/-- **One-step look-ahead theorem.** In a monotone problem the look-ahead rule is
optimal: it attains the backward-induction value. -/
theorem ola_optimal (hm : P.Monotone) : ∀ n s, P.val P.ola n s = P.opt n s := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    have hfun : P.val P.ola n = P.opt n := funext ih
    by_cases h : P.stop s < P.E s P.stop
    · have hle : P.stop s ≤ P.E s (P.opt n) :=
        le_trans h.le (E_mono fun i => stop_le_opt n _)
      simp only [val, ola, h, decide_true, ite_true, hfun, opt]
      exact (max_eq_right hle).symm
    · have hs : P.StopSet s := not_lt.mp h
      rw [opt_eq_stop hm (n + 1) s hs]
      simp only [val, ola, h, decide_false, Bool.false_eq_true, ite_false]

/-- In a monotone problem, the look-ahead rule is at least as good as any policy. -/
theorem ola_ge (hm : P.Monotone) (π : Policy σ) (n : ℕ) (s : σ) :
    P.val π n s ≤ P.val P.ola n s := by
  rw [ola_optimal hm]; exact val_le_opt π n s

/-- If one draw followed by stopping is at least as good as stopping now, then drawing
is optimal: the optimal value is the value of drawing. -/
theorem opt_draw_of_no_loss {s : σ} (h : P.stop s ≤ P.E s P.stop) (n : ℕ) :
    P.opt (n + 1) s = P.E s (P.opt n) := by
  simp only [opt]
  exact max_eq_right (le_trans h (E_mono fun i => stop_le_opt n _))

/-- **No single change helps, so the policy is optimal.** If, everywhere, neither
stopping nor drawing once and then following `π` beats following `π`, then `π` attains
the optimal value. (This is what a rollout audit checks, decision by decision.) -/
theorem val_eq_opt_of_no_gain (π : Policy σ)
    (h : ∀ n s, P.stop s ≤ P.val π (n + 1) s ∧ P.E s (P.val π n) ≤ P.val π (n + 1) s) :
    ∀ n s, P.val π n s = P.opt n s := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    have hfun : P.val π n = P.opt n := funext ih
    refine le_antisymm (val_le_opt π (n + 1) s) ?_
    simp only [opt]
    rw [← hfun]
    exact max_le (h n s).1 (h n s).2

variable (P) in
/-- Value when forced to draw `m` more times (while draws are allowed) and then playing
optimally with `n` draws allowed in all. -/
def forced : ℕ → ℕ → σ → ℚ
  | 0, n, s => P.opt n s
  | _ + 1, 0, s => P.stop s
  | m + 1, n + 1, s => P.E s (forced m n)

/-- A forced draw never helps: being made to draw `m` times (a Flip Three, say) and then
playing optimally is worth at most the optimal value. -/
theorem forced_le_opt : ∀ m n s, P.forced m n s ≤ P.opt n s := by
  intro m
  induction m with
  | zero => intro n s; exact le_rfl
  | succ m ih =>
    intro n s
    cases n with
    | zero => exact le_rfl
    | succ n =>
      simp only [forced, opt]
      exact le_trans (E_mono fun i => ih n _) (le_max_right _ _)

end StopProblem

end CardProofs
