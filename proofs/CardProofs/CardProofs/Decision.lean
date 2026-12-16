import Mathlib

/-!
# Finite-horizon decision problems

The general form of `Stopping.lean`: in every state you pick one of finitely many
actions `a`, and a random outcome `i` then happens with weight `p s a i` and moves you to
`next s a i`. When no moves are left you collect `payoff`. A whole game against
opponents who play a fixed strategy has this form (the state records everything, the
opponents' replies are part of the randomness), with actions such as hit, stay and
whom to target.

* `val_le_opt`: no policy beats backward induction.
* `val_greedy`: the greedy policy for the backward-induction values attains them.
* `val_eq_opt_of_no_gain`: a policy that no single change of decision improves (when
  the policy is followed afterwards) is optimal. A rollout audit checks exactly this
  condition at sampled decisions.
-/

open Finset

namespace CardProofs

/-- A decision problem with states `σ`, actions `α` and outcomes `ι`. -/
structure DecProblem (σ α ι : Type*) [Fintype α] [Nonempty α] [Fintype ι] where
  /-- Value when no moves are left. -/
  payoff : σ → ℚ
  /-- Weight (probability) of outcome `i` after action `a`. -/
  p : σ → α → ι → ℚ
  /-- State after action `a` and outcome `i`. -/
  next : σ → α → ι → σ
  p_nonneg : ∀ s a i, 0 ≤ p s a i

/-- A (Markov) policy: the action in state `s` with `n` moves left. -/
abbrev DPolicy (σ α : Type*) := ℕ → σ → α

namespace DecProblem

variable {σ α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι] (P : DecProblem σ α ι)

/-- Expected value of `f` after action `a` in `s`. -/
def Q (f : σ → ℚ) (s : σ) (a : α) : ℚ := ∑ i, P.p s a i * f (P.next s a i)

/-- Value of following `π` from `s` with `n` moves left. -/
def val (π : DPolicy σ α) : ℕ → σ → ℚ
  | 0, s => P.payoff s
  | n + 1, s => P.Q (val π n) s (π (n + 1) s)

/-- Optimal value with `n` moves left (backward induction). -/
def opt : ℕ → σ → ℚ
  | 0, s => P.payoff s
  | n + 1, s => (univ : Finset α).sup' univ_nonempty (P.Q (opt n) s)

variable {P}

theorem Q_mono {f g : σ → ℚ} (h : ∀ s, f s ≤ g s) (s : σ) (a : α) : P.Q f s a ≤ P.Q g s a :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (P.p_nonneg s a i)

theorem Q_le_opt (n : ℕ) (s : σ) (a : α) : P.Q (P.opt n) s a ≤ P.opt (n + 1) s :=
  Finset.le_sup' (P.Q (P.opt n) s) (mem_univ a)

/-- No policy beats backward induction. -/
theorem val_le_opt (π : DPolicy σ α) : ∀ n s, P.val π n s ≤ P.opt n s := by
  intro n
  induction n with
  | zero => intro s; exact le_rfl
  | succ n ih =>
    intro s
    exact le_trans (Q_mono ih s _) (Q_le_opt n s _)

/-- An action that attains the maximum in the backward-induction step. -/
noncomputable def greedy : DPolicy σ α
  | 0, _ => Classical.arbitrary α
  | n + 1, s => Classical.choose
      (Finset.exists_mem_eq_sup' (univ_nonempty (α := α)) (P.Q (P.opt n) s))

theorem greedy_spec (n : ℕ) (s : σ) : P.Q (P.opt n) s (P.greedy (n + 1) s) = P.opt (n + 1) s :=
  (Classical.choose_spec
    (Finset.exists_mem_eq_sup' (univ_nonempty (α := α)) (P.Q (P.opt n) s))).2.symm

/-- The greedy policy attains the optimal value, so it is optimal. -/
theorem val_greedy : ∀ n s, P.val P.greedy n s = P.opt n s := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    have hfun : P.val P.greedy n = P.opt n := funext ih
    simp only [val, hfun]
    exact greedy_spec n s

/-- **No single change helps, so the policy is optimal.** If in every state no action,
followed by the policy, does better than the policy's own action, the policy attains
the optimal value. -/
theorem val_eq_opt_of_no_gain (π : DPolicy σ α)
    (h : ∀ n s a, P.Q (P.val π n) s a ≤ P.val π (n + 1) s) :
    ∀ n s, P.val π n s = P.opt n s := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    have hfun : P.val π n = P.opt n := funext ih
    refine le_antisymm (val_le_opt π (n + 1) s) ?_
    simp only [opt]
    refine Finset.sup'_le _ _ fun a _ => ?_
    rw [← hfun]
    exact h n s a

end DecProblem

end CardProofs
