import CardProofs.ModelRFacts

/-!
# Free draws and forced draws without the certificate

`ModelRFacts.lean` derives these two facts from the table of `ModelR.lean`, so they inherit the
axiom of its compiled check. They do not need it. Here they are proved for the optimal value `P.opt`
itself, with any number `n` of moves left, and use only the standard axioms.

* `free_draw_optimal`: with a Second Chance, or without a number card, drawing is optimal.
* `flip_three_le`: being made to draw `m` times is worth at most the optimal value.
-/

open Finset

namespace CardProofs

namespace ModelR

open DecProblem

/-- A finished round keeps its payoff. -/
theorem opt_of_terminal (t : Fin K) (ht : terminal t.val = true) : ∀ n, P.opt n t = P.payoff t := by
  have hnext : ∀ a i, P.next t a i = t := fun a i => by
    rw [P_next]
    apply Fin.ext
    simp only [nxt, ht, ite_true]
    exact Nat.mod_eq_of_lt t.isLt
  have hsum : ∀ a, ∑ i, P.p t a i = 1 := fun a => by
    simp only [P_p, pr, ht, ite_true]
    rw [Fin.sum_univ_succ]
    simp
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    have hQ : P.Q (P.opt n) t = fun _ => P.payoff t := by
      funext a
      simp only [Q, hnext, ← Finset.sum_mul, hsum a, one_mul, ih]
    simp only [opt, hQ]
    exact Finset.sup'_const _ _

/-- Stopping is worth the score. -/
theorem Q_opt_stay (n : ℕ) (s : Fin K) (ht : terminal s.val = false) :
    P.Q (P.opt n) s false = score (s.val / 8) := by
  obtain ⟨_, h6⟩ := live_lt ht
  have hsc := score_le _ h6
  have hlt : KL + score (s.val / 8) < K := by unfold K; omega
  have hnext : ∀ i : Fin 20, P.next s false i = ⟨KL + score (s.val / 8), hlt⟩ := by
    intro i
    rw [P_next]
    apply Fin.ext
    simp only [nxt, ht, Bool.false_eq_true, ite_false]
    exact Nat.mod_eq_of_lt hlt
  have hterm : terminal (⟨KL + score (s.val / 8), hlt⟩ : Fin K).val = true := by simp [terminal]
  unfold DecProblem.Q
  simp only [hnext, opt_of_terminal _ hterm, P_payoff, P_p, pr, ht, Bool.false_eq_true, ite_false]
  rw [Fin.sum_univ_succ]
  simp [payoffN]

/-- The optimal value is never below the points in front. -/
theorem payoff_le_opt (n : ℕ) (t : Fin K) : (payoffN t.val : ℚ) ≤ P.opt n t := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    cases ht : terminal t.val
    · obtain ⟨hs, _⟩ := live_lt ht
      have h := Q_le_opt (P := P) n t false
      rw [Q_opt_stay n t ht] at h
      simpa [payoffN, Nat.not_le.mpr hs] using h
    · rw [opt_of_terminal t ht, P_payoff]

/-- **Free draws.** In every live state with a Second Chance, or without a number card, drawing is
optimal, whatever the number of moves left. -/
theorem free_draw_optimal (n : ℕ) (s : Fin K) (ht : terminal s.val = false)
    (hfree : s.val % 2 = 1 ∨ numCount (s.val / 8) = 0) :
    P.Q (P.opt n) s true = P.opt (n + 1) s := by
  have hD : (0 : ℚ) < deck s.val := by exact_mod_cast deck_pos s.val
  have hle : P.Q (P.opt n) s false ≤ P.Q (P.opt n) s true := by
    rw [Q_opt_stay n s ht]
    have hsum : ∑ i : Fin 20, (count s.val i.val : ℚ) / deck s.val * score (s.val / 8) =
        score (s.val / 8) := by
      rw [← Finset.sum_mul, ← Finset.sum_div, sum_count, div_self hD.ne', one_mul]
    rw [← hsum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [P_p]
    simp only [pr, ht, Bool.false_eq_true, ite_false, ite_true]
    by_cases hc : count s.val i.val = 0
    · simp [hc]
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (score (s.val / 8) : ℚ) ≤ payoffN (nxt s.val true i.val % K) := by
            exact_mod_cast score_le_next s ht hfree i hc
        _ ≤ P.opt n (P.next s true i) := by rw [P_next]; exact payoff_le_opt n _
  refine le_antisymm (Q_le_opt n s true) (Finset.sup'_le _ _ fun a _ => ?_)
  cases a
  · exact hle
  · exact le_rfl

/-- **A Flip Three never helps**, stated for the optimal value itself. -/
theorem flip_three_le (m n : ℕ) (s : Fin K) : P.forced true m n s ≤ P.opt n s :=
  forced_le_opt true m n s

end ModelR

end CardProofs

