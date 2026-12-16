import CardProofs.Decision

/-!
# Certificates for backward induction

Backward induction (`DecProblem.opt`) is the optimal value, but evaluating it by its
definition takes time exponential in the horizon. A computer can instead produce a
table `V` of values, one per state, and a `rank` for every state. If

* every state of rank `0` is *terminal*: it pays `V s = payoff s`, and every action
  leaves it where it is (with weights adding up to one), and
* every other state satisfies the **Bellman equation**
  `V s = max over actions of the expected value of V after it`, and every move of
  positive probability goes to a state of *smaller* rank,

then `V s` is the optimal value from `s` with any number of moves left that is at least
`rank s` (`opt_eq_of_certificate`). Checking these conditions takes one pass over the
states, which `ModelR.lean` hands to the compiler.
-/

open Finset

namespace CardProofs

namespace DecProblem

variable {σ α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι] {P : DecProblem σ α ι}

/-- **A Bellman certificate is the optimal value.** -/
theorem opt_eq_of_certificate (V : σ → ℚ) (rank : σ → ℕ)
    (hterm : ∀ s, rank s = 0 →
      V s = P.payoff s ∧ (∀ a i, P.next s a i = s) ∧ ∀ a, ∑ i, P.p s a i = 1)
    (hlive : ∀ s, 0 < rank s →
      V s = (univ : Finset α).sup' univ_nonempty (P.Q V s) ∧
        ∀ a i, P.p s a i ≠ 0 → rank (P.next s a i) < rank s) :
    ∀ n s, rank s ≤ n → P.opt n s = V s := by
  intro n
  induction n with
  | zero =>
    intro s hs
    have h0 : rank s = 0 := Nat.le_zero.mp hs
    simp only [opt]
    exact ((hterm s h0).1).symm
  | succ n ih =>
    intro s hs
    rcases Nat.eq_zero_or_pos (rank s) with h0 | hpos
    · obtain ⟨_, hnext, hsum⟩ := hterm s h0
      have hQ : ∀ a, P.Q (P.opt n) s a = P.opt n s := by
        intro a
        simp only [Q, hnext, ← Finset.sum_mul, hsum a, one_mul]
      have hstep : P.opt (n + 1) s = P.opt n s := by
        have hQf : P.Q (P.opt n) s = fun _ => P.opt n s := funext hQ
        simp only [opt]
        rw [hQf]
        exact Finset.sup'_const _ _
      rw [hstep, ih s (by omega)]
    · obtain ⟨hv, hdec⟩ := hlive s hpos
      have hQ : ∀ a, P.Q (P.opt n) s a = P.Q V s a := by
        intro a
        unfold Q
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hp : P.p s a i = 0
        · simp [hp]
        · have := hdec a i hp
          rw [ih _ (by omega)]
      rw [hv]
      simp only [opt]
      exact congrArg _ (funext hQ)

end DecProblem

/-- `allBelow f n` checks `f i` for every `i < n`, as a loop the compiler runs in
constant stack space. -/
def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && allBelow f n

theorem allBelow_spec {f : ℕ → Bool} : ∀ {n}, allBelow f n = true → ∀ i < n, f i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact allBelow_spec h.2 i hlt
    · exact heq ▸ h.1

end CardProofs
