import CardProofs.Race.NumbersOne
import CardProofs.Race.Upper

/-!
# When the order switches: the numbers-only round

One player who draws below 26 among players with `best` wins more than an equal share if and only if
there are at least three players. Checked by the kernel.
-/

open Finset

namespace NumbersRound

open Race

/-- With one or two players "below 26" does not win more than an equal share, with three or more it
does. -/
theorem below_26_iff (n : ℕ) (i : Fin n) :
    1 / (n : ℝ) < winShare 200 (Function.update (fun _ => round 0 best) i (round 0 (below 26))) i ↔
      3 ≤ n := by
  constructor
  · intro h
    by_contra hn
    have hn' : n = 1 ∨ n = 2 := by have := i.isLt; omega
    rcases hn' with rfl | rfl
    · have e : Function.update (fun _ : Fin 1 => round 0 best) i (round 0 (below 26)) =
          fun _ => round 0 (below 26) := by
        funext j
        rw [Subsingleton.elim j i, Function.update_self]
      rw [e, winShare_equal 200 _ (not_zero dist26_eq (by decide +kernel)) i] at h
      exact lt_irrefl _ h
    · have := upper_win (a := 1) (b := 2) (R := 16) (W := 38) (B := 2 ^ 720) (goal := 200)
        (by norm_num) distBest_eq dist26_eq mult_pos (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by norm_num) (by decide +kernel) i
      norm_num at this h
      linarith
  · exact fun hn => ((more_points_fewer_wins.2.2 n hn) i).2

/-- The share with four players, to eight digits. -/
theorem share_26_digits (i : Fin 4) :
    (26622825 : ℝ) / 100000000 <
      winShare 200 (Function.update (fun _ => round 0 best) i (round 0 (below 26))) i ∧
    winShare 200 (Function.update (fun _ => round 0 best) i (round 0 (below 26))) i <
      (26622826 : ℝ) / 100000000 := by
  constructor
  · exact_mod_cast bound_win (a := 26622825) (b := 100000000) (R := 22) (W := 38) (B := 2 ^ 980)
      (by norm_num) distBest_eq dist26_eq mult_pos (by decide +kernel) (by decide +kernel)
      (by norm_num) (by decide +kernel) i
  · exact_mod_cast upper_win (a := 26622826) (b := 100000000) (R := 22) (W := 38) (B := 2 ^ 980)
      (by norm_num) distBest_eq dist26_eq mult_pos (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by norm_num) (by decide +kernel) i

end NumbersRound
