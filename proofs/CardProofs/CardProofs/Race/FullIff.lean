import CardProofs.Race.FullRace
import CardProofs.Race.Upper

/-!
# When the order switches: the full round

One player with the thresholds 27, 29, 31, 40 among players with `rho` wins more than an equal share
if and only if there are at least four players.
-/

open Finset

namespace FullRound

open CardProofs CardProofs.ModelR Race

theorem steep_iff (n : ℕ) (i : Fin n) :
    1 / (n : ℝ) < winShare 200 (Function.update (fun _ => round rho) i (round (thresholds steep))) i ↔
      4 ≤ n := by
  constructor
  · intro h
    by_contra hn
    have hn' : n = 1 ∨ n = 2 ∨ n = 3 := by have := i.isLt; omega
    rcases hn' with rfl | rfl | rfl
    · have e : Function.update (fun _ : Fin 1 => round rho) i (round (thresholds steep)) =
          fun _ => round (thresholds steep) := by
        funext j
        rw [Subsingleton.elim j i, Function.update_self]
      rw [e, winShare_equal 200 _ (zero_ne_one distSteep_eq (by decide +kernel)) i] at h
      exact lt_irrefl _ h
    · have := upper_win (a := 1) (b := 2) (R := 14) (W := 172) (B := 2 ^ 2880) (goal := 200)
        (by norm_num) distRho_eq distSteep_eq den_pos (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by norm_num) (by decide +kernel) i
      norm_num at this h
      linarith
    · have := upper_win (a := 1) (b := 3) (R := 12) (W := 172) (B := 2 ^ 2480) (goal := 200)
        (by norm_num) distRho_eq distSteep_eq den_pos (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by norm_num) (by decide +kernel) i
      norm_num at this h
      linarith
  · exact fun hn => ((rho_loses_to_steep.2.2 n hn) i).2

/-- The share with four players, to eight digits. -/
theorem steep_share_digits (i : Fin 4) :
    (25586955 : ℝ) / 100000000 <
      winShare 200 (Function.update (fun _ => round rho) i (round (thresholds steep))) i ∧
    winShare 200 (Function.update (fun _ => round rho) i (round (thresholds steep))) i <
      (25586956 : ℝ) / 100000000 := by
  constructor
  · exact_mod_cast bound_win (a := 25586955) (b := 100000000) (R := 18) (W := 172) (B := 2 ^ 3700)
      (by norm_num) distRho_eq distSteep_eq den_pos (by decide +kernel) (by decide +kernel)
      (by norm_num) (by decide +kernel) i
  · exact_mod_cast upper_win (a := 25586956) (b := 100000000) (R := 18) (W := 172) (B := 2 ^ 3700)
      (by norm_num) distRho_eq distSteep_eq den_pos (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by norm_num) (by decide +kernel) i

end FullRound
