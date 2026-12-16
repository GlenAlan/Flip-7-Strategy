import CardProofs.Race.FullData

/-!
# More points, fewer wins: the full round

`rho` has the largest expected score of all policies for the full round. In a race to 200:

* `rho_loses_to_steep`: with any number `n ≥ 4` of players, a player with the thresholds 27, 29, 31
  and 40 for three to six numbers wins more than `1 / n` against `n - 1` players with `rho`.
* `rho_never_best`: one policy does so for every `n ≥ 2`.
* `twenty_loses_to_twentynine`: two fixed thresholds, for every `n ≥ 2`.

The distributions of the scores and the optimality of `rho` are checked by compiled code
(`native_decide`). Everything else, including the races, is checked by the kernel.
-/

open Finset

namespace FullRound

open CardProofs CardProofs.ModelR Race

/-- With this unit the optimal values at all states where both choices are equally good are whole
numbers. -/
def unit : ℕ := 73 * 74 * 75 * 76 * 77 * 78 * 79

def rhoTable : Array ℕ × Array ℕ := table unit

/-- Draw with two numbers, and below 27, 29, 31, 40 with three to six. -/
def steep : ℕ → ℕ
  | 3 => 27 | 4 => 29 | 5 => 31 | 6 => 40 | _ => 1000

/-! ### A policy for every number of players

`star` maximises the expected `utility` of the score instead of the expected score. -/

/-- Fill a table of the expected utility for `n` states, the last ones first. -/
def fillStar (S : ℕ) : ℕ → Array ℕ → Array ℕ
  | 0, lo => lo
  | n + 1, lo =>
    let s := order n
    let v := rd utility (payoffN s) * S
    if terminal s then fillStar S n (lo.modify s fun _ => v)
    else
      let a := max (acc lo s 20 / deck s) v
      fillStar S n (lo.modify s fun _ => a)

def starTable : Array ℕ :=
  fillStar unit KL (Array.ofFn fun s : Fin K => if KL ≤ s.val then rd utility (s.val - KL) * unit else 0)

def starN (T : Array ℕ) (s : ℕ) : Bool :=
  decide (rd utility (score (s / 8)) * unit * deck s < acc T s 20)

/-- Draw if and only if this has a larger expected utility than stopping. -/
def star (s : Fin K) : Bool := starN starTable s.val

/-! ### The compiled checks -/

set_option linter.style.native false in
theorem rhoTable_ok : tableOk unit rhoTable = true := by native_decide

set_option linter.style.native false in
theorem rho_ok : histOk (rhoN unit rhoTable.1) den distRho = true := by native_decide

set_option linter.style.native false in
theorem steep_ok : histOk (thresholdsN steep) den distSteep = true := by native_decide

set_option linter.style.native false in
theorem star_ok : histOk (starN starTable) den distStar = true := by native_decide

set_option linter.style.native false in
theorem t20_ok : histOk (thresholdsN fun _ => 20) den dist20 = true := by native_decide

set_option linter.style.native false in
theorem t29_ok : histOk (thresholdsN fun _ => 29) den dist29 = true := by native_decide

/-! ### The distributions -/

theorem isGood : Good := good rhoTable_ok

theorem den_pos : 0 < den := by decide +kernel

theorem distRho_eq (x : ℕ) : (round rho x).toReal * den = distRho.getD x 0 :=
  round_eq isGood rho (rhoN unit rhoTable.1) den den_pos distRho
    (fun s ht => rhoN_eq rhoTable_ok (by decide) s ht) rho_ok x

theorem distSteep_eq (x : ℕ) : (round (thresholds steep) x).toReal * den = distSteep.getD x 0 :=
  round_eq isGood _ (thresholdsN steep) den den_pos distSteep (fun _ _ => rfl) steep_ok x

theorem distStar_eq (x : ℕ) : (round star x).toReal * den = distStar.getD x 0 :=
  round_eq isGood _ (starN starTable) den den_pos distStar (fun _ _ => rfl) star_ok x

theorem dist20_eq (x : ℕ) : (round (thresholds fun _ => 20) x).toReal * den = dist20.getD x 0 :=
  round_eq isGood _ (thresholdsN fun _ => 20) den den_pos dist20 (fun _ _ => rfl) t20_ok x

theorem dist29_eq (x : ℕ) : (round (thresholds fun _ => 29) x).toReal * den = dist29.getD x 0 :=
  round_eq isGood _ (thresholdsN fun _ => 29) den den_pos dist29 (fun _ _ => rfl) t29_ok x

theorem mean_lt {p q : PMF ℕ} {P Q : List ℕ} (hP : ∀ i, (p i).toReal * den = P.getD i 0)
    (hQ : ∀ i, (q i).toReal * den = Q.getD i 0)
    (h : ∑ x ∈ range Q.length, Q.getD x 0 * x < ∑ x ∈ range P.length, P.getD x 0 * x) :
    mean q < mean p := by
  rw [mean_eq den_pos hP, mean_eq den_pos hQ]
  exact div_lt_div_of_pos_right (by exact_mod_cast h) (by exact_mod_cast den_pos)

theorem zero_ne_one {p : PMF ℕ} {P : List ℕ} (hP : ∀ i, (p i).toReal * den = P.getD i 0)
    (h : P.getD 0 0 ≠ den) : p 0 ≠ 1 := by
  intro h0
  have := hP 0
  rw [h0, ENNReal.toReal_one, one_mul] at this
  exact h (by exact_mod_cast this.symm)

/-! ### The races, checked by the kernel -/

theorem cert_steep :
    cert distRho distSteep den 200 10 172 (2 ^ 2030) 4 10 1353 1113 1000 = true := by
  decide +kernel

theorem cert_star :
    cert distRho distStar den 200 15 172 (2 ^ 3040) 2 9 1541 1004 1000 = true := by
  decide +kernel

theorem cert_20_29 : cert dist20 dist29 den 200 12 172 (2 ^ 2440) 2 5 1495 1345 1000 = true := by
  decide +kernel

/-- **More points, fewer wins.** `rho` has the largest expected score of all policies, also of those
that look at the number of moves left, and a larger one than the thresholds 27, 29, 31, 40. But in a
race to 200 among any number `n ≥ 4` of players, a player with these thresholds wins more than `1 / n`
against `n - 1` players with `rho`. A player with `rho` in their place wins exactly `1 / n`. -/
theorem rho_loses_to_steep :
    (∀ π : DPolicy (Fin K) Bool, (P.val π 33 start : ℝ) ≤ mean (round rho)) ∧
    mean (round (thresholds steep)) < mean (round rho) ∧
    ∀ n, 4 ≤ n → ∀ i : Fin n,
      winShare 200 (fun _ => round rho) i = 1 / n ∧
      1 / n < winShare 200 (Function.update (fun _ => round rho) i (round (thresholds steep))) i := by
  refine ⟨rho_optimal isGood, mean_lt distRho_eq distSteep_eq (by decide +kernel), fun n hn i => ⟨?_, ?_⟩⟩
  · have : NeZero n := ⟨by omega⟩
    exact winShare_equal 200 _ (zero_ne_one distRho_eq (by decide +kernel)) i
  · exact cert_win (by norm_num) distRho_eq distSteep_eq den_pos (by decide +kernel)
      (by decide +kernel) (by norm_num) cert_steep hn i

/-- With four players the share is larger than 25.58%. -/
theorem steep_share (i : Fin 4) : (2558 : ℝ) / 10000 <
    winShare 200 (Function.update (fun _ => round rho) i (round (thresholds steep))) i := by
  exact_mod_cast bound_win (a := 2558) (b := 10000) (R := 14) (W := 172) (B := 2 ^ 2840)
    (by norm_num) distRho_eq distSteep_eq den_pos (by decide +kernel) (by decide +kernel)
    (by norm_num) (by decide +kernel) i

/-- **The policy with the most points is not the best for winning, for any number of players.** One
policy with a smaller expected score wins more than `1 / n` against `n - 1` players with `rho`, for
every `n ≥ 2`. -/
theorem rho_never_best : ∃ B : Fin K → Bool,
    mean (round B) < mean (round rho) ∧
    ∀ n, 2 ≤ n → ∀ i : Fin n,
      winShare 200 (fun _ => round rho) i = 1 / n ∧
      1 / n < winShare 200 (Function.update (fun _ => round rho) i (round B)) i := by
  refine ⟨star, mean_lt distRho_eq distStar_eq (by decide +kernel), fun n hn i => ⟨?_, ?_⟩⟩
  · have : NeZero n := ⟨by omega⟩
    exact winShare_equal 200 _ (zero_ne_one distRho_eq (by decide +kernel)) i
  · exact cert_win (by norm_num) distRho_eq distStar_eq den_pos (by decide +kernel)
      (by decide +kernel) (by norm_num) cert_star hn i

/-- **Two fixed thresholds.** "Stop at 20" scores more than "stop at 29", but wins less than an equal
share against it, for every number `n ≥ 2` of players. -/
theorem twenty_loses_to_twentynine :
    mean (round (thresholds fun _ => 29)) < mean (round (thresholds fun _ => 20)) ∧
    ∀ n, 2 ≤ n → ∀ i : Fin n,
      winShare 200 (fun _ => round (thresholds fun _ => 20)) i = 1 / n ∧
      1 / n < winShare 200 (Function.update (fun _ => round (thresholds fun _ => 20)) i
        (round (thresholds fun _ => 29))) i := by
  refine ⟨mean_lt dist20_eq dist29_eq (by decide +kernel), fun n hn i => ⟨?_, ?_⟩⟩
  · have : NeZero n := ⟨by omega⟩
    exact winShare_equal 200 _ (zero_ne_one dist20_eq (by decide +kernel)) i
  · exact cert_win (by norm_num) dist20_eq dist29_eq den_pos (by decide +kernel)
      (by decide +kernel) (by norm_num) cert_20_29 hn i

end FullRound
