import CardProofs.Race.NumbersRace

/-!
# One decision

`best` is the rule with the most points in the numbers-only round. It stops with 2, 3, 5, 7, 8, where
the two sides of its test are 500 and 499. `changed` draws there and agrees with `best` on all other
hands. It scores less. But in a race to 200, one player with `changed` among any number `n - 1 ≥ 1` of
players with `best` wins more than `1 / n`.

Everything is checked by Lean's kernel.
-/

open Finset

namespace NumbersRound

open CardProofs.Numbers Race

/-- `best`, except that it draws with 2, 3, 5, 7, 8. -/
def changed (S : Finset (Fin 13)) : Bool := best S || decide (S = {2, 3, 5, 7, 8})

/-- `best` stops there. -/
theorem best_stops : best {2, 3, 5, 7, 8} = false := by
  have h : hand 428 = {2, 3, 5, 7, 8} := by decide +kernel
  rw [← h, ← bestN_eq 428 (by rw [h]; decide)]
  decide +kernel

def changedN (m : ℕ) : Bool := bestN m || Nat.beq (m % 2 ^ 13) 428

theorem hand_eq_iff (m : ℕ) : hand m = {2, 3, 5, 7, 8} ↔ m % 2 ^ 13 = 428 := by
  have h : hand 428 = {2, 3, 5, 7, 8} := by decide +kernel
  rw [← h]
  constructor
  · intro e
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < 13
    · have := congrArg (fun S => decide ((⟨i, hi⟩ : Fin 13) ∈ S)) e
      simp only [mem_hand, decide_eq_decide] at this
      simp only [hi, decide_true, Bool.true_and]
      exact Bool.eq_iff_iff.2 this
    · have h2 : (428 : ℕ) < 2 ^ i :=
        lt_of_lt_of_le (by norm_num : (428 : ℕ) < 2 ^ 13) (Nat.pow_le_pow_right (by norm_num) (by omega))
      simp [hi, Nat.testBit_lt_two_pow h2]
  · intro e
    ext i
    rw [mem_hand, mem_hand, ← e, Nat.testBit_mod_two_pow]
    simp [i.isLt]

theorem changedN_eq (m : ℕ) (h : (hand m).card < 7) : changedN m = changed (hand m) := by
  unfold changedN changed
  rw [bestN_eq m h]
  congr 1
  rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq, hand_eq_iff]

/-- The distribution of the score of `changed`, times `79 * 78 * 77 * 76 * 75 * 74 * 73`. -/
def distChanged : List ℕ :=
  [4539016780920, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3628800,
  583809177600, 1199928801384, 993102473712, 1063101594276, 1057163921616, 1083517753716,
  935219392236, 852077906376, 762456006576, 565836783528, 434601885396, 295338220080,
  166128474768, 68221704408, 9452387808, 741830400]

theorem distChanged_eq (x : ℕ) : (round 0 changed x).toReal * (mult 7 : ℕ) = distChanged.getD x 0 :=
  round_eq 0 changed changedN distChanged changedN_eq (by decide +kernel) x

theorem cert_changed :
    cert distBest distChanged (mult 7) 200 21 38 (2 ^ 930) 2 29 369 1000024 1000000 = true := by
  decide +kernel

/-- **One decision.** `best` has the largest expected score of all rules, and `changed` a smaller one.
But in a race to 200 among any number `n ≥ 2` of players, a player with `changed` wins more than
`1 / n` against `n - 1` players with `best`. A player with `best` in their place wins `1 / n`. -/
theorem one_decision :
    (∀ rule : Finset (Fin 13) → Bool, mean (round 0 rule) ≤ mean (round 0 best)) ∧
    mean (round 0 changed) < mean (round 0 best) ∧
    ∀ n, 2 ≤ n → ∀ i : Fin n,
      winShare 200 (fun _ => round 0 best) i = 1 / n ∧
      1 / n < winShare 200 (Function.update (fun _ => round 0 best) i (round 0 changed)) i := by
  refine ⟨best_optimal, ?_, fun n hn i => ⟨?_, ?_⟩⟩
  · rw [mean_eq mult_pos distChanged_eq, mean_eq mult_pos distBest_eq]
    refine div_lt_div_of_pos_right ?_ (by exact_mod_cast mult_pos)
    exact_mod_cast (by decide +kernel :
      ∑ x ∈ range distChanged.length, distChanged.getD x 0 * x <
        ∑ x ∈ range distBest.length, distBest.getD x 0 * x)
  · have : NeZero n := ⟨by omega⟩
    exact winShare_equal 200 _ (not_zero distBest_eq (by decide +kernel)) i
  · exact cert_win (by norm_num) distBest_eq distChanged_eq mult_pos (by decide +kernel)
      (by decide +kernel) (by norm_num) cert_changed hn i

/-- With four players, "below 26" wins more than 26.62% against three players with `best`. -/
theorem share_26 (i : Fin 4) : (2662 : ℝ) / 10000 <
    winShare 200 (Function.update (fun _ => round 0 best) i (round 0 (below 26))) i := by
  exact_mod_cast bound_win (a := 2662) (b := 10000) (R := 18) (W := 38) (B := 2 ^ 800)
    (by norm_num) distBest_eq dist26_eq mult_pos (by decide +kernel) (by decide +kernel)
    (by norm_num) (by decide +kernel) i

end NumbersRound
