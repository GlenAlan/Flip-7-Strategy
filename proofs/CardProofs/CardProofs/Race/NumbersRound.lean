import CardProofs.Race.Cert
import CardProofs.Numbers

/-!
# One round with number cards only

The deck holds one 0 and `n` copies of each `n` from 1 to 12. A player draws cards one by one, all
cards left being equally likely. Drawing a number that they hold ends the round with no points.
Otherwise the player may stop and scores the sum of their numbers. Seven different numbers end the
round, with `b` extra points. A rule says for each hand whether to draw.
-/

open Finset

namespace NumbersRound

open CardProofs CardProofs.Numbers Race

/-- Copies of number `i` left in the deck when the player holds `S`. -/
def left (S : Finset (Fin 13)) (i : Fin 13) : ℕ := if i ∈ S then deckCount i - 1 else deckCount i

theorem left_add (S : Finset (Fin 13)) (i : Fin 13) :
    left S i + (if i ∈ S then 1 else 0) = deckCount i := by
  have : 1 ≤ deckCount i := by revert i; decide
  unfold left
  split_ifs <;> omega

/-- 79 cards less those held are left. -/
theorem sum_left (S : Finset (Fin 13)) : ∑ i, left S i = 79 - S.card := by
  have h : ∑ i, (left S i + if i ∈ S then 1 else 0) = 79 := by
    simp_rw [left_add]; decide
  rw [sum_add_distrib] at h
  simp only [sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_one] at h
  omega

theorem card_le (S : Finset (Fin 13)) : S.card ≤ 13 := by simpa using card_le_univ S

/-- The next card: all cards left are equally likely. -/
noncomputable def nextCard (S : Finset (Fin 13)) : PMF (Fin 13) :=
  PMF.ofFintype (fun i => (left S i : ENNReal) / (79 - S.card : ℕ)) <| by
    have h := card_le S
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul, ← Nat.cast_sum, sum_left, ← div_eq_mul_inv]
    have h' : 79 - S.card ≠ 0 := by omega
    exact ENNReal.div_self (by exact_mod_cast h') (ENNReal.natCast_ne_top _)

/-- The score of a hand. -/
def value (b : ℕ) (S : Finset (Fin 13)) : ℕ := (∑ i ∈ S, (i : ℕ)) + if S.card = 7 then b else 0

/-- Distribution of the score from the hand `S` when the player follows `rule` and at most `k` more
cards can be drawn. -/
noncomputable def play (b : ℕ) (rule : Finset (Fin 13) → Bool) : ℕ → Finset (Fin 13) → PMF ℕ
  | 0, S => PMF.pure (value b S)
  | k + 1, S =>
    if rule S then
      (nextCard S).bind fun i => if i ∈ S then PMF.pure 0 else play b rule k (insert i S)
    else PMF.pure (value b S)

/-- Distribution of the score of one round: seven different numbers end it. -/
noncomputable def round (b : ℕ) (rule : Finset (Fin 13) → Bool) : PMF ℕ := play b rule 7 ∅

/-- Draw while the sum is below `t`. -/
def below (t : ℕ) (S : Finset (Fin 13)) : Bool := decide (∑ i ∈ S, (i : ℕ) < t)

/-! ### The probabilities by recursion -/

theorem pure_toReal (a x : ℕ) : (PMF.pure a x).toReal = if x = a then 1 else 0 := by
  rw [PMF.pure_apply]; split_ifs <;> simp

theorem play_succ (b : ℕ) (rule : Finset (Fin 13) → Bool) (k : ℕ) (S : Finset (Fin 13)) (x : ℕ) :
    (play b rule (k + 1) S x).toReal = if rule S then
      ∑ i, (left S i : ℝ) / (79 - S.card : ℕ) *
        (if i ∈ S then (if x = 0 then 1 else 0) else (play b rule k (insert i S) x).toReal)
      else if x = value b S then 1 else 0 := by
  rw [play]
  by_cases h : rule S = true
  · simp only [h, ite_true]
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun i _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    refine sum_congr rfl fun i _ => ?_
    rw [ENNReal.toReal_mul, nextCard, PMF.ofFintype_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast]
    congr 1
    by_cases hi : i ∈ S
    · simp only [hi, ite_true]; exact pure_toReal 0 x
    · simp only [hi, ite_false]
  · simp only [h, Bool.false_eq_true, ite_false]
    exact pure_toReal _ x

/-! ### The expected score is the value in the sense of `numbersGame` -/

theorem value_le (S : Finset (Fin 13)) : value 0 S ≤ 78 := by
  unfold value
  have : ∑ i ∈ S, (i : ℕ) ≤ ∑ i : Fin 13, (i : ℕ) := sum_le_sum_of_subset (subset_univ S)
  have h2 : ∑ i : Fin 13, (i : ℕ) = 78 := by decide
  split_ifs <;> omega

theorem play_big (rule : Finset (Fin 13) → Bool) (x : ℕ) (hx : 79 ≤ x) : ∀ k S,
    (play 0 rule k S x).toReal = 0
  | 0, S => by
    have := value_le S
    rw [play, pure_toReal, ite_eq_right (by omega)]
  | k + 1, S => by
    have := value_le S
    rw [play_succ]
    by_cases h : rule S = true
    · simp only [h, ite_true]
      refine sum_eq_zero fun i _ => ?_
      rw [play_big rule x hx k, ite_eq_right (by omega : ¬ x = 0)]
      simp
    · simp only [h, Bool.false_eq_true, ite_false]
      exact ite_eq_right (by omega)

theorem mean_play (rule : Finset (Fin 13) → Bool) (k : ℕ) (S : Finset (Fin 13)) :
    mean (play 0 rule k S) = ∑ x ∈ range 79, (play 0 rule k S x).toReal * x := by
  unfold mean
  refine tsum_eq_sum fun x hx => ?_
  rw [play_big rule x (by simpa using hx)]
  simp

theorem mean_single (a : ℕ) (ha : a < 79) :
    ∑ x ∈ range 79, (if x = a then (1 : ℝ) else 0) * x = a := by
  simp [ha]

theorem draw_fullMinus (S : Finset (Fin 13)) (i : Fin 13) (hi : i ∉ S) :
    (fullMinus S).draw i = fullMinus (insert i S) := by
  unfold Hand.draw fullMinus
  congr 1
  · funext j
    by_cases hj : j = i
    · subst hj; simp [hi]
    · simp [hj]
  · simp [hi]

theorem val_bust (π : Policy (Hand (Fin 13))) (h : Hand (Fin 13)) (hb : h.bust = true) : ∀ k,
    (numbersGame face 7).val π k h = 0
  | 0 => by simp [StopProblem.val, numbersGame, Hand.score, hb]
  | k + 1 => by
    have hl : ¬ h.Live 7 := by simp [Hand.Live, hb]
    simp only [StopProblem.val]
    rw [E_of_not_live hl]
    simp [numbersGame, Hand.score, hb]

/-- The expected score of `play` is the value of the same rule in `numbersGame`. -/
theorem mean_play_eq (rule : Finset (Fin 13) → Bool) : ∀ k S, S.card + k ≤ 7 →
    mean (play 0 rule k S) =
      (((numbersGame face 7).val (fun _ h => rule h.held) k (fullMinus S) : ℚ) : ℝ)
  | 0, S, _ => by
    have := value_le S
    rw [mean_play]
    simp only [play, pure_toReal]
    rw [mean_single _ (by omega)]
    simp [StopProblem.val, numbersGame, Hand.score, fullMinus, Hand.sum, value, face]
  | k + 1, S, hk => by
    have hv := value_le S
    have hl : (fullMinus S).Live 7 := ⟨rfl, by change S.card < 7; omega⟩
    have hheld : (fullMinus S).held = S := rfl
    rw [mean_play]
    simp only [play_succ, StopProblem.val, hheld]
    by_cases hr : rule S = true
    · simp only [hr, ite_true]
      simp_rw [sum_mul]
      rw [sum_comm]
      unfold StopProblem.E
      push_cast
      refine sum_congr rfl fun i _ => ?_
      have hp : (numbersGame face 7).p (fullMinus S) i = (left S i : ℚ) / (79 - S.card : ℕ) := by
        simp only [numbersGame, hl, ite_true]
        congr 1
        rw [← sum_left]
        simp only [Hand.total]
        push_cast
        rfl
      rw [hp]
      push_cast
      simp_rw [mul_assoc]
      rw [← mul_sum]
      have h2 : ∑ x ∈ range 79, (if i ∈ S then if x = 0 then 1 else 0 else
          (play 0 rule k (insert i S) x).toReal) * (x : ℝ) =
          (((numbersGame face 7).val (fun _ h => rule h.held) k
            ((numbersGame face 7).next (fullMinus S) i) : ℚ) : ℝ) := by
        by_cases hi : i ∈ S
        · simp only [hi, ite_true]
          rw [val_bust _ _ (by simp [numbersGame, Hand.draw, fullMinus, hi]), mean_single 0 (by norm_num)]
          simp
        · simp only [hi, ite_false]
          have hd : (numbersGame face 7).next (fullMinus S) i = fullMinus (insert i S) :=
            draw_fullMinus S i hi
          rw [hd, ← mean_play_eq rule k (insert i S) (by rw [card_insert_of_notMem hi]; omega),
            mean_play]
      rw [h2]
    · simp only [hr, Bool.false_eq_true, ite_false]
      rw [mean_single _ (by omega)]
      simp only [numbersGame, Hand.score, fullMinus, Hand.sum, value, face]
      have : S.card ≠ 7 := by omega
      simp [this]

/-- The rule of `fullDeck_rule`: draw if and only if `s (s - k + z) < 650 - Σ n²`. -/
def best (S : Finset (Fin 13)) : Bool := Numbers.rule face 7 (fullMinus S)

/-- **No rule has a larger expected score than `best`** (no bonus). -/
theorem best_optimal (rule : Finset (Fin 13) → Bool) :
    mean (round 0 rule) ≤ mean (round 0 best) := by
  unfold round
  rw [mean_play_eq rule 7 ∅ (by simp), mean_play_eq best 7 ∅ (by simp)]
  refine Rat.cast_le.2 ?_
  refine (rule_optimal face_nonneg (fun _ h => rule h.held) 7 (fullMinus ∅)).trans (le_of_eq ?_)
  -- the two ways to write the rule agree on every hand that can occur
  have key : ∀ k S, (numbersGame face 7).val (fun _ h => Numbers.rule face 7 h) k (fullMinus S) =
      (numbersGame face 7).val (fun _ h => best h.held) k (fullMinus S) := by
    intro k
    induction k with
    | zero => intro S; rfl
    | succ k ih =>
      intro S
      simp only [StopProblem.val]
      have : best (fullMinus S).held = Numbers.rule face 7 (fullMinus S) := rfl
      simp only [this]
      split_ifs
      · refine StopProblem.E_congr fun i _ => ?_
        by_cases hi : i ∈ S
        · rw [val_bust _ _ (by simp [numbersGame, Hand.draw, hi, fullMinus]),
            val_bust _ _ (by simp [numbersGame, Hand.draw, hi, fullMinus])]
        · have hd : (numbersGame face 7).next (fullMinus S) i = fullMinus (insert i S) :=
            draw_fullMinus S i hi
          rw [hd, ih]
      · rfl
  exact key 7 ∅

end NumbersRound
