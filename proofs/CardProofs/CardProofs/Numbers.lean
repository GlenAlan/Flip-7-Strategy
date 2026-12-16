import CardProofs.Stopping

/-!
# The numbers-only round

A simplified round: the deck holds only number cards. Card kinds are a finite type
`κ`, kind `i` is worth `v i ≥ 0`, and `left i` cards of kind `i` remain. You hold a set
of distinct kinds. Drawing a kind you already hold busts you (you score 0); drawing a
new kind adds it to your hand. Holding `L` kinds ends the round. If you stop you score
the sum of the values you hold. There is no bonus for the `L`-th card.

Main results, for **every** deck composition and every horizon:

* `monotone`: the problem is monotone, so by `StopProblem.ola_optimal` the one-step
  look-ahead rule is optimal.
* `stopSet_iff`: the look-ahead rule says *stop* exactly when `G ≤ s * D`, where
  `s` is the value held, `D` the number of cards left that would bust you and `G` the
  total value of the cards left that would not. The deck size does not appear.
* `rule_optimal`: hence the rule "draw iff `s * D < G`" is at least as good as any policy.
* `fullDeck_rule`: for the standard numbers deck (one 0, and `n` copies of each `n`
  from 1 to 12) minus your own hand, the rule reads `s * (s - k + z) < 650 - Σ n²`.
-/

open Finset

namespace CardProofs

/-- A hand: the kinds held, how many of each kind are left in the deck, and whether
you have bust. -/
structure Hand (κ : Type*) where
  held : Finset κ
  left : κ → ℕ
  bust : Bool

namespace Hand

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (v : κ → ℚ) (L : ℕ)

/-- You may still draw: not bust and fewer than `L` kinds held. -/
def Live (h : Hand κ) : Prop := h.bust = false ∧ h.held.card < L

instance (h : Hand κ) : Decidable (h.Live L) := by unfold Live; infer_instance

/-- Value held, `s`. -/
def sum (h : Hand κ) : ℚ := ∑ i ∈ h.held, v i

/-- Payoff for stopping. -/
def score (h : Hand κ) : ℚ := if h.bust then 0 else h.sum v

/-- Cards left in the deck. -/
def total (h : Hand κ) : ℚ := ∑ i, (h.left i : ℚ)

/-- Draw a card of kind `i`. -/
def draw (h : Hand κ) (i : κ) : Hand κ where
  held := insert i h.held
  left := Function.update h.left i (h.left i - 1)
  bust := h.bust || decide (i ∈ h.held)

/-- Total value of the safe cards left, `G`. -/
def gain (h : Hand κ) : ℚ := ∑ i, if i ∈ h.held then 0 else (h.left i : ℚ) * v i

/-- Number of cards left that would bust you, `D`. -/
def danger (h : Hand κ) : ℚ := ∑ i, if i ∈ h.held then (h.left i : ℚ) else 0

end Hand

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (v : κ → ℚ) (L : ℕ)

/-- The numbers-only round as a stopping problem. Each card left is equally likely. -/
def numbersGame : StopProblem (Hand κ) κ where
  stop := Hand.score v
  p h i := if h.Live L then (h.left i : ℚ) / h.total else 0
  next := Hand.draw
  p_nonneg h i := by
    split_ifs
    · exact div_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    · exact le_rfl

namespace Numbers

variable {v L}

omit [DecidableEq κ] in
theorem total_nonneg (h : Hand κ) : 0 ≤ h.total :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

omit [Fintype κ] [DecidableEq κ] in
theorem sum_nonneg (hv : ∀ i, 0 ≤ v i) (h : Hand κ) : 0 ≤ h.sum v :=
  Finset.sum_nonneg fun i _ => hv i

omit [Fintype κ] [DecidableEq κ] in
theorem score_nonneg (hv : ∀ i, 0 ≤ v i) (h : Hand κ) : 0 ≤ h.score v := by
  unfold Hand.score
  split_ifs
  · exact le_rfl
  · exact sum_nonneg hv h

theorem danger_nonneg (h : Hand κ) : 0 ≤ h.danger := by
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

theorem E_nonneg (hv : ∀ i, 0 ≤ v i) (h : Hand κ) :
    0 ≤ (numbersGame v L).E h (Hand.score v) :=
  Finset.sum_nonneg fun i _ =>
    mul_nonneg ((numbersGame v L).p_nonneg h i) (score_nonneg hv _)

/-- From a hand where you may not draw, the draw value is 0. -/
theorem E_of_not_live {h : Hand κ} (hl : ¬ h.Live L) (f : Hand κ → ℚ) :
    (numbersGame v L).E h f = 0 := by
  simp [StopProblem.E, numbersGame, hl]

theorem stopSet_of_not_live (hv : ∀ i, 0 ≤ v i) {h : Hand κ} (hl : ¬ h.Live L) :
    (numbersGame v L).StopSet h := by
  unfold StopProblem.StopSet
  rw [E_of_not_live hl]
  exact score_nonneg hv h

omit [Fintype κ] in
/-- Score after drawing kind `i` from a hand that has not bust. -/
theorem score_draw {h : Hand κ} (hb : h.bust = false) (i : κ) :
    (h.draw i).score v = if i ∈ h.held then 0 else h.sum v + v i := by
  by_cases hi : i ∈ h.held
  · simp [Hand.draw, Hand.score, hb, hi]
  · simp [Hand.draw, Hand.score, Hand.sum, hb, hi, Finset.sum_insert, add_comm]

/-- **Closed form of the look-ahead rule.** Where you may draw, the look-ahead rule
says stop exactly when `G ≤ s * D`. -/
theorem stopSet_iff (hv : ∀ i, 0 ≤ v i) {h : Hand κ} (hl : h.Live L) :
    (numbersGame v L).StopSet h ↔ h.gain v ≤ h.sum v * h.danger := by
  have hb : h.bust = false := hl.1
  have hs : h.score v = h.sum v := by simp [Hand.score, hb]
  have key : ∑ i, (h.left i : ℚ) * (h.draw i).score v - h.sum v * h.total
      = h.gain v - h.sum v * h.danger := by
    simp only [Hand.gain, Hand.danger, Hand.total, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [score_draw hb i]
    split_ifs <;> ring
  have hE : (numbersGame v L).E h (numbersGame v L).stop
      = (∑ i, (h.left i : ℚ) * (h.draw i).score v) / h.total := by
    simp only [StopProblem.E, numbersGame, hl, ↓reduceIte, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  unfold StopProblem.StopSet
  have hstop : (numbersGame v L).stop h = h.sum v := hs
  rw [hstop, hE]
  rcases (total_nonneg h).eq_or_lt with h0 | hpos
  · -- No cards left: both sides hold.
    have hz : ∀ i, (h.left i : ℚ) = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.cast_nonneg (h.left j))).mp
        h0.symm i (Finset.mem_univ i)
      exact this
    rw [← h0, div_zero]
    have hg : h.gain v = 0 := by simp [Hand.gain, hz]
    have hd : h.danger = 0 := by simp [Hand.danger, hz]
    rw [hg, hd, mul_zero]
    exact iff_of_true (sum_nonneg hv h) le_rfl
  · rw [div_le_iff₀ hpos]
    constructor <;> intro H <;> linarith [key]

/-- **The numbers-only round is monotone, for every deck.** If the look-ahead rule says
stop, it still says stop after any draw that can happen. -/
theorem monotone (hv : ∀ i, 0 ≤ v i) : (numbersGame v L).Monotone := by
  intro h m hs hp
  have hl : h.Live L := by
    by_contra hn
    simp [numbersGame, hn] at hp
  by_cases hl' : (h.draw m).Live L
  swap
  · exact stopSet_of_not_live hv hl'
  have hm : m ∉ h.held := by
    intro hm
    have := hl'.1
    simp [Hand.draw, hm] at this
  change (numbersGame v L).StopSet (h.draw m)
  rw [stopSet_iff hv hl] at hs
  rw [stopSet_iff hv hl']
  -- Safe value can only fall, danger can only rise, and the value held can only rise.
  have hG : (h.draw m).gain v ≤ h.gain v := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i = m
    · subst hi
      simp only [Hand.draw, Finset.mem_insert_self, ↓reduceIte, hm]
      exact mul_nonneg (Nat.cast_nonneg _) (hv _)
    · simp only [Hand.draw, Finset.mem_insert, hi, false_or, ne_eq, not_false_eq_true,
        Function.update_of_ne]
      exact le_rfl
  have hD : h.danger ≤ (h.draw m).danger := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i = m
    · subst hi
      simp only [Hand.draw, Finset.mem_insert_self, ↓reduceIte, hm]
      exact Nat.cast_nonneg _
    · simp only [Hand.draw, Finset.mem_insert, hi, false_or, ne_eq, not_false_eq_true,
        Function.update_of_ne]
      exact le_rfl
  have hS : h.sum v ≤ (h.draw m).sum v :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert _ _) fun i _ _ => hv i
  calc (h.draw m).gain v ≤ h.gain v := hG
    _ ≤ h.sum v * h.danger := hs
    _ ≤ (h.draw m).sum v * (h.draw m).danger :=
      mul_le_mul hS hD (danger_nonneg h) ((sum_nonneg hv h).trans hS)

variable (v L) in
/-- The rule: draw iff you may and `s * D < G`. -/
def rule (h : Hand κ) : Bool := decide (h.Live L ∧ h.sum v * h.danger < h.gain v)

/-- The look-ahead rule is exactly `rule`. -/
theorem ola_eq_rule (hv : ∀ i, 0 ≤ v i) : (numbersGame v L).ola = fun _ h => rule v L h := by
  funext n h
  simp only [StopProblem.ola, rule]
  refine decide_eq_decide.mpr ?_
  by_cases hl : h.Live L
  · have H := stopSet_iff hv hl
    unfold StopProblem.StopSet at H
    rw [← not_le, H, not_le]
    exact ⟨fun x => ⟨hl, x⟩, fun x => x.2⟩
  · rw [E_of_not_live hl]
    exact iff_of_false (not_lt.mpr (score_nonneg hv h)) fun x => hl x.1

/-- **Optimal play in the numbers-only round.** For every deck, horizon and hand, the
rule "draw iff `s * D < G`" is at least as good as any policy. -/
theorem rule_optimal (hv : ∀ i, 0 ≤ v i) (π : Policy (Hand κ)) (n : ℕ) (h : Hand κ) :
    (numbersGame v L).val π n h ≤ (numbersGame v L).val (fun _ h => rule v L h) n h := by
  rw [← ola_eq_rule hv]
  exact StopProblem.ola_ge (monotone hv) π n h

/-- The rule attains the optimal value. -/
theorem rule_value (hv : ∀ i, 0 ≤ v i) (n : ℕ) (h : Hand κ) :
    (numbersGame v L).val (fun _ h => rule v L h) n h = (numbersGame v L).opt n h := by
  rw [← ola_eq_rule hv]
  exact StopProblem.ola_optimal (monotone hv) n h

/-- With nothing held you cannot bust, so drawing is optimal. -/
theorem draw_optimal_of_empty (hv : ∀ i, 0 ≤ v i) {h : Hand κ} (he : h.held = ∅)
    (n : ℕ) :
    (numbersGame v L).opt (n + 1) h = (numbersGame v L).E h ((numbersGame v L).opt n) := by
  refine StopProblem.opt_draw_of_no_loss ?_ n
  have : (numbersGame v L).stop h = 0 := by
    change h.score v = 0
    simp [Hand.score, Hand.sum, he]
  rw [this]
  exact E_nonneg hv h

/-! ## The standard numbers deck -/

/-- Face value of a number card. -/
def face (i : Fin 13) : ℚ := (i : ℕ)

/-- Copies of each number in a fresh deck: one 0, and `n` copies of `n`. -/
def deckCount (i : Fin 13) : ℕ := if i = 0 then 1 else i

/-- The full numbers deck minus the hand `S`. -/
def fullMinus (S : Finset (Fin 13)) : Hand (Fin 13) where
  held := S
  left := fun i => if i ∈ S then deckCount i - 1 else deckCount i
  bust := false

theorem sum_squares : ∑ i : Fin 13, face i * face i = 650 := by
  simp only [face]
  rw [Fin.sum_univ_eq_sum_range (fun n => (n : ℚ) * n) 13]
  simp [Finset.sum_range_succ]
  norm_num

theorem face_nonneg (i : Fin 13) : 0 ≤ face i := Nat.cast_nonneg _

theorem sum_face (S : Finset (Fin 13)) : ∑ i ∈ S, face i = ((∑ i ∈ S, (i : ℕ) : ℕ) : ℚ) := by
  simp [face]

theorem sum_face_sq (S : Finset (Fin 13)) :
    ∑ i ∈ S, face i * face i = ((∑ i ∈ S, (i : ℕ) * i : ℕ) : ℚ) := by
  simp [face]

theorem danger_fullMinus (S : Finset (Fin 13)) :
    (fullMinus S).danger
      = (∑ i ∈ S, face i) - S.card + (if (0 : Fin 13) ∈ S then 1 else 0) := by
  have pt : ∀ i : Fin 13,
      ((deckCount i - 1 : ℕ) : ℚ) = face i - 1 + (if i = 0 then 1 else 0) := by
    intro i
    by_cases h0 : i = 0
    · subst h0; simp [deckCount, face]
    · have hpos : 1 ≤ (i : ℕ) := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne h0)
      simp [deckCount, face, h0, Nat.cast_sub hpos]
  have step : (fullMinus S).danger
      = ∑ i, if i ∈ S then (face i - 1 + (if i = 0 then (1 : ℚ) else 0)) else 0 := by
    simp only [Hand.danger, fullMinus]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : i ∈ S
    · simp only [h1, ite_true, pt]
    · simp only [h1, ite_false]
  rw [step, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_ite_eq']

theorem gain_fullMinus (S : Finset (Fin 13)) :
    (fullMinus S).gain face = 650 - ∑ i ∈ S, face i * face i := by
  have pt : ∀ i : Fin 13, (deckCount i : ℚ) * face i = face i * face i := by
    intro i
    by_cases h0 : i = 0
    · subst h0; simp [deckCount, face]
    · simp [deckCount, face, h0]
  have step : (fullMinus S).gain face
      = ∑ i, (face i * face i - if i ∈ S then face i * face i else 0) := by
    simp only [Hand.gain, fullMinus]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : i ∈ S
    · simp only [h1, ite_true, sub_self]
    · simp only [h1, ite_false, sub_zero, pt]
  rw [step, Finset.sum_sub_distrib, sum_squares, Finset.sum_ite_mem, Finset.univ_inter]

/-- **The rule for the standard deck.** Holding the set `S` of `k < 7` numbers, with the
rest of the numbers deck still to come, the optimal rule (no bonus) is: draw iff
`s * (s - k + z) < 650 - Σ_{n ∈ S} n²`, where `s` is the sum held and `z = 1` if you
hold the 0. -/
theorem fullDeck_rule (S : Finset (Fin 13)) (hk : S.card < 7) :
    rule face 7 (fullMinus S) =
      decide ((∑ i ∈ S, face i) * ((∑ i ∈ S, face i) - S.card + if (0 : Fin 13) ∈ S then 1 else 0)
        < 650 - ∑ i ∈ S, face i * face i) := by
  have hl : (fullMinus S).Live 7 := ⟨rfl, hk⟩
  simp only [rule, danger_fullMinus, gain_fullMinus, hl, true_and]
  rfl

/-- And it is optimal: no policy does better from such a hand. -/
theorem fullDeck_optimal (S : Finset (Fin 13)) (π : Policy (Hand (Fin 13))) (n : ℕ) :
    (numbersGame face 7).val π n (fullMinus S)
      ≤ (numbersGame face 7).val (fun _ h => rule face 7 h) n (fullMinus S) :=
  rule_optimal face_nonneg π n (fullMinus S)

/-- Example: holding 12 and 11 (sum 23) you should stop, since `23 * 21 = 483` is not
below `650 - 144 - 121 = 385`. -/
example : rule face 7 (fullMinus {12, 11}) = false := by
  rw [fullDeck_rule _ (by decide)]
  simp [face]
  norm_num

/-- Example: holding 2, 4, 6, 8, 10 (sum 30) you should stop: `30 * 25 = 750 ≥ 430`. -/
example : rule face 7 (fullMinus {2, 4, 6, 8, 10}) = false := by
  rw [fullDeck_rule _ (by decide), sum_face, sum_face_sq]
  have e1 : (∑ i ∈ ({2, 4, 6, 8, 10} : Finset (Fin 13)), (i : ℕ)) = 30 := by decide
  have e2 : (∑ i ∈ ({2, 4, 6, 8, 10} : Finset (Fin 13)), (i : ℕ) * i) = 220 := by decide
  have e3 : ({2, 4, 6, 8, 10} : Finset (Fin 13)).card = 5 := by decide
  have e4 : (0 : Fin 13) ∉ ({2, 4, 6, 8, 10} : Finset (Fin 13)) := by decide
  rw [e1, e2, e3]
  simp only [e4, ↓reduceIte]
  norm_num

/-- Example: holding 12 and 3 (sum 15) you should draw: `15 * 13 = 195 < 497`. -/
example : rule face 7 (fullMinus {12, 3}) = true := by
  rw [fullDeck_rule _ (by decide)]
  simp [face]
  norm_num

/-! ## Proven hit and stay thresholds for the standard deck

The exact rule depends on the cards held through `Σ n²`. Two bounds remove that
dependence: `Σ n² ≤ 12 s` (no card exceeds 12) and `s² ≤ k Σ n²` (Cauchy–Schwarz). They
give, for each number of cards `k`, a sum below which drawing is optimal and a sum from
which stopping is optimal, whatever the cards. -/

theorem face_le (i : Fin 13) : face i ≤ 12 := by
  have : (i : ℕ) ≤ 12 := Nat.le_of_lt_succ i.isLt
  simp only [face]
  exact_mod_cast this

/-- Cauchy–Schwarz for the cards held: `s² ≤ k * Σ n²`. -/
theorem sq_sum_le (S : Finset (Fin 13)) :
    (∑ i ∈ S, face i) ^ 2 ≤ S.card * ∑ i ∈ S, face i * face i := by
  have := sq_sum_le_card_mul_sum_sq (s := S) (f := face)
  simpa [sq] using this

theorem sum_sq_le (S : Finset (Fin 13)) :
    ∑ i ∈ S, face i * face i ≤ 12 * ∑ i ∈ S, face i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (face_le i) (face_nonneg i)

/-- **Draw when the sum is small.** If `s (s - k + z) + 12 s < 650`, drawing is optimal. -/
theorem fullDeck_hit (S : Finset (Fin 13)) (hk : S.card < 7)
    (hs : (∑ i ∈ S, face i) * ((∑ i ∈ S, face i) - S.card + if (0 : Fin 13) ∈ S then 1 else 0)
      + 12 * (∑ i ∈ S, face i) < 650) :
    rule face 7 (fullMinus S) = true := by
  rw [fullDeck_rule S hk, decide_eq_true_eq]
  linarith [sum_sq_le S]

/-- **Stop when the sum is large.** Holding `k ≥ 1` numbers, none of them 0, if
`k s (s - k) + s² ≥ 650 k`, stopping is optimal. -/
theorem fullDeck_stay (S : Finset (Fin 13)) (hk : S.card < 7) (hpos : 0 < S.card)
    (h0 : (0 : Fin 13) ∉ S)
    (hs : 650 * (S.card : ℚ) ≤
      S.card * (∑ i ∈ S, face i) * ((∑ i ∈ S, face i) - S.card) + (∑ i ∈ S, face i) ^ 2) :
    rule face 7 (fullMinus S) = false := by
  rw [fullDeck_rule S hk, decide_eq_false_iff_not, not_lt]
  simp only [h0, ↓reduceIte, add_zero]
  have cs := sq_sum_le S
  have hk' : (0 : ℚ) < S.card := by exact_mod_cast hpos
  set s := ∑ i ∈ S, face i
  set Q := ∑ i ∈ S, face i * face i
  set k : ℚ := (S.card : ℚ)
  have : 650 * k ≤ k * (s * (s - k) + Q) := by nlinarith
  have := le_of_mul_le_mul_left (by linarith : k * 650 ≤ k * (s * (s - k) + Q)) hk'
  linarith

/-- Stop thresholds by number of cards (no 0 held): `22, 24, 25, 26, 27` for `k = 2..6`. -/
def stayFrom : ℕ → ℚ
  | 2 => 22 | 3 => 24 | 4 => 25 | 5 => 26 | 6 => 27 | _ => 1000

/-- Draw thresholds by number of cards (no 0 held): `12, 20, 21, 21, 22, 22` for
`k = 1..6` (with one card you always draw). -/
def hitUpTo : ℕ → ℚ
  | 1 => 12 | 2 => 20 | 3 => 21 | 4 => 21 | 5 => 22 | 6 => 22 | _ => -1

/-- **Proven stay thresholds.** Holding `k` numbers (2 to 6, no 0) with sum at least
`stayFrom k`, stopping is optimal (numbers-only round, no bonus). -/
theorem stay_threshold (S : Finset (Fin 13)) (h0 : (0 : Fin 13) ∉ S)
    (hk : 2 ≤ S.card ∧ S.card ≤ 6) (hs : stayFrom S.card ≤ ∑ i ∈ S, face i) :
    rule face 7 (fullMinus S) = false := by
  apply fullDeck_stay S (by omega) (by omega) h0
  obtain ⟨h1, h2⟩ := hk
  set s := ∑ i ∈ S, face i
  interval_cases hc : S.card <;> simp only [stayFrom] at hs <;> push_cast <;>
    nlinarith [mul_nonneg (sub_nonneg.2 hs) (sub_nonneg.2 hs)]

/-- **Proven hit thresholds.** Holding `k` numbers (1 to 6, no 0) with sum at most
`hitUpTo k`, drawing is optimal (numbers-only round, no bonus). -/
theorem hit_threshold (S : Finset (Fin 13)) (h0 : (0 : Fin 13) ∉ S)
    (hk : 1 ≤ S.card ∧ S.card ≤ 6) (hs : ∑ i ∈ S, face i ≤ hitUpTo S.card) :
    rule face 7 (fullMinus S) = true := by
  apply fullDeck_hit S (by omega)
  simp only [h0, ↓reduceIte, add_zero]
  have s0 : 0 ≤ ∑ i ∈ S, face i := Finset.sum_nonneg fun i _ => face_nonneg i
  obtain ⟨h1, h2⟩ := hk
  set s := ∑ i ∈ S, face i
  interval_cases hc : S.card <;> simp only [hitUpTo] at hs <;> push_cast <;>
    nlinarith [mul_nonneg s0 (sub_nonneg.2 hs)]

/-! ## The seven-card bonus breaks monotonicity

With a bonus `b` for completing `L` kinds, the closed form changes only one step before
the bonus: there the look-ahead rule stops iff `G + b * (safe cards) ≤ s * D`. That extra
term can switch the rule from stop to draw after a safe draw, so the bonus game is
**not** monotone and `ola_optimal` does not apply. -/

end Numbers

namespace Hand

/-- Payoff with a bonus `b` for holding `L` kinds. -/
def scoreB (b : ℚ) (h : Hand κ) : ℚ :=
  if h.bust then 0 else h.sum v + if h.held.card = L then b else 0

/-- Number of safe cards left. -/
def safe (h : Hand κ) : ℚ := ∑ i, if i ∈ h.held then 0 else (h.left i : ℚ)

end Hand

/-- The numbers-only round with a bonus `b` for holding `L` kinds. -/
def bonusGame (b : ℚ) : StopProblem (Hand κ) κ :=
  { numbersGame v L with stop := Hand.scoreB v L b }

namespace Numbers

variable {v L}

omit [Fintype κ] in
theorem scoreB_draw {b : ℚ} {h : Hand κ} (hb : h.bust = false) (i : κ) :
    (h.draw i).scoreB v L b =
      if i ∈ h.held then 0 else h.sum v + v i + if h.held.card + 1 = L then b else 0 := by
  by_cases hi : i ∈ h.held
  · simp [Hand.draw, Hand.scoreB, hb, hi]
  · simp [Hand.draw, Hand.scoreB, Hand.sum, hb, hi, Finset.sum_insert,
      Finset.card_insert_of_notMem hi, add_comm]

/-- Closed form of the look-ahead rule with the bonus. -/
theorem stopSetB_iff {b : ℚ} (hv : ∀ i, 0 ≤ v i) {h : Hand κ} (hl : h.Live L) :
    (bonusGame v L b).StopSet h ↔
      h.gain v + (if h.held.card + 1 = L then b else 0) * h.safe ≤ h.sum v * h.danger := by
  have hb : h.bust = false := hl.1
  have hstop : (bonusGame v L b).stop h = h.sum v := by
    change h.scoreB v L b = h.sum v
    simp [Hand.scoreB, hb, hl.2.ne]
  have key : ∑ i, (h.left i : ℚ) * (h.draw i).scoreB v L b - h.sum v * h.total
      = h.gain v + (if h.held.card + 1 = L then b else 0) * h.safe - h.sum v * h.danger := by
    simp only [Hand.gain, Hand.safe, Hand.danger, Hand.total, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [scoreB_draw hb i]
    split_ifs <;> ring
  have hE : (bonusGame v L b).E h (bonusGame v L b).stop
      = (∑ i, (h.left i : ℚ) * (h.draw i).scoreB v L b) / h.total := by
    simp only [StopProblem.E, bonusGame, numbersGame, hl, ↓reduceIte, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  unfold StopProblem.StopSet
  rw [hstop, hE]
  rcases (total_nonneg h).eq_or_lt with h0 | hpos
  · have hz : ∀ i, (h.left i : ℚ) = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.cast_nonneg (h.left j))).mp
        h0.symm i (Finset.mem_univ i)
    rw [← h0, div_zero]
    simp only [Hand.gain, Hand.safe, Hand.danger, hz, zero_mul, ite_self, Finset.sum_const_zero,
      mul_zero, add_zero]
    exact iff_of_true (sum_nonneg hv h) le_rfl
  · rw [div_le_iff₀ hpos]
    constructor <;> intro H <;> linarith [key]

theorem safe_fullMinus (S : Finset (Fin 13)) :
    (fullMinus S).safe = ((∑ i, if i ∈ S then 0 else deckCount i : ℕ) : ℚ) := by
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : i ∈ S <;> simp [fullMinus, h1]

theorem sum_fullMinus (S : Finset (Fin 13)) : (fullMinus S).sum face = ∑ i ∈ S, face i := rfl

/-- **With the 15-point bonus for 7 numbers, the round is not monotone.** Holding
2, 4, 6, 8, 10 (sum 30) the look-ahead rule stops (`430 ≤ 30 * 25`), but after drawing
the 0 it draws (`430 + 15 * 48 > 30 * 25`): one more safe card now earns the bonus. -/
theorem bonus_not_monotone : ¬ (bonusGame face 7 15).Monotone := by
  intro hm
  set S : Finset (Fin 13) := {2, 4, 6, 8, 10} with hS
  set S' : Finset (Fin 13) := {0, 2, 4, 6, 8, 10} with hS'
  have hl : (fullMinus S).Live 7 := ⟨rfl, by decide⟩
  have hl' : (fullMinus S').Live 7 := ⟨rfl, by decide⟩
  have hstop : (bonusGame face 7 15).StopSet (fullMinus S) := by
    rw [stopSetB_iff face_nonneg hl, gain_fullMinus, danger_fullMinus, sum_fullMinus, sum_face,
      sum_face_sq]
    have e1 : (∑ i ∈ S, (i : ℕ)) = 30 := by decide
    have e2 : (∑ i ∈ S, (i : ℕ) * i) = 220 := by decide
    have e3 : (fullMinus S).held.card = 5 := by decide
    have e4 : S.card = 5 := by decide
    have e5 : (0 : Fin 13) ∉ S := by decide
    rw [e1, e2, e3, e4]
    simp only [e5, ↓reduceIte]
    norm_num
  have hp : 0 < (bonusGame face 7 15).p (fullMinus S) 0 := by
    have ht : (fullMinus S).total = ((∑ i, (fullMinus S).left i : ℕ) : ℚ) := by
      simp [Hand.total]
    have e : (∑ i, (fullMinus S).left i) = 74 := by decide
    have e0 : (fullMinus S).left 0 = 1 := by decide
    simp only [bonusGame, numbersGame, hl, ↓reduceIte, ht, e, e0]
    norm_num
  have hnext : (bonusGame face 7 15).next (fullMinus S) 0 = fullMinus S' := by
    change (fullMinus S).draw 0 = fullMinus S'
    have hleft : Function.update (fullMinus S).left 0 ((fullMinus S).left 0 - 1)
        = (fullMinus S').left := by
      funext i
      revert i
      decide
    unfold Hand.draw
    rw [hleft]
    have hb : ((fullMinus S).bust || decide ((0 : Fin 13) ∈ (fullMinus S).held)) = false := by
      decide
    rw [hb]
    rfl
  have h' := hm _ 0 hstop hp
  rw [hnext, stopSetB_iff face_nonneg hl', gain_fullMinus, danger_fullMinus, safe_fullMinus,
    sum_fullMinus, sum_face, sum_face_sq] at h'
  have e1 : (∑ i ∈ S', (i : ℕ)) = 30 := by decide
  have e2 : (∑ i ∈ S', (i : ℕ) * i) = 220 := by decide
  have e3 : (fullMinus S').held.card = 6 := by decide
  have e4 : S'.card = 6 := by decide
  have e5 : (0 : Fin 13) ∈ S' := by decide
  have e6 : (∑ i, if i ∈ S' then 0 else deckCount i) = 48 := by decide
  rw [e1, e2, e3, e4, e6] at h'
  simp only [e5, ↓reduceIte] at h'
  norm_num at h'

end Numbers

end CardProofs
