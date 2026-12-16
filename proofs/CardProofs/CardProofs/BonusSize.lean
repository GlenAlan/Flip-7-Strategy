import CardProofs.Numbers

/-!
# How large a bonus look-ahead can stand

`Numbers.bonus_not_monotone` shows that the argument for looking one card ahead breaks with the
bonus of 15. Here the rule itself is shown to fail, for every bonus.

* `bonus_hurts`: standard deck, any bonus `b > 0`. Holding 1, 2, 3, 6, 12 the rule stops, because
  one card gains and loses exactly the same on average, but drawing is strictly better.
* `bonus_hurts_from_start`: the loss is there from the start of the round.
* `bonus_hurts_strictly`: for `b > 48/53` this does not depend on how ties are broken. Holding
  2, 3, 5, 7, 8 one card loses on average, and drawing is still strictly better. (A separate
  exact calculation shows that with ties drawn the rule is optimal for every `b ≤ 48/53`.)
* `small_bonus_monotone`: for any deck, a bonus that satisfies an inequality at the hands with
  `L - 2` kinds leaves the round monotone, so the rule stays optimal.
-/

open Finset

namespace CardProofs

namespace StopProblem

variable {σ ι : Type*} [Fintype ι] {P : StopProblem σ ι}

theorem opt_le_succ (n : ℕ) : ∀ s, P.opt n s ≤ P.opt (n + 1) s := by
  induction n with
  | zero => intro s; exact le_max_left _ _
  | succ n ih => intro s; exact max_le_max le_rfl (E_mono fun i => ih _)

theorem opt_le_of_le {m n : ℕ} (h : m ≤ n) (s : σ) : P.opt m s ≤ P.opt n s := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (opt_le_succ n s)

/-- What two draws are worth at least: one draw and then stopping, plus the gains of a second
draw after the outcomes in `I`. -/
theorem two_draws (s : σ) (I : Finset ι) :
    P.E s P.stop + ∑ i ∈ I, P.p s i * (P.E (P.next s i) P.stop - P.stop (P.next s i)) ≤
      P.opt 2 s := by
  classical
  refine le_trans ?_ (le_max_right _ _)
  have h : ∀ i, P.p s i * P.stop (P.next s i) +
      (if i ∈ I then P.p s i * (P.E (P.next s i) P.stop - P.stop (P.next s i)) else 0) ≤
      P.p s i * P.opt 1 (P.next s i) := by
    intro i
    have h1 : P.stop (P.next s i) ≤ P.opt 1 (P.next s i) := le_max_left _ _
    have h2 : P.E (P.next s i) P.stop ≤ P.opt 1 (P.next s i) := le_max_right _ _
    have hp := P.p_nonneg s i
    split_ifs
    · nlinarith [mul_le_mul_of_nonneg_left h2 hp]
    · simpa using mul_le_mul_of_nonneg_left h1 hp
  calc _ = ∑ i, (P.p s i * P.stop (P.next s i) +
        (if i ∈ I then P.p s i * (P.E (P.next s i) P.stop - P.stop (P.next s i)) else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]; rfl
    _ ≤ _ := Finset.sum_le_sum fun i _ => h i

/-- If the look-ahead rule draws in `s` and loses something later, after an outcome that can happen,
it loses something in `s`. -/
theorem ola_lt_of_draw {s : σ} {i : ι} {n : ℕ} (hd : P.stop s < P.E s P.stop) (hp : 0 < P.p s i)
    (h : P.val P.ola n (P.next s i) < P.opt n (P.next s i)) :
    P.val P.ola (n + 1) s < P.opt (n + 1) s := by
  have h1 : P.val P.ola (n + 1) s = P.E s (P.val P.ola n) := by simp [val, ola, hd]
  rw [h1]
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  exact Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (val_le_opt _ n _) (P.p_nonneg s j))
    ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left h hp⟩

end StopProblem

namespace Numbers

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {v : κ → ℚ} {L : ℕ}

/-- One draw and then stopping, with a bonus `b` for `L` kinds. -/
theorem E_stop_eq {b : ℚ} {h : Hand κ} (hl : h.Live L) (hT : 0 < h.total) :
    (bonusGame v L b).E h (bonusGame v L b).stop = h.sum v +
      (h.gain v + (if h.held.card + 1 = L then b else 0) * h.safe - h.sum v * h.danger) /
        h.total := by
  have key : ∑ i, (h.left i : ℚ) * (h.draw i).scoreB v L b - h.sum v * h.total
      = h.gain v + (if h.held.card + 1 = L then b else 0) * h.safe - h.sum v * h.danger := by
    simp only [Hand.gain, Hand.safe, Hand.danger, Hand.total, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [scoreB_draw hl.1 i]
    split_ifs <;> ring
  have hE : (bonusGame v L b).E h (bonusGame v L b).stop
      = (∑ i, (h.left i : ℚ) * (h.draw i).scoreB v L b) / h.total := by
    simp only [StopProblem.E, bonusGame, numbersGame, hl, ↓reduceIte, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hE, ← key]
  field_simp
  ring

/-! ### The standard deck -/

/-- Sum, sum of squares, safe cards and cards left for the hand `S`, as whole numbers. -/
def facts (S : Finset (Fin 13)) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (∑ i ∈ S, (i : ℕ), ∑ i ∈ S, (i : ℕ) * i, ∑ i, (if i ∈ S then 0 else deckCount i),
    ∑ i, (fullMinus S).left i, S.card)

theorem E_fullMinus (b : ℚ) (S : Finset (Fin 13)) {s q c N k : ℕ}
    (h : facts S = (s, q, c, N, k)) (hk : k < 7) (hN : 0 < N) (z : ℕ)
    (hz : z = if (0 : Fin 13) ∈ S then 1 else 0) :
    (bonusGame face 7 b).E (fullMinus S) (bonusGame face 7 b).stop =
      s + (650 - q + (if k + 1 = 7 then b else 0) * c - s * (s - k + z)) / N ∧
    (bonusGame face 7 b).stop (fullMinus S) = s := by
  simp only [facts, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hl : (fullMinus S).Live 7 := ⟨rfl, by change S.card < 7; omega⟩
  have ht : (fullMinus S).total = N := by rw [← h4]; simp [Hand.total]
  have hcard : (fullMinus S).held.card = k := h5
  constructor
  · rw [E_stop_eq hl (by rw [ht]; exact_mod_cast hN), ht, gain_fullMinus, danger_fullMinus,
      safe_fullMinus, sum_fullMinus, sum_face, sum_face_sq, h1, h2, h3, h5, hcard, hz]
    push_cast
    rfl
  · change (fullMinus S).scoreB face 7 b = s
    have : (fullMinus S).held.card ≠ 7 := by omega
    simp only [Hand.scoreB, this, ite_false, add_zero, sum_fullMinus, sum_face, h1]
    rfl

theorem draw_fullMinus {S : Finset (Fin 13)} {i : Fin 13} (hi : i ∉ S) :
    (fullMinus S).draw i = fullMinus (insert i S) := by
  have hleft : Function.update (fullMinus S).left i ((fullMinus S).left i - 1)
      = (fullMinus (insert i S)).left := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp [fullMinus, hi]
    · simp [fullMinus, hj]
  unfold Hand.draw
  rw [hleft]
  simp [fullMinus, hi]

theorem p_fullMinus (b : ℚ) {S : Finset (Fin 13)} {N : ℕ} (hN : ∑ i, (fullMinus S).left i = N)
    (hk : S.card < 7) (i : Fin 13) :
    (bonusGame face 7 b).p (fullMinus S) i = (fullMinus S).left i / N := by
  have hl : (fullMinus S).Live 7 := ⟨rfl, hk⟩
  have ht : (fullMinus S).total = N := by rw [← hN]; simp [Hand.total]
  simp [bonusGame, numbersGame, hl, ht]

/-- The value of `val` for a rule that stops. -/
theorem ola_val_of_stop {b : ℚ} {h : Hand (Fin 13)}
    (hs : (bonusGame face 7 b).StopSet h) (n : ℕ) :
    (bonusGame face 7 b).val (bonusGame face 7 b).ola n h = (bonusGame face 7 b).stop h := by
  cases n with
  | zero => rfl
  | succ n =>
    have : ¬ (bonusGame face 7 b).stop h < (bonusGame face 7 b).E h (bonusGame face 7 b).stop :=
      not_lt.2 hs
    simp [StopProblem.val, StopProblem.ola, this]

/-- **No bonus is small enough.** With the standard deck and any bonus `b > 0` for seven different
numbers, looking one card ahead is not optimal. Holding 1, 2, 3, 6 and 12 it stops with 24 points,
but drawing is worth more. -/
theorem bonus_hurts {b : ℚ} (hb : 0 < b) {n : ℕ} (hn : 2 ≤ n) :
    (bonusGame face 7 b).val (bonusGame face 7 b).ola n (fullMinus {1, 2, 3, 6, 12}) <
      (bonusGame face 7 b).opt n (fullMinus {1, 2, 3, 6, 12}) := by
  have f1 : facts {1, 2, 3, 6, 12} = (24, 194, 55, 74, 5) := by decide
  have f2 : facts (insert 0 {1, 2, 3, 6, 12}) = (24, 194, 54, 73, 6) := by decide
  obtain ⟨hE, hstop⟩ := E_fullMinus b _ f1 (by norm_num) (by norm_num) 0 (by decide)
  obtain ⟨hE', hstop'⟩ := E_fullMinus b _ f2 (by norm_num) (by norm_num) 1 (by decide)
  norm_num at hE hE' hstop hstop'
  rw [ola_val_of_stop (by unfold StopProblem.StopSet; rw [hE, hstop]), hstop]
  refine lt_of_lt_of_le ?_ (StopProblem.opt_le_of_le hn _)
  refine lt_of_lt_of_le ?_ (StopProblem.two_draws _ {0})
  have hp := p_fullMinus b (S := {1, 2, 3, 6, 12}) (N := 74) (by decide) (by decide) 0
  have hl0 : (fullMinus {1, 2, 3, 6, 12}).left 0 = 1 := by decide
  have hnext : (bonusGame face 7 b).next (fullMinus {1, 2, 3, 6, 12}) 0 =
      fullMinus (insert 0 {1, 2, 3, 6, 12}) := draw_fullMinus (by decide)
  rw [Finset.sum_singleton, hnext, hE, hE', hstop', hp, hl0]
  norm_num
  linarith

/-- **A bonus above 48/53 hurts however ties are broken.** Holding 2, 3, 5, 7 and 8, one draw and
then stopping is worth less than the 25 points in front, but drawing and playing on is worth
more. -/
theorem bonus_hurts_strictly {b : ℚ} (hb : 48 / 53 < b) {n : ℕ} (hn : 2 ≤ n) :
    (bonusGame face 7 b).E (fullMinus {2, 3, 5, 7, 8}) (bonusGame face 7 b).stop <
        (bonusGame face 7 b).stop (fullMinus {2, 3, 5, 7, 8}) ∧
      (bonusGame face 7 b).stop (fullMinus {2, 3, 5, 7, 8}) <
        (bonusGame face 7 b).opt n (fullMinus {2, 3, 5, 7, 8}) := by
  have f1 : facts {2, 3, 5, 7, 8} = (25, 151, 54, 74, 5) := by decide
  have f2 : facts (insert 0 {2, 3, 5, 7, 8}) = (25, 151, 53, 73, 6) := by decide
  have f3 : facts (insert 1 {2, 3, 5, 7, 8}) = (26, 152, 53, 73, 6) := by decide
  obtain ⟨hE, hstop⟩ := E_fullMinus b _ f1 (by norm_num) (by norm_num) 0 (by decide)
  obtain ⟨hE0, hstop0⟩ := E_fullMinus b _ f2 (by norm_num) (by norm_num) 1 (by decide)
  obtain ⟨hE1, hstop1⟩ := E_fullMinus b _ f3 (by norm_num) (by norm_num) 0 (by decide)
  norm_num at hE hE0 hE1 hstop hstop0 hstop1
  rw [hE, hstop]
  refine ⟨by norm_num, ?_⟩
  refine lt_of_lt_of_le ?_ (StopProblem.opt_le_of_le hn _)
  refine lt_of_lt_of_le ?_ (StopProblem.two_draws _ {0, 1})
  have hp := p_fullMinus b (S := {2, 3, 5, 7, 8}) (N := 74) (by decide) (by decide)
  have hl0 : (fullMinus {2, 3, 5, 7, 8}).left 0 = 1 := by decide
  have hl1 : (fullMinus {2, 3, 5, 7, 8}).left 1 = 1 := by decide
  have n0 : (bonusGame face 7 b).next (fullMinus {2, 3, 5, 7, 8}) 0 =
      fullMinus (insert 0 {2, 3, 5, 7, 8}) := draw_fullMinus (by decide)
  have n1 : (bonusGame face 7 b).next (fullMinus {2, 3, 5, 7, 8}) 1 =
      fullMinus (insert 1 {2, 3, 5, 7, 8}) := draw_fullMinus (by decide)
  rw [Finset.sum_pair (by decide), n0, n1, hE, hE0, hE1, hstop0, hstop1, hp, hp, hl0, hl1]
  norm_num
  linarith

/-- One step of `bonus_hurts_from_start`: from the hand `S` the rule draws, and the card `i` leads to
a hand where it loses something. -/
theorem bonus_hurts_step {b : ℚ} {S : Finset (Fin 13)} {i : Fin 13} {n s q c N k z : ℕ}
    (f : facts S = (s, q, c, N, k)) (hk : k < 6) (hN : 0 < N)
    (hz : z = if (0 : Fin 13) ∈ S then 1 else 0) (hi : i ∉ S)
    (hgain : (s : ℚ) * (s - k + z) < 650 - q)
    (h : (bonusGame face 7 b).val (bonusGame face 7 b).ola n (fullMinus (insert i S)) <
      (bonusGame face 7 b).opt n (fullMinus (insert i S))) :
    (bonusGame face 7 b).val (bonusGame face 7 b).ola (n + 1) (fullMinus S) <
      (bonusGame face 7 b).opt (n + 1) (fullMinus S) := by
  obtain ⟨hE, hstop⟩ := E_fullMinus b S f (by omega) hN z hz
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  have hnext : (bonusGame face 7 b).next (fullMinus S) i = fullMinus (insert i S) :=
    draw_fullMinus hi
  refine StopProblem.ola_lt_of_draw (i := i) ?_ ?_ (by rw [hnext]; exact h)
  · rw [hE, hstop, ite_eq_right (by omega : k + 1 ≠ 7), zero_mul, add_zero]
    exact lt_add_of_pos_right _ (div_pos (by linarith) hN')
  · simp only [facts, Prod.mk.injEq] at f
    rw [p_fullMinus b f.2.2.2.1 (by omega)]
    refine div_pos ?_ hN'
    have : 1 ≤ (fullMinus S).left i := by
      simp only [fullMinus, hi, ite_false, deckCount]
      split_ifs with h0
      · exact le_rfl
      · exact Nat.one_le_iff_ne_zero.2 fun h => h0 (Fin.ext h)
    exact_mod_cast this

/-- **With the standard deck and any bonus `b > 0`, looking one card ahead is not optimal for the
round**: from the first card on it scores less than the best policy. -/
theorem bonus_hurts_from_start {b : ℚ} (hb : 0 < b) {n : ℕ} (hn : 7 ≤ n) :
    (bonusGame face 7 b).val (bonusGame face 7 b).ola n (fullMinus ∅) <
      (bonusGame face 7 b).opt n (fullMinus ∅) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 7 + m = m + 2 + 1 + 1 + 1 + 1 + 1 by omega]
  have h5 := bonus_hurts hb (n := m + 2) (by omega)
  have e5 : ({1, 2, 3, 6, 12} : Finset (Fin 13)) = insert 12 {1, 2, 3, 6} := by decide
  have e4 : ({1, 2, 3, 6} : Finset (Fin 13)) = insert 6 {1, 2, 3} := by decide
  have e3 : ({1, 2, 3} : Finset (Fin 13)) = insert 3 {1, 2} := by decide
  have e2 : ({1, 2} : Finset (Fin 13)) = insert 2 {1} := by decide
  have e1 : ({1} : Finset (Fin 13)) = insert 1 ∅ := by decide
  rw [e5] at h5
  have h4 := bonus_hurts_step (S := {1, 2, 3, 6}) (s := 12) (q := 50) (c := 67) (N := 75) (k := 4)
    (z := 0) (by decide) (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num) h5
  rw [e4] at h4
  have h3 := bonus_hurts_step (S := {1, 2, 3}) (s := 6) (q := 14) (c := 73) (N := 76) (k := 3)
    (z := 0) (by decide) (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num) h4
  rw [e3] at h3
  have h2 := bonus_hurts_step (S := {1, 2}) (s := 3) (q := 5) (c := 76) (N := 77) (k := 2)
    (z := 0) (by decide) (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num) h3
  rw [e2] at h2
  have h1 := bonus_hurts_step (S := {1}) (s := 1) (q := 1) (c := 78) (N := 78) (k := 1)
    (z := 0) (by decide) (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num) h2
  rw [e1] at h1
  exact bonus_hurts_step (S := ∅) (s := 0) (q := 0) (c := 79) (N := 79) (k := 0)
    (z := 0) (by decide) (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num) h1

/-! ### Any deck -/

/-- **A bonus that does no harm.** Let `b ≥ 0`. Suppose that for every hand with `L - 2` kinds at
which the rule stops, and every kind `m` that can be drawn, `b` times the number of safe cards left
after `m` is at most `s (c m - 1) + v m (D + 2 c m - 1)`. Then the round with the bonus `b` is
monotone from every such hand: after `m` the rule still stops. -/
theorem small_bonus_monotone {b : ℚ} (hv : ∀ i, 0 ≤ v i) {h : Hand κ} {m : κ}
    (hl : h.Live L) (hk : h.held.card + 2 = L) (hm : m ∉ h.held) (hc : 1 ≤ h.left m)
    (hstop : (bonusGame v L b).StopSet h)
    (hb : b * (h.draw m).safe ≤
      h.sum v * (h.left m - 1) + v m * (h.danger + 2 * h.left m - 1)) :
    (bonusGame v L b).StopSet (h.draw m) := by
  have hcard : (h.draw m).held.card = h.held.card + 1 := Finset.card_insert_of_notMem hm
  have hl' : (h.draw m).Live L := by
    refine ⟨by simp [Hand.draw, hl.1, hm], by omega⟩
  rw [stopSetB_iff hv hl, ite_eq_right (by omega : h.held.card + 1 ≠ L), zero_mul, add_zero] at hstop
  rw [stopSetB_iff hv hl', ite_eq_left (by omega : (h.draw m).held.card + 1 = L)]
  have hS : (h.draw m).sum v = h.sum v + v m := by
    simp [Hand.draw, Hand.sum, Finset.sum_insert hm, add_comm]
  have hG : (h.draw m).gain v = h.gain v - h.left m * v m := by
    have : ∀ i, (if i ∈ (h.draw m).held then 0 else ((h.draw m).left i : ℚ) * v i) =
        (if i ∈ h.held then 0 else (h.left i : ℚ) * v i) -
          (if i = m then (h.left m : ℚ) * v m else 0) := by
      intro i
      by_cases hi : i = m
      · subst hi; simp [Hand.draw, hm]
      · simp [Hand.draw, hi]
    simp only [Hand.gain, this, Finset.sum_sub_distrib, Finset.sum_ite_eq', mem_univ, ite_true]
  have hD : (h.draw m).danger = h.danger + h.left m - 1 := by
    have : ∀ i, (if i ∈ (h.draw m).held then ((h.draw m).left i : ℚ) else 0) =
        (if i ∈ h.held then (h.left i : ℚ) else 0) + (if i = m then (h.left m : ℚ) - 1 else 0) := by
      intro i
      by_cases hi : i = m
      · subst hi; simp [Hand.draw, hm, Nat.cast_sub hc]
      · simp [Hand.draw, hi]
    simp only [Hand.danger, this, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true]
    ring
  rw [hS, hG, hD]
  nlinarith

end Numbers

end CardProofs

