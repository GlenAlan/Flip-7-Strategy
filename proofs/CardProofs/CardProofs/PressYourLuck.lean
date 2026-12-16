import Mathlib

/-!
# Press-your-luck rounds and log-concave goals

A round in *odds form*. In state `x` you stop and receive `worth x ≥ 0`, or draw. Outcome `i` is
safe, has odds `odds x i` and leads to `next x i`. A bust has odds `risk x` and pays 0, so `worth`
is measured from the value of a bust. Everything is stated over an arbitrary ordered field `R`
(for example `ℝ` or `ℚ`).

* `la_optimal`, `laT_optimal`: if along every safe draw the risk does not fall, the odds of each
  safe outcome do not rise and the relative gains do not rise (`Fading`), looking one draw ahead is
  optimal. The last step is the monotone case of Chow and Robbins (1963).
* `Round`: a finite deck drawn without replacement. `Round.fading`: the fatal cards may only grow,
  and the worth is log-submodular.
* `deck_la_optimal`: number cards, additive modifiers, blanks and cards that end the round, for
  every deck and every log-concave goal.
* `exists_deck_of_not_logConcave`, `la_optimal_iff_logConcave`: for other goals it fails for some
  deck with three kinds of number cards. So log-concavity is exactly the right condition.
* `double_la_optimal`: number cards and any number of `x2` cards.
* `bonus_example`, `double_example`, `secondChance_example`: the smallest decks on which the rule
  fails once the bonus, `x2` together with an additive modifier, or a Second Chance is added.
* `logConcave_of_density`: the chance to beat a total with a log-concave distribution is
  a log-concave goal.
* `pig_la_optimal`, `capped_la_optimal`: a turn of Pig, and drawing up to a limit as in twenty-one.
-/

open Finset

namespace CardProofs

namespace Luck

/-- A round in odds form. -/
structure Game (R σ ι : Type*) [Field R] [LinearOrder R] where
  /-- Value of stopping, measured from the value of a bust. -/
  worth : σ → R
  /-- Odds of the safe outcome `i`. -/
  odds : σ → ι → R
  /-- Odds of a bust. -/
  risk : σ → R
  /-- State after the safe outcome `i`. -/
  next : σ → ι → σ
  worth_nonneg : ∀ x, 0 ≤ worth x
  odds_nonneg : ∀ x i, 0 ≤ odds x i
  risk_nonneg : ∀ x, 0 ≤ risk x

variable {R : Type*} [Field R] [LinearOrder R]

namespace Game

variable {σ ι : Type*} [Fintype ι] (G : Game R σ ι)

/-- Expected value of `f` after one draw. A bust pays 0. If no draw is possible this is 0. -/
def E (f : σ → R) (x : σ) : R :=
  (∑ i, G.odds x i * f (G.next x i)) / (G.risk x + ∑ i, G.odds x i)

/-- Value of the policy `π` with at most `n` more draws. -/
def val (π : ℕ → σ → Bool) : ℕ → σ → R
  | 0, x => G.worth x
  | n + 1, x => if π (n + 1) x then G.E (val π n) x else G.worth x

/-- Optimal value with at most `n` more draws. -/
def opt : ℕ → σ → R
  | 0, x => G.worth x
  | n + 1, x => max (G.worth x) (G.E (opt n) x)

/-- The look-ahead rule: draw iff one draw and then stopping is worth more than stopping. -/
def la : ℕ → σ → Bool := fun _ x => decide (G.worth x < G.E G.worth x)

/-- The look-ahead rule that draws at ties. -/
def laT : ℕ → σ → Bool := fun _ x => decide (G.worth x ≤ G.E G.worth x)

/-- Losing becomes more likely and the relative gains become smaller with every safe draw `m`. -/
structure Fading : Prop where
  worth_le : ∀ x m, 0 < G.odds x m → G.worth x ≤ G.worth (G.next x m)
  odds_le : ∀ x m i, 0 < G.odds x m → G.odds (G.next x m) i ≤ G.odds x i
  risk_le : ∀ x m i, 0 < G.odds x m → 0 < G.odds (G.next x m) i →
    G.risk x ≤ G.risk (G.next x m)
  ratio : ∀ x m i, 0 < G.odds x m → 0 < G.odds (G.next x m) i →
    G.worth x * G.worth (G.next (G.next x m) i) ≤ G.worth (G.next x m) * G.worth (G.next x i)

variable [IsStrictOrderedRing R] {G}

theorem total_nonneg (x : σ) : 0 ≤ G.risk x + ∑ i, G.odds x i :=
  add_nonneg (G.risk_nonneg x) (Finset.sum_nonneg fun i _ => G.odds_nonneg x i)

theorem total_pos {x : σ} {m : ι} (h : 0 < G.odds x m) : 0 < G.risk x + ∑ i, G.odds x i :=
  add_pos_of_nonneg_of_pos (G.risk_nonneg x)
    (h.trans_le (Finset.single_le_sum (fun i _ => G.odds_nonneg x i) (mem_univ m)))

theorem E_mono {f g : σ → R} {x : σ}
    (h : ∀ i, 0 < G.odds x i → f (G.next x i) ≤ g (G.next x i)) : G.E f x ≤ G.E g x := by
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (total_nonneg x)
  rcases (G.odds_nonneg x i).eq_or_lt with h0 | hpos
  · simp [← h0]
  · exact mul_le_mul_of_nonneg_left (h i hpos) hpos.le

theorem E_congr {f g : σ → R} {x : σ}
    (h : ∀ i, 0 < G.odds x i → f (G.next x i) = g (G.next x i)) : G.E f x = G.E g x :=
  le_antisymm (E_mono fun i hi => (h i hi).le) (E_mono fun i hi => (h i hi).ge)

theorem E_worth_nonneg (x : σ) : 0 ≤ G.E G.worth x :=
  div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (G.odds_nonneg x i) (G.worth_nonneg _))
    (total_nonneg x)

omit [IsStrictOrderedRing R] in
theorem worth_le_opt (n : ℕ) (x : σ) : G.worth x ≤ G.opt n x := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

/-- No policy beats backward induction. -/
theorem val_le_opt (π : ℕ → σ → Bool) : ∀ n x, G.val π n x ≤ G.opt n x := by
  intro n
  induction n with
  | zero => intro x; exact le_rfl
  | succ n ih =>
    intro x
    simp only [val, opt]
    split
    · exact (E_mono fun i _ => ih _).trans (le_max_right _ _)
    · exact le_max_left _ _

theorem opt_mono (x : σ) : ∀ n, G.opt n x ≤ G.opt (n + 1) x := by
  intro n
  induction n generalizing x with
  | zero => exact le_max_left _ _
  | succ n ih => exact max_le_max le_rfl (E_mono fun i _ => ih _)

/-- A rule that only draws where one draw loses nothing, and only stops inside a set `B` that no
draw leaves and in which one draw gains nothing, is optimal. -/
theorem rule_optimal_of_closed {B : σ → Prop} (d : σ → Bool)
    (hstop : ∀ x, B x → G.E G.worth x ≤ G.worth x)
    (hclosed : ∀ x m, B x → 0 < G.odds x m → B (G.next x m))
    (hdraw : ∀ x, d x = true → G.worth x ≤ G.E G.worth x) (hB : ∀ x, d x = false → B x) :
    ∀ n x, G.val (fun _ => d) n x = G.opt n x := by
  have key : ∀ n x, B x → G.opt n x = G.worth x := by
    intro n
    induction n with
    | zero => intro x _; rfl
    | succ n ih =>
      intro x hx
      have : G.E (G.opt n) x = G.E G.worth x := E_congr fun i hi => ih _ (hclosed x i hx hi)
      simp only [opt, this]
      exact max_eq_left (hstop x hx)
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    have hfun : G.val (fun _ => d) n = G.opt n := funext ih
    cases hd : d x
    · rw [key (n + 1) x (hB x hd)]
      simp [val, hd]
    · simp only [val, hd, ite_true, hfun, opt]
      exact (max_eq_right ((hdraw x hd).trans (E_mono fun i _ => worth_le_opt n _))).symm

/-- Where a draw is possible, one draw gains nothing iff the gains weighted by their odds are at
most the odds of a bust times the worth. -/
theorem E_le_iff {x : σ} (hT : 0 < G.risk x + ∑ i, G.odds x i) :
    G.E G.worth x ≤ G.worth x ↔
      ∑ i, G.odds x i * (G.worth (G.next x i) - G.worth x) ≤ G.risk x * G.worth x := by
  rw [E, div_le_iff₀ hT]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  constructor <;> intro h <;> linarith

theorem E_lt_iff {x : σ} (hT : 0 < G.risk x + ∑ i, G.odds x i) :
    G.E G.worth x < G.worth x ↔
      ∑ i, G.odds x i * (G.worth (G.next x i) - G.worth x) < G.risk x * G.worth x := by
  rw [E, div_lt_iff₀ hT]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  constructor <;> intro h <;> linarith

omit [IsStrictOrderedRing R] in
/-- With no safe outcome, one draw is worth 0. -/
theorem E_eq_zero {x : σ} (h : ∀ i, ¬ 0 < G.odds x i) (f : σ → R) : G.E f x = 0 := by
  have : ∀ i, G.odds x i = 0 := fun i => le_antisymm (not_lt.1 (h i)) (G.odds_nonneg x i)
  simp [E, this]

/-- The comparison of the gains before and after a safe draw `m`. -/
theorem Fading.gains_le (h : G.Fading) {x : σ} {m : ι} (hm : 0 < G.odds x m) :
    G.worth x * ∑ i, G.odds (G.next x m) i *
        (G.worth (G.next (G.next x m) i) - G.worth (G.next x m)) ≤
      G.worth (G.next x m) * ∑ i, G.odds x i * (G.worth (G.next x i) - G.worth x) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hy := G.worth_nonneg (G.next x m)
  rcases (G.odds_nonneg (G.next x m) i).eq_or_lt with h0 | hi
  · rw [← h0]
    simp only [zero_mul, mul_zero]
    rcases (G.odds_nonneg x i).eq_or_lt with h1 | h1
    · simp [← h1]
    · exact mul_nonneg hy (mul_nonneg h1.le (sub_nonneg.2 (h.worth_le x i h1)))
  · have hle := h.odds_le x m i hm
    have hr := h.ratio x m i hm hi
    have hg : 0 ≤ G.worth (G.next x i) - G.worth x :=
      sub_nonneg.2 (h.worth_le x i (hi.trans_le hle))
    calc G.worth x * (G.odds (G.next x m) i *
            (G.worth (G.next (G.next x m) i) - G.worth (G.next x m)))
        = G.odds (G.next x m) i * (G.worth x * G.worth (G.next (G.next x m) i) -
            G.worth x * G.worth (G.next x m)) := by ring
      _ ≤ G.odds (G.next x m) i * (G.worth (G.next x m) * G.worth (G.next x i) -
            G.worth x * G.worth (G.next x m)) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right hr _) hi.le
      _ = G.odds (G.next x m) i * (G.worth (G.next x m) *
            (G.worth (G.next x i) - G.worth x)) := by ring
      _ ≤ G.odds x i * (G.worth (G.next x m) * (G.worth (G.next x i) - G.worth x)) :=
          mul_le_mul_of_nonneg_right hle (mul_nonneg hy hg)
      _ = _ := by ring

/-- **Look-ahead is optimal when luck fades**, with ties drawn. No further condition is needed. -/
theorem laT_optimal (h : G.Fading) : ∀ n x, G.val G.laT n x = G.opt n x := by
  refine rule_optimal_of_closed (B := fun x => G.E G.worth x < G.worth x)
    (fun x => decide (G.worth x ≤ G.E G.worth x)) (fun x hx => hx.le) ?_
    (fun x hx => of_decide_eq_true hx) (fun x hx => not_le.1 (of_decide_eq_false hx))
  intro x m hx hm
  have hpos : 0 < G.worth x := (E_worth_nonneg x).trans_lt hx
  have hy : 0 < G.worth (G.next x m) := hpos.trans_le (h.worth_le x m hm)
  by_cases hs : ∃ i, 0 < G.odds (G.next x m) i
  · obtain ⟨i, hi⟩ := hs
    rw [E_lt_iff (total_pos hm)] at hx
    rw [E_lt_iff (total_pos hi)]
    have h1 := h.gains_le hm
    have h2 := mul_lt_mul_of_pos_left hx hy
    have h3 := mul_le_mul_of_nonneg_right (h.risk_le x m i hm hi) (mul_pos hpos hy).le
    refine lt_of_mul_lt_mul_left ?_ hpos.le
    linarith
  · rw [E_eq_zero fun i hi => hs ⟨i, hi⟩]
    exact hy

/-- **Look-ahead is optimal when luck fades**, with ties stopped. While the worth is 0, a draw
that cannot gain at once must not open a gain later (`hz`). -/
theorem la_optimal (h : G.Fading)
    (hz : ∀ x m i, G.worth x = 0 → 0 < G.odds x m → G.worth (G.next x m) = 0 →
      0 < G.odds (G.next x m) i → G.worth (G.next x i) = 0 →
      G.worth (G.next (G.next x m) i) = 0) :
    ∀ n x, G.val G.la n x = G.opt n x := by
  refine rule_optimal_of_closed (B := fun x => G.E G.worth x ≤ G.worth x)
    (fun x => decide (G.worth x < G.E G.worth x)) (fun x hx => hx) ?_
    (fun x hx => (of_decide_eq_true hx).le) (fun x hx => not_lt.1 (of_decide_eq_false hx))
  intro x m hx hm
  by_cases hs : ∃ i, 0 < G.odds (G.next x m) i
  swap
  · rw [E_eq_zero fun i hi => hs ⟨i, hi⟩]
    exact G.worth_nonneg _
  obtain ⟨i, hi⟩ := hs
  rw [E_le_iff (total_pos hm)] at hx
  rw [E_le_iff (total_pos hi)]
  rcases (G.worth_nonneg x).eq_or_lt with h0 | hpos
  · -- worth 0: every safe outcome has worth 0, now and after the draw
    rw [← h0, mul_zero] at hx
    simp only [sub_zero] at hx
    have hall : ∀ j, 0 < G.odds x j → G.worth (G.next x j) = 0 := by
      have hsum := le_antisymm hx
        (Finset.sum_nonneg fun j _ => mul_nonneg (G.odds_nonneg x j) (G.worth_nonneg _))
      rw [Finset.sum_eq_zero_iff_of_nonneg
        fun j _ => mul_nonneg (G.odds_nonneg x j) (G.worth_nonneg _)] at hsum
      intro j hj
      exact (mul_eq_zero.1 (hsum j (mem_univ j))).resolve_left hj.ne'
    have hy := hall m hm
    rw [hy, mul_zero]
    refine (Finset.sum_eq_zero fun j _ => ?_).le
    rcases (G.odds_nonneg (G.next x m) j).eq_or_lt with h1 | h1
    · simp [← h1]
    · rw [hz x m j h0.symm hm hy h1 (hall j (h1.trans_le (h.odds_le x m j hm)))]
      simp
  · have hy : 0 < G.worth (G.next x m) := hpos.trans_le (h.worth_le x m hm)
    have h1 := h.gains_le hm
    have h2 := mul_le_mul_of_nonneg_left hx hy.le
    have h3 := mul_le_mul_of_nonneg_right (h.risk_le x m i hm hi) (mul_pos hpos hy).le
    refine le_of_mul_le_mul_left ?_ hpos
    linarith

end Game

/-! ## A finite deck without replacement -/

/-- A round with a finite deck `C`, every card equally likely. The state is the set of cards drawn
so far. -/
structure Round (R C : Type*) [Field R] [LinearOrder R] where
  /-- Value of stopping with these cards, measured from the value of a bust. -/
  worth : Finset C → R
  /-- Drawing `c` after the cards `A` is a bust. -/
  fatal : Finset C → C → Prop
  /-- The round is over. -/
  ended : Finset C → Prop
  worth_nonneg : ∀ A, 0 ≤ worth A

namespace Round

variable {C : Type*} [Fintype C] [DecidableEq C] (r : Round R C)
  [∀ A c, Decidable (r.fatal A c)] [∀ A, Decidable (r.ended A)]

/-- Card `c` can be drawn after `A` and is safe. -/
def Safe (A : Finset C) (c : C) : Prop := ¬ r.ended A ∧ c ∉ A ∧ ¬ r.fatal A c

instance (A : Finset C) (c : C) : Decidable (r.Safe A c) := by unfold Safe; infer_instance

/-- The round in odds form: every card left has odds 1. -/
def game [IsStrictOrderedRing R] : Game R (Finset C) C where
  worth := r.worth
  odds A c := if r.Safe A c then 1 else 0
  risk A := if r.ended A then 0 else ((univ.filter fun c => c ∉ A ∧ r.fatal A c).card : R)
  next A c := insert c A
  worth_nonneg := r.worth_nonneg
  odds_nonneg A c := by split_ifs <;> simp
  risk_nonneg A := by split_ifs <;> simp

variable [IsStrictOrderedRing R] {r}

theorem odds_pos {A : Finset C} {c : C} : 0 < r.game.odds A c ↔ r.Safe A c := by
  simp only [game]
  split_ifs with h <;> simp [h]

/-- **When a round with a deck fades**: more cards are never worth less, fatal cards stay fatal,
and the worth is log-submodular. -/
theorem fading (hmono : ∀ A c, r.worth A ≤ r.worth (insert c A))
    (hfatal : ∀ A c d, r.fatal A c → r.fatal (insert d A) c)
    (hlog : ∀ A c d, c ∉ A → d ∉ A → c ≠ d →
      r.worth A * r.worth (insert d (insert c A)) ≤ r.worth (insert c A) * r.worth (insert d A)) :
    r.game.Fading where
  worth_le A m _ := hmono A m
  odds_le A m i hm := by
    rw [odds_pos] at hm
    simp only [game]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd ⟨hm.1, fun hi => h1.2.1 (mem_insert_of_mem hi), fun hf => h1.2.2 (hfatal _ _ _ hf)⟩ h2
    · exact zero_le_one
    · exact le_rfl
  risk_le A m i hm hi := by
    rw [odds_pos] at hm hi
    simp only [game] at hi ⊢
    rw [ite_eq_right hm.1, ite_eq_right hi.1]
    refine Nat.cast_le.2 (Finset.card_le_card fun c hc => ?_)
    simp only [mem_filter, mem_univ, true_and, mem_insert, not_or] at hc ⊢
    exact ⟨⟨fun h => hm.2.2 (h ▸ hc.2), hc.1⟩, hfatal _ _ _ hc.2⟩
  ratio A m i hm hi := by
    rw [odds_pos] at hm hi
    have hi' := hi.2.1
    simp only [game, mem_insert, not_or] at hi' ⊢
    exact hlog A m i hm.2.1 hi'.2 (Ne.symm hi'.1)

end Round

/-! ## Additive scores and log-concave goals -/

/-- `w` is nondecreasing and log-concave on the scores `M`: the relative gain from `a` more points
does not rise when `t` points have been added. For `w > 0` this says that
`w (s + a) / w s` does not increase with `s`. -/
structure LogConcave {M : Type*} [AddCommMonoid M] (w : M → R) : Prop where
  nonneg : ∀ s, 0 ≤ w s
  mono : ∀ s a, w s ≤ w (s + a)
  log : ∀ s a t, w s * w (s + a + t) ≤ w (s + a) * w (s + t)

section Deck

variable {M : Type*} [AddCommMonoid M] {C κ : Type*} [Fintype C] [DecidableEq C] [DecidableEq κ]

/-- A deck in which card `c` adds `v c` points. A card with a kind is a number card: drawing a
second card of a kind held is a bust. A card without a kind can never bust. `ended` is any condition
that ends the round with the points in front, for example "seven kinds are held" or "a Freeze was
drawn". Stopping with `s` points is worth `w s`. -/
def deck (kind : C → Option κ) (v : C → M) (ended : Finset C → Prop) (w : M → R)
    (hw : ∀ s, 0 ≤ w s) : Round R C where
  worth A := w (∑ c ∈ A, v c)
  fatal A c := kind c ≠ none ∧ ∃ d ∈ A, kind d = kind c
  ended := ended
  worth_nonneg _ := hw _

instance (kind : C → Option κ) (v : C → M) (ended : Finset C → Prop) (w : M → R)
    (hw : ∀ s, 0 ≤ w s) (A : Finset C) (c : C) :
    Decidable ((deck kind v ended w hw).fatal A c) := by
  unfold deck; infer_instance

instance (kind : C → Option κ) (v : C → M) (ended : Finset C → Prop) [DecidablePred ended]
    (w : M → R) (hw : ∀ s, 0 ≤ w s) (A : Finset C) :
    Decidable ((deck kind v ended w hw).ended A) := by
  unfold deck; infer_instance

variable [IsStrictOrderedRing R] (kind : C → Option κ) (v : C → M) (ended : Finset C → Prop)
  [DecidablePred ended] {w : M → R}

theorem deck_fading (hw : LogConcave w) : (deck kind v ended w hw.nonneg).game.Fading := by
  have hins : ∀ (A : Finset C) (c : C), c ∉ A →
      ∑ x ∈ insert c A, v x = ∑ x ∈ A, v x + v c :=
    fun A c hc => by rw [Finset.sum_insert hc, add_comm]
  refine Round.fading ?_ ?_ ?_
  · intro A c
    change w _ ≤ w _
    by_cases hc : c ∈ A
    · rw [insert_eq_of_mem hc]
    · rw [hins A c hc]; exact hw.mono _ _
  · rintro A c d ⟨h1, x, hx, h2⟩
    exact ⟨h1, x, mem_insert_of_mem hx, h2⟩
  · intro A c d hc hd hcd
    change w _ * w _ ≤ w _ * w _
    rw [hins (insert c A) d (by simp [hd, Ne.symm hcd]), hins A c hc, hins A d hd]
    exact hw.log _ _ _

/-- **Look-ahead is optimal for every deck of number cards, additive modifiers, blanks and cards
that end the round, and for every log-concave goal.** `hpos`: every positive score is worth more
than a bust. -/
theorem deck_la_optimal (hw : LogConcave w) (hpos : ∀ s, s ≠ 0 → 0 < w s) (n : ℕ)
    (A : Finset C) :
    (deck kind v ended w hw.nonneg).game.val (deck kind v ended w hw.nonneg).game.la n A =
      (deck kind v ended w hw.nonneg).game.opt n A := by
  refine Game.la_optimal (deck_fading kind v ended hw) ?_ n A
  have h0 : ∀ s, w s = 0 → s = 0 := fun s hs => by
    by_contra hne
    exact (hpos s hne).ne' hs
  intro A m i hA hm hAm hi hAi
  rw [Round.odds_pos] at hm hi
  have hm' := hm.2.1
  have hi' : i ∉ insert m A := hi.2.1
  change w (∑ c ∈ insert i (insert m A), v c) = 0
  change w (∑ c ∈ insert m A, v c) = 0 at hAm
  change w (∑ c ∈ insert i A, v c) = 0 at hAi
  change w (∑ c ∈ A, v c) = 0 at hA
  have e1 := h0 _ hA
  have e2 := h0 _ hAm
  have e3 := h0 _ hAi
  rw [Finset.sum_insert hi', e2]
  rw [Finset.sum_insert (fun h => hi' (mem_insert_of_mem h)), e1] at e3
  rw [add_zero] at e3 ⊢
  rw [e3, ← e1]
  exact hA

/-- The same with ties drawn, where `hpos` is not needed. This covers goals such as reaching a
given total, where small scores are worth no more than a bust. -/
theorem deck_laT_optimal (hw : LogConcave w) (n : ℕ) (A : Finset C) :
    (deck kind v ended w hw.nonneg).game.val (deck kind v ended w hw.nonneg).game.laT n A =
      (deck kind v ended w hw.nonneg).game.opt n A :=
  Game.laT_optimal (deck_fading kind v ended hw) n A

end Deck

/-! ## The converse: log-concavity is needed -/

/-- The numbers of cards for the converse. `p ≤ α, τ` are the worths of `s`, `s + a`, `s + t` and
`ω` that of `s + a + t`. With `N = D + A + T` cards left, one draw loses on average (first
inequality), but drawing again after the card `a` more than makes up for it (second). -/
theorem exists_counts [IsStrictOrderedRing R] [FloorSemiring R] {p α τ ω : R} (hp : 0 < p)
    (hα : p ≤ α) (hτ : p ≤ τ) (h : α * τ < p * ω) :
    ∃ D A T : ℕ, 0 < A ∧ 0 < T ∧ A * α + T * τ < (D + A + T : ℕ) * p ∧
      (D + A + T : ℕ) * p < A * (T * ω / ((D + A + T : ℕ) - 1)) + T * τ := by
  have hτ0 : 0 < τ := hp.trans_le hτ
  have hα0 : 0 < α := hp.trans_le hα
  -- `e` is what a second draw gains after `a`, for large `T`
  obtain ⟨e, he, hgap⟩ : ∃ e, 0 < e ∧ τ * (α + e) < p * ω := by
    refine ⟨(p * ω - α * τ) / (2 * τ), div_pos (sub_pos.2 h) (by positivity), ?_⟩
    have : τ * (α + (p * ω - α * τ) / (2 * τ)) = (α * τ + p * ω) / 2 := by
      field_simp
      ring
    rw [this]
    linarith
  obtain ⟨A, hA⟩ : ∃ A : ℕ, p < A * e := by
    refine ⟨⌊p / e⌋₊ + 1, ?_⟩
    have := Nat.lt_floor_add_one (p / e)
    rw [div_lt_iff₀ he] at this
    exact_mod_cast this
  have hA0 : 0 < A := by
    rcases Nat.eq_zero_or_pos A with h0 | h0
    · simp [h0] at hA
      exact absurd hA hp.not_gt
    · exact h0
  obtain ⟨T, hT⟩ : ∃ T : ℕ, A * α * (α + e) < T * (p * ω - τ * (α + e)) := by
    refine ⟨⌊A * α * (α + e) / (p * ω - τ * (α + e))⌋₊ + 1, ?_⟩
    have := Nat.lt_floor_add_one (A * α * (α + e) / (p * ω - τ * (α + e)))
    rw [div_lt_iff₀ (sub_pos.2 hgap)] at this
    exact_mod_cast this
  have hAR : (0 : R) < A := by exact_mod_cast hA0
  have hT0 : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h0 | h0
    · simp [h0] at hT
      have : 0 < A * α * (α + e) := by positivity
      exact absurd hT this.not_gt
    · exact h0
  have hTR : (0 : R) < T := by exact_mod_cast hT0
  set x : R := (A * α + T * τ) / p with hx
  have hx0 : 0 ≤ x := by positivity
  have hxp : x * p = A * α + T * τ := by rw [hx]; field_simp
  have hAT : A + T ≤ ⌊x⌋₊ := by
    rw [Nat.le_floor_iff hx0, hx, le_div_iff₀ hp]
    push_cast
    nlinarith
  refine ⟨⌊x⌋₊ + 1 - (A + T), A, T, hA0, hT0, ?_, ?_⟩
  all_goals rw [show ⌊x⌋₊ + 1 - (A + T) + A + T = ⌊x⌋₊ + 1 by omega]
  · have := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one x) hp
    rw [hxp] at this
    exact_mod_cast this
  · have hfl : (⌊x⌋₊ : R) * p ≤ A * α + T * τ := by
      rw [← hxp]; exact mul_le_mul_of_nonneg_right (Nat.floor_le hx0) hp.le
    have hfl0 : (0 : R) < ⌊x⌋₊ := by exact_mod_cast (by omega : 0 < ⌊x⌋₊)
    have hq : α + e ≤ T * ω / ⌊x⌋₊ := by
      rw [le_div_iff₀ hfl0]
      refine le_of_mul_le_mul_right ?_ hp
      nlinarith
    have hA' : A * (α + e) ≤ A * (T * ω / ⌊x⌋₊) := mul_le_mul_of_nonneg_left hq hAR.le
    push_cast
    rw [add_sub_cancel_right]
    nlinarith

namespace Round

variable {C : Type*} [Fintype C] [DecidableEq C] {r : Round R C}
  [∀ A c, Decidable (r.fatal A c)] [∀ A, Decidable (r.ended A)] [IsStrictOrderedRing R]

/-- While the round is not over, the odds add up to the number of cards left. -/
theorem total_eq {A : Finset C} (h : ¬ r.ended A) :
    r.game.risk A + ∑ c, r.game.odds A c = ((Fintype.card C - A.card : ℕ) : R) := by
  have h1 : ∀ c, r.game.odds A c = if c ∉ A ∧ ¬ r.fatal A c then (1 : R) else 0 := by
    intro c
    simp [game, Safe, h]
  have h2 : r.game.risk A = ((univ.filter fun c => c ∉ A ∧ r.fatal A c).card : R) := by
    simp [game, h]
  rw [h2, Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_boole, ← Nat.cast_add,
    ← Finset.card_compl]
  congr 1
  rw [← Finset.card_filter_add_card_filter_not (s := Aᶜ) (fun c => r.fatal A c)]
  congr 2 <;> ext c <;> simp

/-- One draw, as an average over the cards left. -/
theorem E_eq {A : Finset C} (h : ¬ r.ended A) (f : Finset C → R) :
    r.game.E f A = (∑ c, if r.Safe A c then f (insert c A) else 0) /
      ((Fintype.card C - A.card : ℕ) : R) := by
  rw [Game.E, total_eq h]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [game]

/-- **The look-ahead test.** While cards are left, the rule stops iff the gains of the safe cards
add up to at most (number of fatal cards) * (worth). -/
theorem stops_iff {A : Finset C} (h : ¬ r.ended A) (hA : A.card < Fintype.card C) :
    r.game.E r.worth A ≤ r.worth A ↔
      (∑ c, if r.Safe A c then r.worth (insert c A) - r.worth A else 0) ≤
        (univ.filter fun c => c ∉ A ∧ r.fatal A c).card * r.worth A := by
  have hT : 0 < r.game.risk A + ∑ c, r.game.odds A c := by
    rw [total_eq h]
    exact_mod_cast Nat.sub_pos_of_lt hA
  have := Game.E_le_iff (G := r.game) hT
  simp only [game, h, ite_false, ite_mul, one_mul, zero_mul] at this ⊢
  exact this

end Round

section Converse

variable {M : Type*} [AddCommMonoid M]

/-- Kinds and values of the deck of the converse: `D + 1`, `A` and `T` cards of three kinds. -/
def kind3 {D A T : ℕ} : Fin (D + 1) ⊕ Fin A ⊕ Fin T → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

/-- See `kind3`. -/
def val3 {D A T : ℕ} (s a t : M) : Fin (D + 1) ⊕ Fin A ⊕ Fin T → M
  | .inl _ => s
  | .inr (.inl _) => a
  | .inr (.inr _) => t

variable [IsStrictOrderedRing R] [FloorSemiring R]

/-- **Log-concavity is needed.** If it fails at `s`, `a`, `t`, there is a deck with three kinds of
number cards, worth `s`, `a` and `t`, on which the look-ahead rule is worse than optimal when one
card of the first kind is held. This holds whether the rule draws or stops at ties. -/
theorem exists_deck_of_not_logConcave {w : M → R} (hw : ∀ s, 0 ≤ w s)
    (hmono : ∀ s a, w s ≤ w (s + a)) {s a t : M}
    (h : w (s + a) * w (s + t) < w s * w (s + a + t)) :
    ∃ D A T : ℕ, ∀ n, 2 ≤ n →
      let G := (deck (C := Fin (D + 1) ⊕ Fin A ⊕ Fin T) (fun c => some (kind3 c)) (val3 s a t)
        (fun _ => False) w hw).game
      G.val G.la n {.inl 0} < G.opt n {.inl 0} ∧ G.val G.laT n {.inl 0} < G.opt n {.inl 0} := by
  have hp : 0 < w s := by
    rcases (hw s).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul] at h
      exact absurd h (mul_nonneg (hw _) (hw _)).not_gt
    · exact h0
  obtain ⟨D, A, T, hA, hT, h1, h2⟩ := exists_counts hp (hmono s a) (hmono s t) h
  refine ⟨D, A, T, fun n hn => ?_⟩
  intro G
  set r := deck (C := Fin (D + 1) ⊕ Fin A ⊕ Fin T) (fun c => some (kind3 c)) (val3 s a t)
    (fun _ => False) w hw with hr
  set H : Finset (Fin (D + 1) ⊕ Fin A ⊕ Fin T) := {.inl 0} with hH
  have hno : ∀ X, ¬ r.ended X := fun X hX => hX
  have hcard : Fintype.card (Fin (D + 1) ⊕ Fin A ⊕ Fin T) = D + 1 + (A + T) := by simp
  have hwH : G.worth H = w s := by
    change w (∑ c ∈ H, val3 s a t c) = w s
    simp [hH, val3]
  -- the safe cards after the first card, and their worth
  have safeH : ∀ c, r.Safe H c ↔ kind3 c ≠ 0 := by
    intro c
    rcases c with c | c | c <;>
      simp [Round.Safe, hr, deck, hH, kind3]
  have wH1 : ∀ i : Fin A, r.worth (insert (.inr (.inl i)) H) = w (s + a) := by
    intro i
    change w (∑ c ∈ insert (.inr (.inl i)) H, val3 s a t c) = _
    rw [Finset.sum_insert (by simp [hH])]
    simp [hH, val3, add_comm]
  have wH2 : ∀ i : Fin T, r.worth (insert (.inr (.inr i)) H) = w (s + t) := by
    intro i
    change w (∑ c ∈ insert (.inr (.inr i)) H, val3 s a t c) = _
    rw [Finset.sum_insert (by simp [hH])]
    simp [hH, val3, add_comm]
  have hN : ((Fintype.card (Fin (D + 1) ⊕ Fin A ⊕ Fin T) - H.card : ℕ) : R) =
      ((D + A + T : ℕ) : R) := by
    rw [hcard]
    congr 1
    simp [hH]
    omega
  have hN0 : (0 : R) < ((D + A + T : ℕ) : R) := by exact_mod_cast (by omega : 0 < D + A + T)
  -- one draw and then stopping loses
  have hE1 : G.E G.worth H < w s := by
    change r.game.E r.worth H < w s
    rw [Round.E_eq (hno H), hN, div_lt_iff₀ hN0]
    simp only [safeH, Fintype.sum_sum_type, kind3, ne_eq, not_true_eq_false, ite_false, wH1, wH2,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, ite_true, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_zero, zero_add]
    rw [mul_comm (w s)]
    exact h1
  -- after the card `a`, one more draw is worth this much
  have hE2 : ∀ i : Fin A, T * w (s + a + t) / ((D + A + T : ℕ) - 1) ≤
      G.opt 1 (insert (.inr (.inl i)) H) := by
    intro i
    refine le_trans ?_ (le_max_right _ _)
    change _ ≤ r.game.E r.worth _
    have hc2 : (insert (.inr (.inl i)) H : Finset (Fin (D + 1) ⊕ Fin A ⊕ Fin T)).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hH])]
      simp [hH]
    rw [Round.E_eq (hno _), hcard, hc2]
    have hcast : ((D + 1 + (A + T) - 2 : ℕ) : R) = ((D + A + T : ℕ) : R) - 1 := by
      rw [show D + 1 + (A + T) - 2 = D + A + T - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]
    refine div_le_div_of_nonneg_right ?_ ?_
    · have hterm : ∀ j : Fin T, (if r.Safe (insert (.inr (.inl i)) H) (.inr (.inr j)) then
          r.worth (insert (.inr (.inr j)) (insert (.inr (.inl i)) H)) else 0) = w (s + a + t) := by
        intro j
        have hsafe : r.Safe (insert (.inr (.inl i)) H) (.inr (.inr j)) := by
          simp [Round.Safe, hr, deck, hH, kind3]
        rw [ite_eq_left hsafe]
        change w (∑ c ∈ insert (.inr (.inr j)) (insert (.inr (.inl i)) H), val3 s a t c) = _
        rw [Finset.sum_insert (by simp [hH]), Finset.sum_insert (by simp [hH])]
        congr 1
        simp only [hH, val3, sum_singleton]
        abel
      have hnn : ∀ c, 0 ≤ (if r.Safe (insert (.inr (.inl i)) H) c then
          r.worth (insert c (insert (.inr (.inl i)) H)) else 0) := fun c => by
        split_ifs
        · exact r.worth_nonneg _
        · exact le_rfl
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.sum_congr rfl fun j _ => hterm j]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have e1 := Finset.sum_nonneg fun j (_ : j ∈ (univ : Finset (Fin (D + 1)))) => hnn (.inl j)
      have e2 := Finset.sum_nonneg fun j (_ : j ∈ (univ : Finset (Fin A))) => hnn (.inr (.inl j))
      linarith
    · have : (1 : R) ≤ ((D + A + T : ℕ) : R) := by exact_mod_cast (by omega : 1 ≤ D + A + T)
      linarith
  -- so drawing is worth more than stopping
  have hopt : w s < G.opt 2 H := by
    refine lt_of_lt_of_le ?_ (le_max_right _ _)
    change w s < r.game.E (r.game.opt 1) H
    rw [Round.E_eq (hno H), hN, lt_div_iff₀ hN0]
    simp only [safeH, Fintype.sum_sum_type, kind3, ne_eq, not_true_eq_false, ite_false,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, ite_true, sum_const_zero, zero_add]
    have e1 : (A : R) * (T * w (s + a + t) / ((D + A + T : ℕ) - 1)) ≤
        ∑ i : Fin A, r.game.opt 1 (insert (.inr (.inl i)) H) := by
      have := Finset.card_nsmul_le_sum (univ : Finset (Fin A))
        (fun i => r.game.opt 1 (insert (.inr (.inl i)) H)) _ fun i _ => hE2 i
      simpa [nsmul_eq_mul] using this
    have e2 : (T : R) * w (s + t) ≤ ∑ i : Fin T, r.game.opt 1 (insert (.inr (.inr i)) H) := by
      have := Finset.card_nsmul_le_sum (univ : Finset (Fin T))
        (fun i => r.game.opt 1 (insert (.inr (.inr i)) H)) (w (s + t))
        fun i _ => (wH2 i).symm.le.trans (Game.worth_le_opt (G := r.game) 1 _)
      simpa [nsmul_eq_mul] using this
    rw [mul_comm (w s)]
    linarith
  have hoptn : w s < G.opt n H := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have : ∀ k, G.opt 2 H ≤ G.opt (2 + k) H := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact ih.trans (Game.opt_mono H (2 + k))
    exact hopt.trans_le (this k)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  constructor
  · have : G.la (k + 1) H = false := by
      simp only [Game.la, decide_eq_false_iff_not, not_lt, hwH]
      exact hE1.le
    simpa [Game.val, this, hwH] using hoptn
  · have : G.laT (k + 1) H = false := by
      simp only [Game.laT, decide_eq_false_iff_not, not_le, hwH]
      exact hE1
    simpa [Game.val, this, hwH] using hoptn

/-- **Which goals the look-ahead rule serves.** Let `w` be nondecreasing, with every positive score
worth more than a bust. The look-ahead rule is optimal for every deck of number cards if and only if
`w` is log-concave. -/
theorem la_optimal_iff_logConcave {w : M → R} (hw : ∀ s, 0 ≤ w s)
    (hmono : ∀ s a, w s ≤ w (s + a)) (hpos : ∀ s, s ≠ 0 → 0 < w s) :
    (∀ (C : Type) [Fintype C] [DecidableEq C] (kind : C → ℕ) (v : C → M) (n : ℕ) (A : Finset C),
      let G := (deck (fun c => some (kind c)) v (fun _ => False) w hw).game
      G.val G.la n A = G.opt n A) ↔
    ∀ s a t, w s * w (s + a + t) ≤ w (s + a) * w (s + t) := by
  constructor
  · intro H s a t
    by_contra hcon
    obtain ⟨D, A, T, hbad⟩ := exists_deck_of_not_logConcave hw hmono (not_le.1 hcon)
    exact (hbad 2 le_rfl).1.ne (H _ kind3 (val3 s a t) 2 _)
  · intro hlog C _ _ kind v n A
    exact deck_la_optimal _ v (fun _ => False) ⟨hw, hmono, hlog⟩ hpos n A

end Converse

/-! ## Goals that are log-concave -/

/-- The chance to beat a total. If `f j` is the chance that the total to beat is `j` above the
banked score, stopping with `s` points beats it with chance `∑ j < s, f j` more than a bust does. If
`f` is log-concave, so is this goal. -/
theorem logConcave_of_density [IsStrictOrderedRing R] {f : ℕ → R} (hf : ∀ j, 0 ≤ f j)
    (hlog : ∀ j k a, j ≤ k → f j * f (k + a) ≤ f (j + a) * f k) :
    LogConcave fun s : ℕ => ∑ j ∈ range s, f j := by
  have hmono : ∀ s a : ℕ, ∑ j ∈ range s, f j ≤ ∑ j ∈ range (s + a), f j := fun s a =>
    Finset.sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_right s a)) fun j _ _ => hf j
  refine ⟨fun s => Finset.sum_nonneg fun j _ => hf j, hmono, fun s a t => ?_⟩
  have key : ∀ i, (∑ j ∈ range s, f j) * f (s + a + i) ≤ (∑ j ∈ range (s + a), f j) * f (s + i) := by
    intro i
    calc (∑ j ∈ range s, f j) * f (s + a + i)
        = ∑ j ∈ range s, f j * f (s + i + a) := by
          rw [Finset.sum_mul, show s + a + i = s + i + a by omega]
      _ ≤ ∑ j ∈ range s, f (j + a) * f (s + i) :=
          Finset.sum_le_sum fun j hj => hlog j (s + i) a (by have := mem_range.1 hj; omega)
      _ = (∑ j ∈ range s, f (a + j)) * f (s + i) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by rw [add_comm j a]
      _ ≤ (∑ j ∈ range (s + a), f j) * f (s + i) := by
          refine mul_le_mul_of_nonneg_right ?_ (hf _)
          rw [add_comm s a, Finset.sum_range_add]
          exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => hf j)
  change (∑ j ∈ range s, f j) * (∑ j ∈ range (s + a + t), f j) ≤ _ * _
  rw [Finset.sum_range_add _ (s + a) t, Finset.sum_range_add _ s t, mul_add, mul_add,
    mul_comm (∑ j ∈ range (s + a), f j) (∑ j ∈ range s, f j)]
  refine add_le_add le_rfl ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => key i

/-- A nonnegative nondecreasing concave goal is log-concave. Concavity here means that `t` more
points add no more at a higher score. -/
theorem logConcave_of_concave [IsStrictOrderedRing R] {M : Type*} [AddCommMonoid M] {w : M → R}
    (hw : ∀ s, 0 ≤ w s) (hmono : ∀ s a, w s ≤ w (s + a))
    (hc : ∀ s a t, w (s + a + t) - w (s + a) ≤ w (s + t) - w s) : LogConcave w := by
  refine ⟨hw, hmono, fun s a t => ?_⟩
  have h1 := hc s a t
  have h2 := sub_nonneg.2 (hmono s t)
  have h3 := sub_nonneg.2 (hmono s a)
  nlinarith [hw s, mul_le_mul_of_nonneg_left h1 (hw s), mul_nonneg h3 h2]

/-- Powers of a log-concave goal are log-concave: the square of the score, for example. -/
theorem LogConcave.pow [IsStrictOrderedRing R] {M : Type*} [AddCommMonoid M] {w : M → R}
    (h : LogConcave w) (k : ℕ) : LogConcave fun s => w s ^ k :=
  ⟨fun s => pow_nonneg (h.nonneg s) k, fun s a => pow_le_pow_left₀ (h.nonneg s) (h.mono s a) k,
    fun s a t => by
      rw [← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (h.nonneg _) (h.nonneg _)) (h.log s a t) k⟩

/-- Exponential goals `c ^ s - 1` with `c ≥ 1` are log-concave, although they are convex: they
describe a player who seeks risk. -/
theorem logConcave_exp [IsStrictOrderedRing R] {c : R} (hc : 1 ≤ c) :
    LogConcave fun s : ℕ => c ^ s - 1 := by
  have h1 : ∀ k : ℕ, 1 ≤ c ^ k := fun k => one_le_pow₀ hc
  have h0 : 0 ≤ c := zero_le_one.trans hc
  refine ⟨fun s => sub_nonneg.2 (h1 s), fun s a => ?_, fun s a t => ?_⟩
  · exact sub_le_sub_right (pow_le_pow_right₀ hc (Nat.le_add_right s a)) 1
  · have h2 : 0 ≤ c ^ s * ((c ^ a - 1) * (c ^ t - 1)) :=
      mul_nonneg (pow_nonneg h0 s) (mul_nonneg (sub_nonneg.2 (h1 a)) (sub_nonneg.2 (h1 t)))
    simp only [pow_add]
    nlinarith

/-! ## Multipliers -/

section Multipliers

variable [IsStrictOrderedRing R] {C κ : Type*} [Fintype C] [DecidableEq C] [DecidableEq κ]

/-- A deck in which card `c` adds `v c` and multiplies the whole score by `m c`. A `x2` card has
`v c = 0` and `m c = 2`; a number card has `m c = 1`. -/
def multDeck (kind : C → Option κ) (v m : C → R) (hv : ∀ c, 0 ≤ v c) (hm : ∀ c, 1 ≤ m c) :
    Round R C where
  worth A := (∑ c ∈ A, v c) * ∏ c ∈ A, m c
  fatal A c := kind c ≠ none ∧ ∃ d ∈ A, kind d = kind c
  ended _ := False
  worth_nonneg _ := mul_nonneg (Finset.sum_nonneg fun c _ => hv c)
    (Finset.prod_nonneg fun c _ => zero_le_one.trans (hm c))

instance (kind : C → Option κ) (v m : C → R) (hv : ∀ c, 0 ≤ v c) (hm : ∀ c, 1 ≤ m c)
    (A : Finset C) (c : C) : Decidable ((multDeck kind v m hv hm).fatal A c) := by
  unfold multDeck; infer_instance

instance (kind : C → Option κ) (v m : C → R) (hv : ∀ c, 0 ≤ v c) (hm : ∀ c, 1 ≤ m c)
    (A : Finset C) : Decidable ((multDeck kind v m hv hm).ended A) := by
  unfold multDeck; infer_instance

/-- **Cards that multiply the whole score do no harm.** In particular look-ahead is optimal with
number cards and any number of `x2` cards, as long as there is no additive modifier that escapes
the doubling. -/
theorem double_la_optimal (kind : C → Option κ) (v m : C → R) (hv : ∀ c, 0 ≤ v c)
    (hm : ∀ c, 1 ≤ m c) (n : ℕ) (A : Finset C) :
    (multDeck kind v m hv hm).game.val (multDeck kind v m hv hm).game.la n A =
      (multDeck kind v m hv hm).game.opt n A := by
  set r := multDeck kind v m hv hm with hr
  have hS : ∀ A : Finset C, 0 ≤ ∑ c ∈ A, v c := fun A => Finset.sum_nonneg fun c _ => hv c
  have hP : ∀ A : Finset C, 0 < ∏ c ∈ A, m c :=
    fun A => Finset.prod_pos fun c _ => zero_lt_one.trans_le (hm c)
  have hwo : ∀ A, r.worth A = (∑ c ∈ A, v c) * ∏ c ∈ A, m c := fun _ => rfl
  have hins : ∀ (A : Finset C) (c : C), c ∉ A → r.worth (insert c A) =
      (∑ x ∈ A, v x + v c) * (m c * ∏ x ∈ A, m x) := fun A c hc => by
    rw [hwo, Finset.sum_insert hc, Finset.prod_insert hc, add_comm (v c)]
  have hzero : ∀ A : Finset C, r.worth A = 0 → ∀ c ∈ A, v c = 0 := fun A h c hc => by
    rw [hwo] at h
    have := (mul_eq_zero.1 h).resolve_right (hP A).ne'
    exact (Finset.sum_eq_zero_iff_of_nonneg fun c _ => hv c).1 this c hc
  refine Game.la_optimal (Round.fading ?_ ?_ ?_) ?_ n A
  · intro A c
    by_cases hc : c ∈ A
    · rw [insert_eq_of_mem hc]
    · rw [hins A c hc, hwo]
      refine mul_le_mul (le_add_of_nonneg_right (hv c)) ?_ (hP A).le (add_nonneg (hS A) (hv c))
      exact le_mul_of_one_le_left (hP A).le (hm c)
  · rintro A c d ⟨h1, x, hx, h2⟩
    exact ⟨h1, x, mem_insert_of_mem hx, h2⟩
  · intro A c d hc hd hcd
    have hd' : d ∉ insert c A := by simp [hd, Ne.symm hcd]
    rw [hins A c hc, hins A d hd, hwo, hwo, Finset.sum_insert hd', Finset.sum_insert hc,
      Finset.prod_insert hd', Finset.prod_insert hc]
    set S := ∑ x ∈ A, v x
    set Q := ∏ x ∈ A, m x
    have hf : 0 ≤ m c * m d * (Q * Q) := by
      have := zero_le_one.trans (hm c)
      have := zero_le_one.trans (hm d)
      have := (hP A).le
      positivity
    have hcore : S * (v d + (v c + S)) ≤ (S + v c) * (S + v d) := by
      nlinarith [mul_nonneg (hv c) (hv d)]
    calc S * Q * ((v d + (v c + S)) * (m d * (m c * Q)))
        = S * (v d + (v c + S)) * (m c * m d * (Q * Q)) := by ring
      _ ≤ (S + v c) * (S + v d) * (m c * m d * (Q * Q)) := mul_le_mul_of_nonneg_right hcore hf
      _ = _ := by ring
  · intro A x i _ _ hAx _ hAi
    change r.worth (insert i (insert x A)) = 0
    rw [hwo, Finset.sum_eq_zero, zero_mul]
    intro c hc
    rcases mem_insert.1 hc with rfl | hc
    · exact hzero _ hAi c (mem_insert_self _ _)
    · exact hzero _ hAx c hc

end Multipliers

/-! ## Other one-player rounds -/

/-- A turn of Pig: a roll of 2 to 6 is added to the turn total and a 1 ends the turn with
nothing. -/
def pig [IsStrictOrderedRing R] (w : ℕ → R) (hw : ∀ s, 0 ≤ w s) : Game R ℕ (Fin 5) where
  worth := w
  odds _ _ := 1
  risk _ := 1
  next s i := s + (i + 2)
  worth_nonneg := hw
  odds_nonneg _ _ := zero_le_one
  risk_nonneg _ := zero_le_one

/-- Looking one roll ahead is optimal in a turn of Pig for every log-concave goal. -/
theorem pig_laT_optimal [IsStrictOrderedRing R] {w : ℕ → R} (hw : LogConcave w) (n s : ℕ) :
    (pig w hw.nonneg).val (pig w hw.nonneg).laT n s = (pig w hw.nonneg).opt n s :=
  Game.laT_optimal
    { worth_le := fun s _ _ => hw.mono s _
      odds_le := fun _ _ _ _ => le_rfl
      risk_le := fun _ _ _ _ _ => le_rfl
      ratio := fun s _ _ _ _ => hw.log s _ _ } n s

/-- For points this is the known rule: stop at 20. -/
theorem pig_hold_at_twenty (s : ℕ) :
    (pig (fun s : ℕ => (s : ℚ)) fun s => Nat.cast_nonneg s).E (fun s => (s : ℚ)) s ≤ s ↔
      20 ≤ s := by
  have : (pig (fun s : ℕ => (s : ℚ)) fun s => Nat.cast_nonneg s).E (fun s => (s : ℚ)) s =
      (5 * s + 20) / 6 := by
    simp [Game.E, pig, Fin.sum_univ_succ]
    ring
  rw [this, div_le_iff₀ (by norm_num)]
  constructor
  · intro h
    have : (20 : ℚ) ≤ s := by linarith
    exact_mod_cast this
  · intro h
    have : (20 : ℚ) ≤ s := by exact_mod_cast h
    linarith

section Capped

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- Drawing up to a limit, as in twenty-one with the ace counted as 1: a card that takes the sum
above `cap` is a bust. -/
def capped (v : C → ℕ) (cap : ℕ) (w : ℕ → R) (hw : ∀ s, 0 ≤ w s) : Round R C where
  worth A := w (∑ c ∈ A, v c)
  fatal A c := cap < ∑ d ∈ A, v d + v c
  ended _ := False
  worth_nonneg _ := hw _

instance (v : C → ℕ) (cap : ℕ) (w : ℕ → R) (hw : ∀ s, 0 ≤ w s) (A : Finset C) (c : C) :
    Decidable ((capped v cap w hw).fatal A c) := by unfold capped; infer_instance

instance (v : C → ℕ) (cap : ℕ) (w : ℕ → R) (hw : ∀ s, 0 ≤ w s) (A : Finset C) :
    Decidable ((capped v cap w hw).ended A) := by unfold capped; infer_instance

/-- Looking one card ahead is optimal for every deck, limit and log-concave goal. -/
theorem capped_laT_optimal [IsStrictOrderedRing R] (v : C → ℕ) (cap : ℕ) {w : ℕ → R}
    (hw : LogConcave w) (n : ℕ) (A : Finset C) :
    (capped v cap w hw.nonneg).game.val (capped v cap w hw.nonneg).game.laT n A =
      (capped v cap w hw.nonneg).game.opt n A := by
  have hins : ∀ (A : Finset C) (c : C), c ∉ A → ∑ x ∈ insert c A, v x = ∑ x ∈ A, v x + v c :=
    fun A c hc => by rw [Finset.sum_insert hc, add_comm]
  refine Game.laT_optimal (Round.fading ?_ ?_ ?_) n A
  · intro A c
    change w _ ≤ w _
    by_cases hc : c ∈ A
    · rw [insert_eq_of_mem hc]
    · rw [hins A c hc]; exact hw.mono _ _
  · intro A c d hf
    change cap < _ at hf
    change cap < _
    have : ∑ x ∈ A, v x ≤ ∑ x ∈ insert d A, v x := Finset.sum_le_sum_of_subset (subset_insert _ _)
    omega
  · intro A c d hc hd hcd
    change w _ * w _ ≤ w _ * w _
    rw [hins (insert c A) d (by simp [hd, Ne.symm hcd]), hins A c hc, hins A d hd]
    exact hw.log _ _ _

end Capped

/-! ## The smallest decks on which the rule fails

In each example the rule stops although drawing and then playing on is worth more. The cards are
numbered from 0, and the state is the set of cards drawn. -/

/-- Four number cards 4, 4, 1, 2 (cards 0 and 1 are the two 4s), and 6 extra points for three
different numbers. -/
def bonusRound : Round ℚ (Fin 4) where
  worth A := (if 0 ∈ A ∨ 1 ∈ A then 4 else 0) + (if 2 ∈ A then 1 else 0) + (if 3 ∈ A then 2 else 0)
    + (if (0 ∈ A ∨ 1 ∈ A) ∧ 2 ∈ A ∧ 3 ∈ A then 6 else 0)
  fatal A c := (c = 0 ∧ 1 ∈ A) ∨ (c = 1 ∧ 0 ∈ A)
  ended _ := False
  worth_nonneg A := by positivity

/-- Cards 0, 0, 8 and the modifiers +10 (card 3) and x2 (card 4), which doubles only the 8. -/
def doubleRound : Round ℚ (Fin 5) where
  worth A := (if 2 ∈ A then 8 else 0) * (if 4 ∈ A then 2 else 1) + (if 3 ∈ A then 10 else 0)
  fatal A c := (c = 0 ∧ 1 ∈ A) ∨ (c = 1 ∧ 0 ∈ A)
  ended _ := False
  worth_nonneg A := by positivity

/-- Cards 3, 3, 2 and a Second Chance (card 3), which cancels the second 3. -/
def secondChanceRound : Round ℚ (Fin 4) where
  worth A := (if 0 ∈ A ∨ 1 ∈ A then 3 else 0) + (if 2 ∈ A then 2 else 0)
  fatal A c := 3 ∉ A ∧ ((c = 0 ∧ 1 ∈ A) ∨ (c = 1 ∧ 0 ∈ A))
  ended _ := False
  worth_nonneg A := by positivity

instance (A : Finset (Fin 4)) (c : Fin 4) : Decidable (bonusRound.fatal A c) := by
  unfold bonusRound; infer_instance
instance (A : Finset (Fin 4)) : Decidable (bonusRound.ended A) := by
  unfold bonusRound; infer_instance
instance (A : Finset (Fin 5)) (c : Fin 5) : Decidable (doubleRound.fatal A c) := by
  unfold doubleRound; infer_instance
instance (A : Finset (Fin 5)) : Decidable (doubleRound.ended A) := by
  unfold doubleRound; infer_instance
instance (A : Finset (Fin 4)) (c : Fin 4) : Decidable (secondChanceRound.fatal A c) := by
  unfold secondChanceRound; infer_instance
instance (A : Finset (Fin 4)) : Decidable (secondChanceRound.ended A) := by
  unfold secondChanceRound; infer_instance

/-- **The bonus.** With a 4 in front the rule stops at 4, since one more card is worth 11/3 on
average. Drawing until the bonus is worth 13/3. -/
theorem bonus_example :
    bonusRound.game.E bonusRound.worth {0} = 11 / 3 ∧
      bonusRound.game.val bonusRound.game.la 3 {0} = 4 ∧ bonusRound.game.opt 3 {0} = 13 / 3 := by
  decide +kernel

/-- **`x2` together with an additive modifier.** With 0 and +10 in front the rule stops at 10, since
one more card is worth 28/3 on average. Playing on is worth 31/3. -/
theorem double_example :
    doubleRound.game.E doubleRound.worth {0, 3} = 28 / 3 ∧
      doubleRound.game.val doubleRound.game.la 3 {0, 3} = 10 ∧
      doubleRound.game.opt 3 {0, 3} = 31 / 3 := by
  decide +kernel

/-- **A Second Chance.** With a 3 in front the rule stops at 3, since one more card is worth 8/3 on
average. Playing on is worth 10/3. -/
theorem secondChance_example :
    secondChanceRound.game.E secondChanceRound.worth {0} = 8 / 3 ∧
      secondChanceRound.game.val secondChanceRound.game.la 3 {0} = 3 ∧
      secondChanceRound.game.opt 3 {0} = 10 / 3 := by
  decide +kernel

end Luck

end CardProofs

