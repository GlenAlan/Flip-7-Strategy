import CardProofs.Race.NumbersDist

/-!
# More points, fewer wins: the numbers-only round

`more_points_fewer_wins`: the rule with the largest expected score (`best`) loses, in a race to 200
with any number `n ≥ 3` of players, to the rule "draw while the sum is below 26": one player with
that rule among `n - 1` players with `best` wins more than `1 / n`, although its expected score is
smaller.

`head_to_head`: for "below 21" and "below 26" the same holds with any number `n ≥ 2` of players.

All computations are done by Lean's kernel. No compiled code is trusted.
-/

open Finset

namespace NumbersRound

open CardProofs.Numbers Race

/-! ### Rules on codes of hands -/

/-- Number of cards below `n` in a hand. -/
def cntBits (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if m.testBit n then cntBits m n + 1 else cntBits m n

/-- Sum of squares of the numbers below `n` in a hand. -/
def sqBits (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if m.testBit n then sqBits m n + n * n else sqBits m n

/-- `best` on codes: `s (s - k + z) < 650 - Σ n²`. -/
def bestN (m : ℕ) : Bool :=
  force (sumBits m 13) fun s =>
    Nat.blt (s * (s + if m.testBit 0 then 1 else 0) + sqBits m 13) (650 + s * cntBits m 13)

/-- `below t` on codes. -/
def belowN (t m : ℕ) : Bool := Nat.blt (sumBits m 13) t

theorem cntBits_eq (m : ℕ) : ∀ n, cntBits m n = ∑ i ∈ range n, if m.testBit i then 1 else 0
  | 0 => rfl
  | n + 1 => by rw [cntBits, sum_range_succ, cntBits_eq m n]; split_ifs <;> simp

theorem sqBits_eq (m : ℕ) : ∀ n, sqBits m n = ∑ i ∈ range n, if m.testBit i then i * i else 0
  | 0 => rfl
  | n + 1 => by rw [sqBits, sum_range_succ, sqBits_eq m n]; split_ifs <;> simp

theorem cntBits_hand (m : ℕ) : cntBits m 13 = (hand m).card := by
  rw [cntBits_eq, ← Fin.sum_univ_eq_sum_range (fun i => if m.testBit i then 1 else 0), hand,
    card_filter]

theorem sqBits_hand (m : ℕ) : sqBits m 13 = ∑ i ∈ hand m, (i : ℕ) * i := by
  rw [sqBits_eq, ← Fin.sum_univ_eq_sum_range (fun i => if m.testBit i then i * i else 0), hand,
    sum_filter]

theorem bestN_eq (m : ℕ) (h : (hand m).card < 7) : bestN m = best (hand m) := by
  unfold best bestN
  rw [fullDeck_rule _ h, force_eq, sumBits_hand, cntBits_hand, sqBits_hand, sum_face, sum_face_sq]
  rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_eq]
  have h0 : m.testBit 0 = true ↔ (0 : Fin 13) ∈ hand m := by rw [mem_hand]; rfl
  simp only [h0]
  generalize ∑ i ∈ hand m, (i : ℕ) = s
  generalize ∑ i ∈ hand m, (i : ℕ) * i = q
  generalize (hand m).card = k
  have e : (s : ℚ) * (s - k + if (0 : Fin 13) ∈ hand m then 1 else 0) < 650 - q ↔
      (s : ℚ) * (s + if (0 : Fin 13) ∈ hand m then 1 else 0) + q < 650 + s * k := by
    constructor <;> intro h <;> linarith
  rw [e]
  split_ifs <;> norm_cast

theorem belowN_eq (t m : ℕ) : belowN t m = below t (hand m) := by
  unfold belowN below
  rw [sumBits_hand, Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_eq]

/-! ### The three distributions

The probability of the score `x` is entry `x` divided by `79 * 78 * 77 * 76 * 75 * 74 * 73`. -/

def distBest : List ℕ :=
  [4538722444920, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3628800,
  583809177600, 1199928801384, 993102473712, 1064175920676, 1057149204816, 1083517753716,
  935219392236, 852019039176, 762456006576, 565748482728, 434601885396, 295338220080,
  165996023568, 68074536408, 9290503008, 565228800]

def dist26 : List ℕ :=
  [5634734170296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3628800, 4233600,
  9918720, 17599680, 35078400, 1169985168360, 1235080152420, 1133542912884, 1090325555712,
  1042601980764, 874597618872, 703086404460, 680392869000, 397429306896, 304905253944,
  230954507928, 112012362864]

def dist21 : List ℕ :=
  [3771029908200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1797692569692,
  1392678689904, 1532336030664, 959479347168, 950987613468, 905424038304, 903844390644,
  729986255808, 623105150472, 546258606732, 338844974784, 158051147760]

theorem mult_seven : mult 7 = 79 * 78 * 77 * 76 * 75 * 74 * 73 := by decide

theorem distBest_eq (x : ℕ) : (round 0 best x).toReal * (mult 7 : ℕ) = distBest.getD x 0 :=
  round_eq 0 best bestN distBest bestN_eq (by decide +kernel) x

theorem dist26_eq (x : ℕ) : (round 0 (below 26) x).toReal * (mult 7 : ℕ) = dist26.getD x 0 :=
  round_eq 0 (below 26) (belowN 26) dist26 (fun m _ => belowN_eq 26 m) (by decide +kernel) x

theorem dist21_eq (x : ℕ) : (round 0 (below 21) x).toReal * (mult 7 : ℕ) = dist21.getD x 0 :=
  round_eq 0 (below 21) (belowN 21) dist21 (fun m _ => belowN_eq 21 m) (by decide +kernel) x

/-! ### The race to 200 -/

theorem cert_best_26 : cert distBest dist26 (mult 7) 200 13 38 (2 ^ 600) 3 8 357 116 100 = true := by
  decide +kernel

theorem cert_21_26 : cert dist21 dist26 (mult 7) 200 14 38 (2 ^ 640) 2 5 378 116 100 = true := by
  decide +kernel

theorem mult_pos : 0 < mult 7 := by decide

theorem not_zero {p : PMF ℕ} {P : List ℕ} {D : ℕ} (hP : ∀ i, (p i).toReal * D = P.getD i 0)
    (h : P.getD 0 0 ≠ D) : p 0 ≠ 1 := by
  intro h0
  have := hP 0
  rw [h0, ENNReal.toReal_one, one_mul] at this
  exact h (by exact_mod_cast this.symm)

/-- **More points, fewer wins.** In the numbers-only round `best` has the largest expected score of
all rules, and a larger one than `below 26`. But in a race to 200 among any number `n ≥ 3` of
players, a player who draws below 26 against `n - 1` players with `best` wins more than `1 / n`, the
share of a player with `best` in their place. -/
theorem more_points_fewer_wins :
    (∀ rule : Finset (Fin 13) → Bool, mean (round 0 rule) ≤ mean (round 0 best)) ∧
    mean (round 0 (below 26)) < mean (round 0 best) ∧
    ∀ n, 3 ≤ n → ∀ i : Fin n,
      winShare 200 (fun _ => round 0 best) i = 1 / n ∧
      1 / n < winShare 200 (Function.update (fun _ => round 0 best) i (round 0 (below 26))) i := by
  refine ⟨best_optimal, ?_, fun n hn i => ⟨?_, ?_⟩⟩
  · rw [mean_eq mult_pos dist26_eq, mean_eq mult_pos distBest_eq]
    refine div_lt_div_of_pos_right ?_ (by exact_mod_cast mult_pos)
    exact_mod_cast (by decide +kernel :
      ∑ x ∈ range dist26.length, dist26.getD x 0 * x < ∑ x ∈ range distBest.length, distBest.getD x 0 * x)
  · have : NeZero n := ⟨by omega⟩
    exact winShare_equal 200 _ (not_zero distBest_eq (by decide +kernel)) i
  · exact cert_win (by norm_num) distBest_eq dist26_eq mult_pos (by decide +kernel)
      (by decide +kernel) (by norm_num) cert_best_26 hn i

/-- **The same for two fixed thresholds, with two or more players.** "Below 21" scores more than
"below 26", but a player who draws below 26 against any number of players who draw below 21 wins
more than an equal share. -/
theorem head_to_head :
    mean (round 0 (below 26)) < mean (round 0 (below 21)) ∧
    ∀ n, 2 ≤ n → ∀ i : Fin n,
      winShare 200 (fun _ => round 0 (below 21)) i = 1 / n ∧
      1 / n < winShare 200 (Function.update (fun _ => round 0 (below 21)) i (round 0 (below 26))) i := by
  refine ⟨?_, fun n hn i => ⟨?_, ?_⟩⟩
  · rw [mean_eq mult_pos dist26_eq, mean_eq mult_pos dist21_eq]
    refine div_lt_div_of_pos_right ?_ (by exact_mod_cast mult_pos)
    exact_mod_cast (by decide +kernel :
      ∑ x ∈ range dist26.length, dist26.getD x 0 * x < ∑ x ∈ range dist21.length, dist21.getD x 0 * x)
  · have : NeZero n := ⟨by omega⟩
    exact winShare_equal 200 _ (not_zero dist21_eq (by decide +kernel)) i
  · exact cert_win (by norm_num) dist21_eq dist26_eq mult_pos (by decide +kernel)
      (by decide +kernel) (by norm_num) cert_21_26 hn i

end NumbersRound
