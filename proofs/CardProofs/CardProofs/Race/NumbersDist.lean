import CardProofs.Race.NumbersRound

/-!
# The exact distribution of the score of a rule

A hand is a number below `2 ^ 13`, one bit for each number held. The hands with `k` cards and their
weights are kept in a list. One step replaces every hand on which the rule draws by its successors
and adds the weights of equal hands. `run_eq` says that the result is the distribution `round` times
`79 * 78 * 77 * 76 * 75 * 74 * 73`.
-/

open Finset

namespace NumbersRound

open CardProofs.Numbers Race

/-- The hand with code `m`. -/
def hand (m : ℕ) : Finset (Fin 13) := univ.filter fun i => m.testBit i

/-- The sum of `w * f m` over a list of pairs `(m, w)`. -/
noncomputable def pair (f : ℕ → ℝ) (L : List (ℕ × ℕ)) : ℝ := (L.map fun e => (e.2 : ℝ) * f e.1).sum

@[simp] theorem pair_nil (f : ℕ → ℝ) : pair f [] = 0 := rfl

@[simp] theorem pair_cons (f : ℕ → ℝ) (e : ℕ × ℕ) (L : List (ℕ × ℕ)) :
    pair f (e :: L) = e.2 * f e.1 + pair f L := by simp [pair]

@[simp] theorem pair_append (f : ℕ → ℝ) (L L' : List (ℕ × ℕ)) :
    pair f (L ++ L') = pair f L + pair f L' := by simp [pair]

/-- Merge the entry `e`, followed by what `rec` does with the rest. -/
def mergeStep (e : ℕ × ℕ) (xs : List (ℕ × ℕ)) (rec : List (ℕ × ℕ) → List (ℕ × ℕ)) :
    List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => e :: xs
  | y :: ys =>
    if Nat.blt e.1 y.1 then e :: rec (y :: ys)
    else if Nat.beq e.1 y.1 then force (e.2 + y.2) fun w => (e.1, w) :: rec ys
    else y :: mergeStep e xs rec ys

/-- Merge two lists, adding the weights of equal hands. -/
def merge : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => fun ys => ys
  | e :: xs => mergeStep e xs (merge xs)

theorem pair_mergeStep (f : ℕ → ℝ) (e : ℕ × ℕ) (xs : List (ℕ × ℕ))
    (rec : List (ℕ × ℕ) → List (ℕ × ℕ)) (h : ∀ ys, pair f (rec ys) = pair f xs + pair f ys) :
    ∀ ys, pair f (mergeStep e xs rec ys) = pair f (e :: xs) + pair f ys
  | [] => by simp [mergeStep]
  | y :: ys => by
    rw [mergeStep]
    split_ifs with h1 h2
    · rw [pair_cons, h, pair_cons, pair_cons, add_assoc]
    · rw [force_eq, pair_cons, h, pair_cons, pair_cons, Nat.eq_of_beq_eq_true h2]
      push_cast; ring
    · rw [pair_cons, pair_mergeStep f e xs rec h ys, pair_cons f y]; ring

theorem pair_merge (f : ℕ → ℝ) : ∀ xs ys, pair f (merge xs ys) = pair f xs + pair f ys
  | [], ys => by simp [merge]
  | e :: xs, ys => by rw [merge, pair_mergeStep f e xs _ (pair_merge f xs)]

/-- Draw the number `i` from every hand without it. -/
def push (i c : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (m, w) :: L =>
    if m.testBit i then push i c L
    else force (m ||| 2 ^ i) fun m' => force (w * c) fun w' => (m', w') :: push i c L

/-- `n` copies of `n`, and one 0. -/
def copies (i : ℕ) : ℕ := if Nat.beq i 0 then 1 else i

/-- Draw each of the numbers below `n`. -/
def pushAll (L : List (ℕ × ℕ)) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n + 1 => merge (push n (copies n) L) (pushAll L n)

/-- Sum of the numbers below `n` in a hand. -/
def sumBits (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if m.testBit n then sumBits m n + n else sumBits m n

/-- Number of cards left that a hand already has. -/
def dupBits (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if m.testBit n then dupBits m n + (copies n - 1) else dupBits m n

/-- The hands on which the rule draws. -/
def going (r : ℕ → Bool) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (m, w) :: L => if r m then (m, w) :: going r L else going r L

/-- The scores of the other hands, with weights times `d`. -/
def stopped (r : ℕ → Bool) (d : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (m, w) :: L => if r m then stopped r d L
    else force (sumBits m 13) fun s => force (w * d) fun w' => (s, w') :: stopped r d L

/-- The weight of the hands that draw a number that they have. -/
def lost : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | (m, w) :: L, s => force (s + w * dupBits m 13) fun s' => lost L s'

/-- `(79 - 6) * (79 - 5) * ...`, `k` factors. -/
def mult : ℕ → ℕ
  | 0 => 1
  | k + 1 => (72 + (k + 1)) * mult k

/-- The scores and their weights, with at most `k` more cards to draw. -/
def run (b : ℕ) (r : ℕ → Bool) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, L => L.map fun e => (sumBits e.1 13 + b, e.2)
  | k + 1, L =>
    force (mult k) fun d =>
      (fun G => (0, lost G 0 * d) :: stopped r ((72 + (k + 1)) * d) L ++ run b r k (pushAll G 13))
        (going r L)

/-! ### Codes of hands -/

theorem mem_hand (m : ℕ) (i : Fin 13) : i ∈ hand m ↔ m.testBit i = true := by simp [hand]

theorem hand_or (m : ℕ) (i : Fin 13) :
    hand (m ||| 2 ^ (i : ℕ)) = insert i (hand m) := by
  ext j
  rw [mem_insert, mem_hand, mem_hand, Nat.testBit_or, Nat.testBit_two_pow]
  simp only [Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl h.symm
  · rintro (h | h)
    · exact Or.inr h.symm
    · exact Or.inl h

theorem copies_eq (i : Fin 13) : copies i = deckCount i := by revert i; decide

theorem sum_fin (f : ℕ → ℝ) (n : ℕ) : ∑ i : Fin n, f i = ∑ i ∈ range n, f i :=
  Fin.sum_univ_eq_sum_range f n

theorem sumBits_eq (m : ℕ) : ∀ n, sumBits m n = ∑ i ∈ range n, if m.testBit i then i else 0
  | 0 => rfl
  | n + 1 => by rw [sumBits, sum_range_succ, sumBits_eq m n]; split_ifs <;> simp

theorem dupBits_eq (m : ℕ) : ∀ n, dupBits m n = ∑ i ∈ range n, if m.testBit i then copies i - 1 else 0
  | 0 => rfl
  | n + 1 => by rw [dupBits, sum_range_succ, dupBits_eq m n]; split_ifs <;> simp

theorem sumBits_hand (m : ℕ) : sumBits m 13 = ∑ i ∈ hand m, (i : ℕ) := by
  rw [sumBits_eq, ← Fin.sum_univ_eq_sum_range (fun i => if m.testBit i then i else 0), hand, sum_filter]

theorem dupBits_hand (m : ℕ) :
    (dupBits m 13 : ℝ) = ∑ i, if i ∈ hand m then (left (hand m) i : ℝ) else 0 := by
  rw [dupBits_eq, ← Fin.sum_univ_eq_sum_range (fun i => if m.testBit i then copies i - 1 else 0)]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  by_cases h : m.testBit i = true
  · have h' := (mem_hand m i).2 h
    simp only [h, h', ite_true, left, copies_eq]
  · have h' : i ∉ hand m := fun h2 => h ((mem_hand m i).1 h2)
    simp only [h, h', Bool.false_eq_true, ite_false]

/-! ### The step -/

theorem pair_push (f : ℕ → ℝ) (i c : ℕ) : ∀ L, pair f (push i c L) =
    pair (fun m => if m.testBit i then 0 else c * f (m ||| 2 ^ i)) L
  | [] => rfl
  | (m, w) :: L => by
    rw [push, pair_cons]
    split_ifs with h
    · rw [pair_push f i c L]; simp [h]
    · rw [force_eq, force_eq, pair_cons, pair_push f i c L]
      simp only [h, Bool.false_eq_true, ite_false]
      push_cast; ring

theorem pair_pushAll (f : ℕ → ℝ) (L : List (ℕ × ℕ)) : ∀ n, pair f (pushAll L n) =
    pair (fun m => ∑ i ∈ range n, if m.testBit i then 0 else (copies i : ℝ) * f (m ||| 2 ^ i)) L
  | 0 => by
    simp only [pushAll, pair_nil, range_zero, sum_empty]
    induction L with
    | nil => rfl
    | cons e L ih => rw [pair_cons, ← ih]; simp
  | n + 1 => by
    rw [pushAll, pair_merge, pair_push, pair_pushAll f L n]
    simp only [pair]
    rw [← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    rw [sum_range_succ]; ring

theorem pair_lost : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (lost L s : ℝ) = s + pair (fun m => (dupBits m 13 : ℝ)) L
  | [], s => by simp [lost]
  | (m, w) :: L, s => by rw [lost, force_eq, pair_lost L, pair_cons]; push_cast; ring

theorem pair_split (f g h : ℕ → ℝ) (r : ℕ → Bool) (d : ℕ)
    (H : ∀ m, h m = if r m then g m else d * f (sumBits m 13)) :
    ∀ L, pair h L = pair g (going r L) + pair f (stopped r d L)
  | [] => by simp [going, stopped]
  | (m, w) :: L => by
    rw [pair_cons, pair_split f g h r d H L, going, stopped, H]
    split_ifs with hr
    · rw [pair_cons]; ring
    · rw [force_eq, force_eq, pair_cons]; push_cast; ring

/-- All hands in the list have `k` cards. -/
def Level (k : ℕ) (L : List (ℕ × ℕ)) : Prop := ∀ e ∈ L, (hand e.1).card = k

theorem level_mergeStep {k : ℕ} {e : ℕ × ℕ} {xs : List (ℕ × ℕ)} {rec : List (ℕ × ℕ) → List (ℕ × ℕ)}
    (he : Level k (e :: xs)) (h : ∀ ys, Level k ys → Level k (rec ys)) :
    ∀ ys, Level k ys → Level k (mergeStep e xs rec ys)
  | [], _ => he
  | y :: ys, hy => by
    have h1 : (hand e.1).card = k := he e List.mem_cons_self
    have h2 : (hand y.1).card = k := hy y List.mem_cons_self
    have h3 : Level k ys := fun z hz => hy z (List.mem_cons_of_mem _ hz)
    rw [mergeStep]
    split_ifs
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact h1
      · exact h _ hy z hz
    · rw [force_eq]
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact h1
      · exact h _ h3 z hz
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact h2
      · exact level_mergeStep he h ys h3 z hz

theorem level_merge {k : ℕ} : ∀ xs ys, Level k xs → Level k ys → Level k (merge xs ys)
  | [], _, _, h => h
  | e :: xs, ys, h, h' => by
    rw [merge]
    exact level_mergeStep h (fun ys hy => level_merge xs ys
      (fun z hz => h z (List.mem_cons_of_mem _ hz)) hy) ys h'

theorem level_push {k : ℕ} (i : Fin 13) (c : ℕ) : ∀ L, Level k L → Level (k + 1) (push i c L)
  | [], _ => by simp [push, Level]
  | (m, w) :: L, h => by
    have ih := level_push i c L fun z hz => h z (List.mem_cons_of_mem _ hz)
    rw [push]
    split_ifs with hb
    · exact ih
    · rw [force_eq, force_eq]
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · have hb' : m.testBit i = false := by simpa using hb
        have : i ∉ hand m := by rw [mem_hand, hb']; simp
        change (hand (m ||| 2 ^ (i : ℕ))).card = k + 1
        rw [hand_or m i, card_insert_of_notMem this, h (m, w) List.mem_cons_self]
      · exact ih z hz

theorem level_pushAll {k : ℕ} (L : List (ℕ × ℕ)) (h : Level k L) : ∀ n, n ≤ 13 →
    Level (k + 1) (pushAll L n)
  | 0, _ => by simp [pushAll, Level]
  | n + 1, hn => by
    rw [pushAll]
    exact level_merge _ _ (level_push ⟨n, by omega⟩ _ L h) (level_pushAll L h n (by omega))

theorem level_going {k : ℕ} (r : ℕ → Bool) (L : List (ℕ × ℕ)) (h : Level k L) :
    Level k (going r L) := by
  induction L with
  | nil => exact h
  | cons e L ih =>
    have ih' := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    rw [going]
    split_ifs
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact h _ List.mem_cons_self
      · exact ih' z hz
    · exact ih'

theorem pair_congr {f g : ℕ → ℝ} {k : ℕ} : ∀ {L : List (ℕ × ℕ)}, Level k L →
    (∀ m, (hand m).card = k → f m = g m) → pair f L = pair g L
  | [], _, _ => rfl
  | e :: L, h, H => by
    rw [pair_cons, pair_cons, H e.1 (h e List.mem_cons_self),
      pair_congr (fun z hz => h z (List.mem_cons_of_mem _ hz)) H]

theorem pair_mul (c : ℝ) (f : ℕ → ℝ) : ∀ L, pair (fun m => c * f m) L = c * pair f L
  | [] => by simp
  | e :: L => by rw [pair_cons, pair_cons, pair_mul c f L]; ring

theorem pair_add (f g : ℕ → ℝ) : ∀ L, pair (fun m => f m + g m) L = pair f L + pair g L
  | [] => by simp
  | e :: L => by rw [pair_cons, pair_cons, pair_cons, pair_add f g L]; ring

/-- **The computation gives the distribution.** -/
theorem run_spec (b : ℕ) (rule : Finset (Fin 13) → Bool) (r : ℕ → Bool) (x : ℕ)
    (hr : ∀ m, (hand m).card < 7 → r m = rule (hand m)) : ∀ k L, k ≤ 7 → Level (7 - k) L →
    pair (fun s => if x = s then 1 else 0) (run b r k L) =
      mult k * pair (fun m => (play b rule k (hand m) x).toReal) L
  | 0, L, _, hL => by
    rw [run, mult, Nat.cast_one, one_mul]
    unfold pair
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun e he => ?_
    have h7 : (hand e.1).card = 7 := hL e he
    simp only [Function.comp, play, pure_toReal, value, h7, ite_true, sumBits_hand]
  | k + 1, L, hk, hL => by
    set f : ℕ → ℝ := fun s => if x = s then 1 else 0 with hf
    have hG := level_going r L hL
    have hN : Level (7 - k) (pushAll (going r L) 13) := by
      have := level_pushAll _ hG 13 le_rfl
      have e : 7 - (k + 1) + 1 = 7 - k := by omega
      rwa [e] at this
    rw [run, force_eq]
    simp only []
    rw [List.cons_append, pair_cons, pair_append, run_spec b rule r x hr k _ (by omega) hN,
      pair_pushAll]
    push_cast
    rw [pair_lost, Nat.cast_zero, zero_add]
    -- what a hand contributes in the end
    let g : ℕ → ℝ := fun m => mult k * ((dupBits m 13 : ℝ) * f 0 + ∑ i ∈ range 13,
      if m.testBit i then 0 else (copies i : ℝ) * (play b rule k (hand (m ||| 2 ^ i)) x).toReal)
    have hsplit := pair_split f g (fun m => if r m then g m else
      ((72 + (k + 1)) * mult k : ℕ) * f (sumBits m 13)) r ((72 + (k + 1)) * mult k) (fun m => rfl) L
    have hg : pair g (going r L) = mult k * (pair (fun m => (dupBits m 13 : ℝ)) (going r L) * f 0 +
        pair (fun m => ∑ i ∈ range 13, if m.testBit i then 0 else
          (copies i : ℝ) * (play b rule k (hand (m ||| 2 ^ i)) x).toReal) (going r L)) := by
      simp only [g]
      rw [pair_mul, pair_add]
      congr 2
      have := pair_mul (f 0) (fun m => (dupBits m 13 : ℝ)) (going r L)
      rw [mul_comm _ (f 0), ← this]
      congr 1
      funext m
      ring
    rw [mul_comm (mult k : ℝ) _] at hg ⊢
    have hval : pair (fun m => if r m then g m else
        ((72 + (k + 1)) * mult k : ℕ) * f (sumBits m 13)) L =
        pair (fun m => (mult (k + 1) : ℝ) * (play b rule (k + 1) (hand m) x).toReal) L := by
      refine pair_congr hL fun m hm => ?_
      have hc : (hand m).card < 7 := by omega
      rw [play_succ, hr m hc]
      by_cases h : rule (hand m) = true
      · simp only [h, ite_true, g, mult]
        have hd : 79 - (hand m).card = 72 + (k + 1) := by omega
        rw [hd]
        push_cast
        have hne : (72 + ((k : ℝ) + 1)) ≠ 0 := by positivity
        have e1 : ∀ i : Fin 13, (left (hand m) i : ℝ) / (72 + ((k : ℝ) + 1)) *
            (if i ∈ hand m then (if x = 0 then (1 : ℝ) else 0) else
              (play b rule k (insert i (hand m)) x).toReal) =
            ((if i ∈ hand m then (left (hand m) i : ℝ) else 0) * f 0 +
              (if m.testBit i then 0 else (copies i : ℝ) *
                (play b rule k (hand (m ||| 2 ^ (i : ℕ))) x).toReal)) / (72 + ((k : ℝ) + 1)) := by
          intro i
          by_cases hi : m.testBit i = true
          · have hi' := (mem_hand m i).2 hi
            simp only [hi, hi', ite_true, hf]
            ring
          · have hi0 : m.testBit i = false := by simpa using hi
            have hi' : i ∉ hand m := fun h2 => hi ((mem_hand m i).1 h2)
            simp only [hi0, hi', Bool.false_eq_true, ite_false, hand_or m i, copies_eq, left]
            ring
        simp_rw [e1]
        rw [← sum_div, sum_add_distrib, ← sum_mul, ← dupBits_hand,
          Fin.sum_univ_eq_sum_range (fun i => if m.testBit i then (0 : ℝ) else (copies i : ℝ) *
                (play b rule k (hand (m ||| 2 ^ i)) x).toReal)]
        field_simp
      · simp only [h, Bool.false_eq_true, ite_false, mult]
        have hv : value b (hand m) = sumBits m 13 := by
          have : (hand m).card ≠ 7 := by omega
          simp [value, sumBits_hand, this]
        rw [hv]
    rw [← pair_mul, ← hval, hsplit, hg]
    ring

/-- The weight of the score `x` in a list. -/
def weight (x : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | (y, w) :: L, s => if Nat.beq x y then force (s + w) fun s' => weight x L s' else weight x L s

theorem weight_eq (x : ℕ) : ∀ L s, (weight x L s : ℝ) = s + pair (fun y => if x = y then 1 else 0) L
  | [], s => by simp [weight]
  | (y, w) :: L, s => by
    rw [weight, pair_cons]
    split_ifs with h h' h'
    · rw [force_eq, weight_eq x L]; push_cast; ring
    · exact absurd (Nat.eq_of_beq_eq_true h) h'
    · subst h'; simp at h
    · rw [weight_eq x L]; ring

/-- The list `P` is the distribution: it has the right weights, and no score is missing. -/
def checkDist (b : ℕ) (r : ℕ → Bool) (P : List ℕ) : Bool :=
  (fun L : List (ℕ × ℕ) =>
    (List.range P.length).all (fun x => Nat.beq (weight x L 0) (P.getD x 0)) &&
      L.all fun e => Nat.blt e.1 P.length) (run b r 7 [(0, 1)])

theorem pair_zero (x : ℕ) : ∀ L : List (ℕ × ℕ), (∀ e ∈ L, e.1 ≠ x) →
    pair (fun y => if x = y then 1 else 0) L = 0
  | [], _ => rfl
  | e :: L, h => by
    rw [pair_cons, pair_zero x L fun z hz => h z (List.mem_cons_of_mem _ hz)]
    have := h e List.mem_cons_self
    simp [Ne.symm this]

theorem round_eq (b : ℕ) (rule : Finset (Fin 13) → Bool) (r : ℕ → Bool) (P : List ℕ)
    (hr : ∀ m, (hand m).card < 7 → r m = rule (hand m)) (h : checkDist b r P = true) (x : ℕ) :
    (round b rule x).toReal * (mult 7 : ℕ) = P.getD x 0 := by
  have h0 : hand 0 = ∅ := by simp [hand]
  have hs := run_spec b rule r x hr 7 [(0, 1)] le_rfl (by simp [Level, h0])
  rw [pair_cons, pair_nil, h0, Nat.cast_one, one_mul, add_zero] at hs
  simp only [checkDist, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.blt_eq] at h
  unfold round
  rw [mul_comm, ← hs]
  by_cases hx : x < P.length
  · rw [← Nat.eq_of_beq_eq_true (h.1 x hx), weight_eq]; simp
  · rw [List.getD_eq_default _ _ (by omega), pair_zero x _ fun e he => by have := h.2 e he; omega]
    simp

end NumbersRound
