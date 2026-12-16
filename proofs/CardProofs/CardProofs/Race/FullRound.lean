import CardProofs.Race.Cert
import CardProofs.ModelRFacts

/-!
# One round with the full deck

The round is Model R of `CardProofs/ModelR.lean`: number cards, modifiers and Second Chances. This
file gives the distribution of the score under a policy and its expected value, the optimal policy
`rho`, and two programs. `table` computes lower and upper bounds for the optimal value of every
state, and `tableOk` checks them. `hist` computes the distribution of the score of a policy.

Nothing here uses the certificate `ModelR.allOk_true`.
-/

open Finset

namespace FullRound

open CardProofs CardProofs.ModelR Race

/-! ### The round -/

theorem p_sum (s : Fin K) (a : Bool) : ∑ i, P.p s a i = 1 := by
  have h1 : ∑ i : Fin 20, (if i.val = 0 then (1 : ℚ) else 0) = 1 := by
    rw [Fin.sum_univ_succ]; simp
  simp only [P_p, pr]
  split_ifs
  · exact h1
  · rw [← sum_div, sum_count]
    exact div_self (by exact_mod_cast (deck_pos s.val).ne')
  · exact h1

/-- The random outcome of the action `a`. -/
noncomputable def outcome (s : Fin K) (a : Bool) : PMF (Fin 20) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (P.p s a i : ℝ)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by exact_mod_cast P.p_nonneg s a i,
      ← Rat.cast_sum, p_sum]
    simp

/-- Distribution of the score from the state `s` with at most `k` more moves, when the policy is
`π` (`true`: draw, `false`: stop). -/
noncomputable def play (π : Fin K → Bool) : ℕ → Fin K → PMF ℕ
  | 0, s => PMF.pure (payoffN s.val)
  | k + 1, s => (outcome s (π s)).bind fun i => play π k (P.next s (π s) i)

/-- Distribution of the score of one round. A round has at most 33 moves (`rank_start`). -/
noncomputable def round (π : Fin K → Bool) : PMF ℕ := play π 33 start

/-- The optimal policy: draw if and only if this is strictly better than stopping, when play is
optimal afterwards. -/
def rho (s : Fin K) : Bool := decide (P.Q (P.opt 33) s false < P.Q (P.opt 33) s true)

/-- Draw with fewer than two numbers or with a Second Chance, and otherwise while the sum of the
numbers is below `t k`, where `k` is how many there are. -/
def thresholds (t : ℕ → ℕ) (s : Fin K) : Bool :=
  decide (s.val % 2 = 1 ∨ numCount (s.val / 8) < 2 ∨
    nsum (s.val / 8) 13 < t (numCount (s.val / 8)))

/-! ### Expected values by recursion -/

/-- Expected value of `f` at the end. -/
def W (f : Fin K → ℚ) (π : Fin K → Bool) : ℕ → Fin K → ℚ
  | 0, s => f s
  | k + 1, s => P.Q (W f π k) s (π s)

/-- `1` at the score `x`. -/
def ind (x : ℕ) (s : Fin K) : ℚ := if payoffN s.val = x then 1 else 0

theorem play_toReal (π : Fin K → Bool) (x : ℕ) : ∀ k s,
    (play π k s x).toReal = (W (ind x) π k s : ℝ)
  | 0, s => by
    rw [play, W, ind, PMF.pure_apply]
    by_cases h : payoffN s.val = x
    · simp [h]
    · simp [h, Ne.symm h]
  | k + 1, s => by
    rw [play, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun i _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    simp only [W, DecProblem.Q]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [ENNReal.toReal_mul, outcome, PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (by exact_mod_cast P.p_nonneg s (π s) i), play_toReal π x k]

theorem val_eq_W (π : Fin K → Bool) : ∀ k s, P.val (fun _ => π) k s = W P.payoff π k s
  | 0, _ => rfl
  | k + 1, s => by
    have : P.val (fun _ => π) k = W P.payoff π k := funext (val_eq_W π k)
    simp only [DecProblem.val, W, this]

theorem popc_le (m : ℕ) : ∀ k, popc m k ≤ k
  | 0 => le_rfl
  | k + 1 => by have := popc_le m k; rw [popc]; split_ifs <;> omega

theorem payoffN_lt (s : Fin K) : payoffN s.val < 1000 := by
  unfold payoffN
  split_ifs
  · have := s.isLt; unfold K at this; omega
  · have h1 := nsum_bound (s.val / 8) 13
    have h2 := bsum_bound (s.val / 8) 5
    have h3 : nsum (s.val / 8) 13 ≤ 200 := by
      have h4 := popc_le (s.val / 8) 13
      interval_cases (popc (s.val / 8) 13) <;> omega
    unfold score
    split_ifs <;> omega

theorem W_sum (π : Fin K → Bool) (N : ℕ) (c : ℕ → ℚ) (f : ℕ → Fin K → ℚ) : ∀ k s,
    W (fun s => ∑ x ∈ range N, c x * f x s) π k s = ∑ x ∈ range N, c x * W (f x) π k s
  | 0, _ => rfl
  | k + 1, s => by
    simp only [W, DecProblem.Q]
    simp_rw [W_sum π N c f k, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
    ring

/-- The expected score is the value of the policy in the decision problem. -/
theorem mean_play (π : Fin K → Bool) (k : ℕ) (s : Fin K) :
    mean (play π k s) = (P.val (fun _ => π) k s : ℝ) := by
  have h0 : P.payoff = fun s => ∑ x ∈ range 1000, (x : ℚ) * ind x s := by
    funext s
    have := payoffN_lt s
    simp [P_payoff, ind, this]
  rw [val_eq_W, h0, W_sum]
  unfold mean
  rw [tsum_eq_sum (s := range 1000)]
  · push_cast
    refine sum_congr rfl fun x _ => ?_
    rw [play_toReal]; ring
  · intro x hx
    have hx' : 1000 ≤ x := by simpa using hx
    have hz : ∀ k s, W (ind x) π k s = 0 := by
      intro k
      induction k with
      | zero => intro s; have := payoffN_lt s; simp only [W, ind]; exact ite_eq_right (by omega)
      | succ k ih => intro s; simp [W, DecProblem.Q, ih]
    rw [play_toReal, hz]
    simp

/-! ### The number of moves does not matter once the round is over

`Good` collects what the program checks for every state. -/

/-- Every move of positive probability lowers the rank. -/
def Good : Prop := ∀ s : Fin K, terminal s.val = false →
  (∀ i : Fin 20, count s.val i.val ≠ 0 → rank (nextHit s.val i.val % K) < rank s.val) ∧
    score (s.val / 8) < 172

theorem rank_le (s : ℕ) : rank s ≤ 34 := by unfold rank; split_ifs <;> omega

theorem next_term {s : Fin K} (ht : terminal s.val = true) (a : Bool) (i : Fin 20) :
    P.next s a i = s := by
  apply Fin.ext
  change nxt s.val a i.val % K = s.val
  simp only [nxt, ht, ite_true]
  exact Nat.mod_eq_of_lt s.isLt

theorem Q_term {s : Fin K} (ht : terminal s.val = true) (f : Fin K → ℚ) (a : Bool) :
    P.Q f s a = f s := by
  unfold DecProblem.Q
  simp only [next_term ht, ← sum_mul, p_sum, one_mul]

theorem p_hit {s : Fin K} (ht : terminal s.val = false) (i : Fin 20) :
    P.p s true i = (count s.val i.val : ℚ) / deck s.val := by
  rw [P_p]; simp [pr, ht]

theorem next_hit {s : Fin K} (ht : terminal s.val = false) (i : Fin 20) :
    P.next s true i = ⟨nextHit s.val i.val % K, Nat.mod_lt _ K_pos⟩ := by
  rw [P_next]; simp [nxt, ht]

/-- The state "stopped with score `x`". -/
def done (x : ℕ) (h : x < 172) : Fin K := ⟨KL + x, by unfold K; omega⟩

theorem terminal_done (x : ℕ) (h : x < 172) : terminal (done x h).val = true := by
  simp [terminal, done]

theorem Q_stop {s : Fin K} (ht : terminal s.val = false) (hs : score (s.val / 8) < 172)
    (f : Fin K → ℚ) : P.Q f s false = f (done _ hs) := by
  have hn : ∀ i, P.next s false i = done _ hs := by
    intro i
    rw [P_next]
    apply Fin.ext
    simp only [nxt, ht, Bool.false_eq_true, ite_false, done]
    exact Nat.mod_eq_of_lt (by unfold K; omega)
  unfold DecProblem.Q
  simp only [hn, ← sum_mul, p_sum, one_mul]

/-- Two functions that agree on all states of smaller rank have the same average after a move. -/
theorem Q_congr (G : Good) {s : Fin K} (ht : terminal s.val = false) {f g : Fin K → ℚ}
    (h : ∀ t : Fin K, rank t.val < rank s.val → f t = g t) (a : Bool) : P.Q f s a = P.Q g s a := by
  obtain ⟨h1, h2⟩ := G s ht
  cases a
  · rw [Q_stop ht h2, Q_stop ht h2]
    refine h _ ?_
    rw [rank_zero (terminal_done _ h2)]
    exact rank_pos ht
  · unfold DecProblem.Q
    refine sum_congr rfl fun i _ => ?_
    by_cases hc : count s.val i.val = 0
    · rw [p_hit ht, hc]; simp
    · rw [h]
      rw [next_hit ht]
      exact h1 i hc

theorem W_stable (G : Good) (f : Fin K → ℚ) (π : Fin K → Bool) : ∀ r, ∀ s : Fin K, rank s.val = r →
    ∀ n, r ≤ n → W f π n s = W f π r s := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro s hs n hn
    cases ht : terminal s.val
    · have hr := rank_pos ht
      obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      simp only [W]
      refine Q_congr G ht (fun t h => ?_) _
      rw [ih _ (by omega) t rfl n (by omega), ih _ (by omega) t rfl r (by omega)]
    · have hc : ∀ n, W f π n s = f s := by
        intro n
        induction n with
        | zero => rfl
        | succ n ihn => rw [W, Q_term ht, ihn]
      rw [hc, hc]

theorem opt_stable (G : Good) : ∀ r, ∀ s : Fin K, rank s.val = r →
    ∀ n, r ≤ n → P.opt n s = P.opt r s := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro s hs n hn
    cases ht : terminal s.val
    · have hr := rank_pos ht
      obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      simp only [DecProblem.opt]
      refine congrArg _ (funext fun a => Q_congr G ht (fun t h => ?_) _)
      rw [ih _ (by omega) t rfl n (by omega), ih _ (by omega) t rfl r (by omega)]
    · have hc : ∀ n, P.opt n s = P.payoff s := by
        intro n
        induction n with
        | zero => rfl
        | succ n ihn =>
          simp only [DecProblem.opt]
          have : P.Q (P.opt n) s = fun _ => P.payoff s := funext fun a => by rw [Q_term ht, ihn]
          rw [this]
          exact Finset.sup'_const _ _
      rw [hc, hc]

/-- The value with optimal play, for any sufficient number of moves. -/
def Vopt (s : Fin K) : ℚ := P.opt (rank s.val) s

theorem opt_eq_Vopt (G : Good) {s : Fin K} {n : ℕ} (h : rank s.val ≤ n) : P.opt n s = Vopt s :=
  opt_stable G _ s rfl n h

theorem Vopt_term {s : Fin K} (ht : terminal s.val = true) : Vopt s = payoffN s.val := by
  unfold Vopt
  rw [rank_zero ht]
  rfl

theorem sup_bool (f : Bool → ℚ) :
    (univ : Finset Bool).sup' univ_nonempty f = max (f false) (f true) := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun a _ => by cases a <;> simp
  · exact max_le (Finset.le_sup' f (mem_univ _)) (Finset.le_sup' f (mem_univ _))

theorem Vopt_live (G : Good) {s : Fin K} (ht : terminal s.val = false) :
    Vopt s = max (score (s.val / 8) : ℚ) (P.Q Vopt s true) := by
  have hr := rank_pos ht
  obtain ⟨h1, h2⟩ := G s ht
  unfold Vopt
  obtain ⟨r, hr'⟩ : ∃ r', rank s.val = r' + 1 := ⟨rank s.val - 1, by omega⟩
  rw [hr']
  simp only [DecProblem.opt]
  have hQ : ∀ a, P.Q (P.opt r) s a = P.Q Vopt s a := fun a =>
    Q_congr G ht (fun t h => opt_eq_Vopt G (by omega)) a
  rw [sup_bool, hQ, hQ, Q_stop ht h2, Vopt_term (terminal_done _ h2)]
  congr 2
  simp [payoffN, done]

theorem rho_live (G : Good) {s : Fin K} (ht : terminal s.val = false) :
    rho s = decide ((score (s.val / 8) : ℚ) < P.Q Vopt s true) := by
  obtain ⟨h1, h2⟩ := G s ht
  have hQ : ∀ a, P.Q (P.opt 33) s a = P.Q Vopt s a := fun a =>
    Q_congr G ht (fun t h => opt_eq_Vopt G (by have := rank_le s.val; omega)) a
  unfold rho
  rw [hQ, hQ, Q_stop ht h2, Vopt_term (terminal_done _ h2)]
  congr 2
  simp [payoffN, done]

/-- `rho` attains the optimal value. -/
theorem W_rho (G : Good) : ∀ r, ∀ s : Fin K, rank s.val = r → W P.payoff rho r s = Vopt s := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro s hs
    cases ht : terminal s.val
    · have hr := rank_pos ht
      obtain ⟨h1, h2⟩ := G s ht
      obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      have hQ : ∀ a, P.Q (W P.payoff rho r) s a = P.Q Vopt s a := fun a =>
        Q_congr G ht (fun t h => by
          rw [W_stable G P.payoff rho _ t rfl r (by omega), ih _ (by omega) t rfl]) a
      rw [W, hQ, Vopt_live G ht, rho_live G ht]
      by_cases h : (score (s.val / 8) : ℚ) < P.Q Vopt s true
      · simp [h, max_eq_right h.le]
      · simp only [h, decide_false]
        rw [Q_stop ht h2, Vopt_term (terminal_done _ h2), max_eq_left (not_lt.1 h)]
        simp [payoffN, done]
    · rw [← hs, rank_zero ht, Vopt_term ht]; rfl

theorem rank_start' : rank start.val ≤ 33 := rank_start.le

/-- **No policy has a larger expected score than `rho`**, even if it may look at the number of moves
left. -/
theorem rho_optimal (G : Good) (π : DPolicy (Fin K) Bool) :
    (P.val π 33 start : ℝ) ≤ mean (round rho) := by
  unfold round
  rw [mean_play, val_eq_W, W_stable G P.payoff rho _ start rfl 33 rank_start', W_rho G _ _ rfl,
    ← opt_eq_Vopt G rank_start']
  exact_mod_cast DecProblem.val_le_opt π 33 start

/-! ### Arrays -/

/-- Entry `s`, or 0. -/
@[inline] def rd (A : Array ℕ) (s : ℕ) : ℕ := A.getD s 0

theorem rd_modify (A : Array ℕ) (t : ℕ) (g : ℕ → ℕ) (s : ℕ) (hs : s < A.size) :
    rd (A.modify t g) s = if s = t then g (rd A s) else rd A s := by
  have hs' : s < (A.modify t g).size := by simpa using hs
  simp only [rd, Array.getD, hs, hs', dite_true, Array.getInternal_eq_getElem, Array.getElem_modify]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

/-- `∑ A[s] * u s`. -/
def dot (u : ℕ → ℚ) (A : Array ℕ) : ℚ := ∑ s ∈ range A.size, (rd A s : ℚ) * u s

theorem dot_modify (u : ℕ → ℚ) (A : Array ℕ) (t : ℕ) (g : ℕ → ℕ) (ht : t < A.size) :
    dot u (A.modify t g) = dot u A + ((g (rd A t) : ℚ) - rd A t) * u t := by
  unfold dot
  rw [Array.size_modify]
  have h : ∀ s ∈ range A.size, (rd (A.modify t g) s : ℚ) * u s =
      (rd A s : ℚ) * u s + if s = t then ((g (rd A t) : ℚ) - rd A t) * u t else 0 := by
    intro s hs
    rw [rd_modify A t g s (mem_range.1 hs)]
    split_ifs with h
    · subst h; ring
    · ring
  rw [sum_congr rfl h, sum_add_distrib, sum_ite_eq' _ t]
  simp [ht]

/-! ### The distribution of the score of a policy -/

/-- Pass the weight `w` per card on to the states after drawing one of the cards `0, ..., n - 1`. -/
def pushCards (s w : ℕ) : ℕ → Array ℕ → Array ℕ
  | 0, A => A
  | i + 1, A =>
    let c := count s i
    pushCards s w i (if c = 0 then A else A.modify (nextHit s i % K) (· + w * c))

/-- Pass the weight of the state `s` on. -/
def visit (pol : ℕ → Bool) (s : ℕ) (A : Array ℕ) : Array ℕ :=
  let w := rd A s
  if w = 0 then A
  else if terminal s = false ∧ pol s = true then
    let w' := w / deck s
    pushCards s w' 20 (A.modify s fun _ => 0)
  else if score (s / 8) < 172 then
    (A.modify s fun _ => 0).modify ((KL + score (s / 8)) % K) (· + w)
  else A

/-- In every pair `2 j, 2 j + 1` of states the second comes first: a Second Chance that is used up
leads from the second to the first. -/
def order (i : ℕ) : ℕ := if i % 2 = 0 then i + 1 else i - 1

/-- Visit `n` states, starting with number `i`. -/
def sweep (pol : ℕ → Bool) : ℕ → ℕ → Array ℕ → Array ℕ
  | 0, _, A => A
  | n + 1, i, A => sweep pol n (i + 1) (visit pol (order i) A)

/-- The distribution of the score times `D`, after the live states. -/
def hist (pol : ℕ → Bool) (D : ℕ) : Array ℕ :=
  sweep pol KL 0 ((Array.replicate K 0).modify 0 fun _ => D)

/-- The program returns the list `L`, and no weight got lost. -/
def histOk (pol : ℕ → Bool) (D : ℕ) (L : List ℕ) : Bool :=
  let A := hist pol D
  (List.range 172).all (fun x => rd A (KL + x) == L.getD x 0) && L.length == 172 && L.sum == D

section

variable (G : Good) (π : Fin K → Bool) (x : ℕ)

/-- The probability of the score `x` from the state `s`. -/
def prob (s : ℕ) : ℚ := if h : s < K then W (ind x) π (rank s) ⟨s, h⟩ else 0

theorem W_nonneg : ∀ k s, 0 ≤ W (ind x) π k s
  | 0, s => by simp only [W, ind]; split_ifs <;> norm_num
  | k + 1, s => sum_nonneg fun i _ => mul_nonneg (P.p_nonneg _ _ _) (W_nonneg k _)

theorem prob_nonneg (s : ℕ) : 0 ≤ prob π x s := by
  unfold prob; split_ifs
  · exact W_nonneg _ _ _ _
  · exact le_rfl

theorem prob_term (s : Fin K) (ht : terminal s.val = true) :
    prob π x s.val = if payoffN s.val = x then 1 else 0 := by
  simp only [prob, s.isLt, dite_true, rank_zero ht, W, ind]

include G in
theorem prob_hit (s : Fin K) (ht : terminal s.val = false) (hπ : π s = true) :
    prob π x s.val = ∑ i : Fin 20, (count s.val i.val : ℚ) / deck s.val *
      prob π x (nextHit s.val i.val % K) := by
  have hr := rank_pos ht
  obtain ⟨r, hr'⟩ : ∃ r', rank s.val = r' + 1 := ⟨rank s.val - 1, by omega⟩
  simp only [prob, s.isLt, dite_true, Nat.mod_lt _ K_pos]
  rw [hr', W, hπ]
  unfold DecProblem.Q
  refine sum_congr rfl fun i _ => ?_
  rw [p_hit ht]
  by_cases hc : count s.val i.val = 0
  · simp [hc]
  · have := (G s ht).1 i hc
    rw [next_hit ht, W_stable G (ind x) π _ ⟨nextHit s.val i.val % K, Nat.mod_lt _ K_pos⟩ rfl r
      (by simp only; omega)]

include G in
theorem prob_stop (s : Fin K) (ht : terminal s.val = false) (hπ : π s = false) :
    prob π x s.val = prob π x ((KL + score (s.val / 8)) % K) := by
  have hr := rank_pos ht
  obtain ⟨r, hr'⟩ : ∃ r', rank s.val = r' + 1 := ⟨rank s.val - 1, by omega⟩
  have hs := (G s ht).2
  have hmod : (KL + score (s.val / 8)) % K = (done _ hs).val :=
    Nat.mod_eq_of_lt (by unfold K; omega)
  rw [hmod]
  simp only [prob, s.isLt, dite_true, (done _ hs).isLt]
  rw [hr', W, hπ, Q_stop ht hs,
    W_stable G (ind x) π _ (done _ hs) rfl r (by rw [rank_zero (terminal_done _ hs)]; omega)]

theorem size_pushCards (s w : ℕ) : ∀ n A, (pushCards s w n A).size = A.size
  | 0, _ => rfl
  | i + 1, A => by
    simp only [pushCards]
    rw [size_pushCards s w i]
    split_ifs <;> simp

theorem dot_pushCards (u : ℕ → ℚ) (s w : ℕ) : ∀ n (A : Array ℕ), A.size = K →
    dot u (pushCards s w n A) =
      dot u A + ∑ i ∈ range n, (w * count s i : ℚ) * u (nextHit s i % K)
  | 0, A, _ => by simp [pushCards]
  | i + 1, A, hA => by
    simp only [pushCards]
    rw [dot_pushCards u s w i _ (by split_ifs <;> simp [hA]), sum_range_succ]
    split_ifs with hc
    · simp [hc]
    · rw [dot_modify u A _ _ (by rw [hA]; exact Nat.mod_lt _ K_pos)]
      push_cast; ring

theorem size_visit (pol : ℕ → Bool) (s : ℕ) (A : Array ℕ) : (visit pol s A).size = A.size := by
  simp only [visit]
  split_ifs <;> simp [size_pushCards]

include G in
/-- Passing weight on does not raise `∑ weight * probability`. -/
theorem dot_visit (pol : ℕ → Bool)
    (hpol : ∀ s : Fin K, terminal s.val = false → pol s.val = π s) (s : ℕ) (hs : s < KL)
    (A : Array ℕ) (hA : A.size = K) :
    dot (prob π x) (visit pol s A) ≤ dot (prob π x) A := by
  have hsK : s < K := by unfold K; omega
  have hsA : s < A.size := by omega
  have hmK : ∀ y, y % K < A.size := fun y => by rw [hA]; exact Nat.mod_lt _ K_pos
  simp only [visit]
  split_ifs with h0 h1 hlt
  · exact le_rfl
  · obtain ⟨ht, hp⟩ := h1
    have hπ : π ⟨s, hsK⟩ = true := by rw [← hpol ⟨s, hsK⟩ ht]; exact hp
    rw [dot_pushCards _ _ _ _ _ (by simp [hA]), dot_modify _ _ _ _ hsA]
    have h2 := prob_hit G π x ⟨s, hsK⟩ ht hπ
    simp only at h2
    have hD : (0 : ℚ) < deck s := by exact_mod_cast deck_pos s
    have h3 : ((rd A s / deck s : ℕ) : ℚ) ≤ (rd A s : ℚ) / deck s := Nat.cast_div_le
    have h4 : ∑ i ∈ range 20, (((rd A s / deck s : ℕ) : ℚ) * count s i) *
        prob π x (nextHit s i % K) ≤ rd A s * prob π x s := by
      rw [h2, Fin.sum_univ_eq_sum_range
        (fun i => (count s i : ℚ) / deck s * prob π x (nextHit s i % K)), mul_sum]
      refine sum_le_sum fun i _ => ?_
      have h5 := prob_nonneg π x (nextHit s i % K)
      calc ((rd A s / deck s : ℕ) : ℚ) * count s i * prob π x (nextHit s i % K)
          ≤ (rd A s : ℚ) / deck s * count s i * prob π x (nextHit s i % K) := by gcongr
        _ = _ := by ring
    push_cast
    linarith
  · rw [dot_modify _ _ _ _ (by rw [Array.size_modify]; exact hmK _), dot_modify _ _ _ _ hsA]
    have h2 : prob π x s = prob π x ((KL + score (s / 8)) % K) := by
      cases ht : terminal s
      · have hp : pol s = false := by simpa [ht] using h1
        exact prob_stop G π x ⟨s, hsK⟩ ht (by rw [← hpol ⟨s, hsK⟩ ht]; exact hp)
      · -- a hand of seven numbers
        have hmod : (KL + score (s / 8)) % K = (done _ hlt).val :=
          Nat.mod_eq_of_lt (by unfold K; omega)
        rw [hmod, prob_term π x ⟨s, hsK⟩ ht, prob_term π x _ (terminal_done _ hlt)]
        simp [payoffN, done, Nat.not_le.2 hs]
    push_cast
    rw [h2]
    linarith
  · exact le_rfl

end

end FullRound
