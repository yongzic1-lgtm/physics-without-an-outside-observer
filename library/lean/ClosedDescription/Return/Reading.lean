import Mathlib
import ClosedDescription.Return.RestEnergy
import ClosedDescription.Ends.CommonPhase
import ClosedDescription.Return.CompleteReturn
import ClosedDescription.Laws.Motion

/-!
# The reading of a first return to the reference turn

The walk of changes of line starts just after the reference turn `e = (o; k → h)`, which arrives at the
origin `o` along `k` and leaves it along `h`, and it stops when `e` recurs. Such a first return is cut at
its arrivals at the origin into excursions: an excursion leaves the origin along a line `p`, does not
meet the origin in between, and arrives back along a line `q`. After an arrival along `q` the next
departure is along any other line; the departure along `h` after an arrival along `k` is the closing
turn. Every turn has the probability `1/4`, so a first return of `T` turns has the probability
`4⁻¹ ^ T`.

On these words the file shows:
* an excursion that leaves along `p` arrives back along `q` with the probability `21/121` (`q = p`) or
  `25/121`, and it arrives back with certainty;
* the first return to the reference turn is certain: the probabilities of all first returns sum to one,
  and the first returns form a probability space (`returnPMF`);
* the walk from every arrival away from the origin reaches the origin with certainty, and the five
  first arrivals together meet every arrival away from the origin once on average;
* each of the `320` turns occurs once on average in a first return (the occupation formula of Kac, on
  the words); hence the mean number of turns is `320` and the mean number of detections is `1836`;
* the sign of an excursion (the sign of its word in the joint records) divides the excursions from `p`
  to `q` into two parts of probabilities `(M ± K)/2`, with `M = 21/121` or `25/121` and `K = -1/95`;
* the first `m` arrivals at the origin lie on the three lines `C` other than `h` and `k` with the
  probability `(75/121) (73/121)^(m-1)`; the closed returns at the recorded endpoint,
  `X = ∑_{m ≤ L_C} c_m / m` with `c_m Pr(H_m) = (3/5)^m`, have the mean `ln (5/2)`;
* `m` prescribed arrival lines at the origin carry the signed weight `(-1/95)^m` times the weight of the
  departures in between; hence the signed reading of the turn, `Z₅` (five distinct arrival lines), and
  of its field, `Z₃₃` (two triples that permute `C`), have the means `(-5/38)^5` and `(5/38)^6`;
* **the reading `Y = N_e + X/6 + Z₅ - H_b(s*) Z₃₃` of a first return has the mean `R`, the rest
  energy** (`mean_readY`), and `|Y| ≤ 7 T + 10^5` on every first return (`abs_readY_le`).
* the phase emitted at the joint outcomes over a first return: the detections of the turns that start
  there and, at the origin, the endpoint phase `c* = ℓ_o + s*` of the closing departure; `c* = R - 1836`
  at the origin, `100` at the other end of `h`, `124` at the fourteen others, `R` in total;
* the residue of the pole between two ends on the two sheets of the walk: when both parities of the
  length occur, only the sum of the two sheets has a pole at `z = 1`, with the residue `E A · E B / E T`
  times its projector (`tendsto_renewal_residue_matrix`); on the first returns both parities occur, the
  square `k, h, k, h` of four turns and a pentagon of five (`abs_mean_parity_lt_one`).
* the emitted phase is the mean of a reading of the first returns at each joint outcome
  (`mean_emittedRead`), and these readings add up to `Y` on every first return (`sum_emittedRead`);
* the length of a first return has an exponential moment: the first returns of `n + 2` lines grow at
  most like `(15/4)^n` (`retLines_div_le`), and `E ρ^T ≤ 10000` for `ρ = 1 + 10⁻⁷` (`wordSum_rho_le`,
  `integrable_rho_pow`); hence the tail `Pr(T > 80 m) ≤ (1 - 4^(-80))^m` (`tail_turns`).
* the root `z(v, u)` of the series of returns `E[z^T e^{-ivY} e^{-iu}] = 1` exists near `(v, u) = (0, 0)`
  with `z(0, 0) = 1`, and it is differentiable there with `320 ∂_v z = i R` and `320 ∂_u z = i`
  (`exists_root_of_returns`, by the implicit function theorem: the series and its two partial derivatives
  are dominated by a multiple of `ρ^T`); so the slope of the root of the walk is `i R / 320` with nothing
  assumed, the length and the reading of the returns satisfying the hypotheses of
  `CommonPhase.root_slope_of_returns` (`root_slope_walk`).
* the weak contact, in any frame: the chirality `Γ* = i β⁰ β^a β^b β^c = -i ω_C` squares to one, commutes
  with every direction `Γ(n)` of space and is reversed by `γ_h` and `γ_k`; on `D_σ(n) = P_σ (1 + Γ(n))/2`
  the helicity is `σ` (`helicity`); a common helicity has the weight
  `(1/16) Tr[P_{-σ} P_{-τ} (1 - Γ(n))(1 + Γ(m))] = (1/8) δ_{στ} (1 - n·m)` (`trace_helicity_weight`). On two
  systems the contact of the turn plane `K = 𝒱 + Π - ω_C ⊗ ω_C` is `𝒱 + 𝒜` with `𝒜 = (Γ* ⊗ Γ*) 𝒱`
  (`contactK_eq_add`, `contactA_eq_mul`); `K² = 8K`, `Tr K = 16`, `Tr K² = 128` (`contactK_sq`,
  `trace_contactK`, `trace_contactK_sq`); `K = 8(R_+ + R_-)` with the chiral parts `R_σ = (P_σ ⊗ P_σ) K/8`,
  each a projector of trace one, `R_- R_+ = 0`, exchanged by `γ_h ⊗ γ_h` (`contactK_eq_R`, `contactR_sq`,
  `trace_contactR`, `contactR_mul_minus_plus`, `conj_contactR`); the left-chiral contact
  `K_L = [(1 - Γ*) ⊗ (1 - Γ*)] 𝒱 = 16 R_-`, `Tr K_L² = 256`, `K R_+ = 8 R_+`, `K_L R_+ = 0`
  (`contactKL_eq`, `trace_contactKL_sq`, `contactK_mul_R`, `contactKL_mul_R_plus`).
* the contact of the turn plane is eight times the product of the three tests `n̂_j = (1 - γ_j ⊗ γ_j)/2` of
  the lines of space (`eight_lineTests`); the step phases `V_θ = diag(e^{iθq})` of the charges move each
  junction amplitude by the phase of the transferred charge, `e^{iθ(q_j - q_i)}`, and change no probability
  (`transfer_entry`, `norm_transfer_entry`); with `ℰ = R ℰ_e` the three pairings of the static potential
  carry `ℰ₁ℰ₂/ℰ² = R⁻², R⁻¹, 1` (`pairing_ratios`).
* five directions with `v_s · v_t = δ_{st} - 1/5` have the length `2/√5`, and the displacement
  `x(w) = ε ∑_r (-1)^{r-1} v_{t_r}` of a word of `T` lines has `|x(w)| ≤ 2εT/√5` (`norm_displacement_le`).

Thing: the first returns to the reference turn as words of excursions, with the probability `4⁻¹ ^ T`.
Unknown: how often a first return takes each turn on average; its mean length; its mean detections; the
mean of its reading.
Uses: `RestEnergy` (the turns, the detections and their sum `1836`, the level `s*` and its equation,
`restEnergyRatio`); `CommonPhase` (`root_slope_of_returns`, `natCast_le_pow_div`); `Motion` (`Frame` and its trace rules; the emission of the detections, the scalar residue of the pole between
two ends); `CompleteReturn` (the return probabilities `returnProb`, the signed returns
`signedReturn`, their series, the closed returns `hasSum_closed_returns`); `RepeatedReturns` (the first
returns counted by words, with and without signs, the walk that avoids the origin, the bound by a fixed
point); `Problem` (the graph, the steps, the words).
Gives: `wordSum_one` and `returnPMF` (the first returns as a probability space), `retFrom_eq_one`,
`sum_pathGen_start`, `wordSum_count` (every turn once on average), `mean_turns` (`E T = 320`),
`mean_detections_return` (`E N_e = 1836`), `readY` and `mean_readY` (`E Y = restEnergyRatio`),
`abs_readY_le` (`|Y| ≤ 7 T + 10^5`), `emitted` with `emitted_origin` (`c* = R - 1836`) and `sum_emitted`
(`R`), `tendsto_renewal_residue_matrix`, `abs_mean_parity_lt_one`, `mean_emittedRead`, `integrable_rho_pow`,
`tail_turns`, `exists_root_of_returns`, `root_slope_walk`, `helicity`, `trace_helicity_weight`,
`contactK_eq_add`, `contactA_eq_mul`, `contactK_sq`, `trace_contactK_sq`, `contactK_eq_R`, `contactKL_eq`,
`trace_contactKL_sq`, `contactR_sq`, `trace_contactR`, `conj_contactR`, `contactKL_mul_R_plus`,
`eight_lineTests`, `transfer_entry`, `norm_transfer_entry`, `pairing_ratios`, `norm_displacement_le`.
-/

namespace ClosedDescription.Reading

open Finset Problem.Graph Problem.Words Problem.Returns
open ClosedDescription.RestEnergy ClosedDescription.RepeatedReturns ClosedDescription.CompleteReturn
open scoped ENNReal

noncomputable section

open Classical

/-! ## First returns to the origin -/

open Classical in
/-- The middles `w` of the first returns `p w q` to the origin that leave along `p`, arrive along `q`
and take `n` lines in between. -/
def middles (p q : Fin 5) (n : ℕ) : Finset (List (Fin 5)) :=
  (words n).filter fun w => IsFirstReturn (p :: w ++ [q])

theorem mem_middles {p q : Fin 5} {n : ℕ} {w : List (Fin 5)} :
    w ∈ middles p q n ↔ w.length = n ∧ IsFirstReturn (p :: w ++ [q]) := by
  classical
  unfold middles
  rw [Finset.mem_filter, mem_words]

/-- An excursion: a first return to the origin. It leaves along `first`, takes the `n` lines `mid`,
and arrives along `last`; its word of lines is `first :: mid ++ [last]`. -/
structure Exc where
  first : Fin 5
  last : Fin 5
  n : ℕ
  mid : List (Fin 5)
  mem : mid ∈ middles first last n

namespace Exc

/-- The word of lines of an excursion. -/
def word (x : Exc) : List (Fin 5) := x.first :: x.mid ++ [x.last]

/-- The number of lines of an excursion. -/
def len (x : Exc) : ℕ := x.n + 2

theorem isFirstReturn (x : Exc) : IsFirstReturn x.word := (mem_middles.1 x.mem).2

theorem mid_length (x : Exc) : x.mid.length = x.n := (mem_middles.1 x.mem).1

end Exc

/-- The excursions as a sum of finite sets, one for each pair of lines and each length. -/
def excEquiv : Exc ≃ Σ pq : Fin 5 × Fin 5, Σ n : ℕ, ↥(middles pq.1 pq.2 n) where
  toFun x := ⟨(x.first, x.last), x.n, ⟨x.mid, x.mem⟩⟩
  invFun y := ⟨y.1.1, y.1.2, y.2.1, y.2.2.1, y.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Countable Exc := Countable.of_equiv _ excEquiv.symm

/-- A sum over the excursions, by their lines and their lengths. -/
theorem tsum_exc (f : Exc → ℝ≥0∞) :
    ∑' x, f x = ∑ p : Fin 5, ∑ q : Fin 5, ∑' n : ℕ, ∑ w : ↥(middles p q n), f ⟨p, q, n, w.1, w.2⟩ := by
  rw [← excEquiv.symm.tsum_eq, ENNReal.tsum_sigma', tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [ENNReal.tsum_sigma']
  refine tsum_congr fun n => ?_
  rw [tsum_fintype]
  rfl

/-- The probability of the lines of an excursion after its first: `4⁻¹` for each. -/
def wt (x : Exc) : ℝ≥0∞ := 4⁻¹ ^ (x.n + 1)

/-- The walk counts the first returns: the number of middles is `retLines`. -/
theorem card_middles (p q : Fin 5) (n : ℕ) : ((middles p q n).card : ℤ) = retLines p q n := by
  rw [retLines_eq_sum_words, middles, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> simp

theorem ofReal_div_four_pow (c : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    ENNReal.ofReal (c / 4 ^ n) = ENNReal.ofReal c * 4⁻¹ ^ n := by
  rw [div_eq_mul_inv, ENNReal.ofReal_mul hc, ← inv_pow, ENNReal.ofReal_pow (by norm_num)]
  congr 2
  rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

theorem tsum_card_middles (p q : Fin 5) :
    ∑' n : ℕ, ((middles p q n).card : ℝ≥0∞) * 4⁻¹ ^ (n + 1) = ENNReal.ofReal (returnProb p q) := by
  rw [returnProb, ENNReal.ofReal_tsum_of_nonneg
    (fun n => div_nonneg (by exact_mod_cast retLines_nonneg p q n) (by positivity))
    (summable_returnProb p q)]
  refine tsum_congr fun n => ?_
  rw [ofReal_div_four_pow _ (by exact_mod_cast retLines_nonneg p q n) (n + 1), ← card_middles]
  congr 1
  simp

/-- **The excursions by their lines.** The excursions that leave along `p` and arrive along `q` have the
probability `returnProb p q`. -/
theorem tsum_lines_wt (g : Fin 5 → Fin 5 → ℝ≥0∞) :
    ∑' x : Exc, g x.first x.last * wt x = ∑ p, ∑ q, g p q * ENNReal.ofReal (returnProb p q) := by
  rw [tsum_exc]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [← tsum_card_middles, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [wt, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  ring

theorem returnProb_nonneg' (p q : Fin 5) : 0 ≤ returnProb p q := by
  rw [returnProb_eq]
  split_ifs <;> norm_num

/-- Every excursion arrives back: the excursions that leave along `p` have the probability one. -/
theorem tsum_first_wt (p : Fin 5) :
    ∑' x : Exc, (if x.first = p then 1 else 0) * wt x = 1 := by
  have h := tsum_lines_wt (fun p' _ => if p' = p then 1 else 0)
  rw [h, Finset.sum_eq_single p (fun b _ hb => by simp [hb]) (by simp)]
  simp only [eq_self_iff_true, if_true, one_mul]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ => returnProb_nonneg' p q), sum_returnProb,
    ENNReal.ofReal_one]

/-! ## The first returns to the reference turn -/

/-- After an arrival at the origin along `q`, a departure along `p` that does not close the reference
turn `(o; k → h)`: a line other than `q`, and not `h` after `k`. -/
def Leaves (h k q p : Fin 5) : Prop := p ≠ q ∧ ¬ (q = k ∧ p = h)

instance (h k q p : Fin 5) : Decidable (Leaves h k q p) := by
  unfold Leaves
  infer_instance

/-- The excursions that follow an arrival at the origin along `q`, up to the closing turn: the closing
turn is the departure along `h` after an arrival along `k`. -/
def Cont (h k : Fin 5) : Fin 5 → List Exc → Prop
  | q, [] => q = k
  | q, x :: l => Leaves h k q x.first ∧ Cont h k x.last l

/-- **A first return to the reference turn** `e = (o; k → h)`, cut at its arrivals at the origin: a first
excursion that leaves along `h` (the departure of `e`), then the excursions that follow until `e` closes.
It contains `e` once, at its end. -/
def IsReturnWord (h k : Fin 5) : List Exc → Prop
  | [] => False
  | x :: l => x.first = h ∧ Cont h k x.last l

/-- The number of turns `T` of a list of excursions: their lines. -/
def turns (l : List Exc) : ℕ := (l.map Exc.len).sum

theorem turns_nil : turns [] = 0 := rfl

theorem turns_cons (x : Exc) (l : List Exc) : turns (x :: l) = x.n + 2 + turns l := rfl

/-- A list is empty or a first element followed by a list. -/
def listOptionEquiv (α : Type*) : Option (α × List α) ≃ List α where
  toFun o := match o with
    | none => []
    | some (a, l) => a :: l
  invFun l := match l with
    | [] => none
    | a :: l => some (a, l)
  left_inv o := by
    rcases o with _ | ⟨a, l⟩ <;> rfl
  right_inv l := by
    rcases l with _ | ⟨a, l⟩ <;> rfl

theorem tsum_list {α : Type*} (f : List α → ℝ≥0∞) :
    ∑' l, f l = f [] + ∑' a, ∑' l, f (a :: l) := by
  have hprod : (∑' a, ∑' l, f (a :: l)) = ∑' p : α × List α, f (p.1 :: p.2) :=
    (ENNReal.tsum_prod' (f := fun p : α × List α => f (p.1 :: p.2))).symm
  rw [← (listOptionEquiv α).tsum_eq, ENNReal.tsum_eq_add_tsum_ite none, hprod]
  congr 1
  rw [← (Option.some_injective (α × List α)).tsum_eq]
  · refine tsum_congr fun p => ?_
    rw [if_neg (Option.some_ne_none p)]
    rfl
  · intro o ho
    rcases o with _ | p
    · exact absurd (if_pos rfl) ho
    · exact ⟨p, rfl⟩

open Classical in
/-- The sum over the continuations after an arrival along `q`, with the probability `4⁻¹` of each of
their turns and of the closing departure, of a quantity `F` read on them. -/
def contSum (h k q : Fin 5) (F : List Exc → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' l : List Exc, if Cont h k q l then 4⁻¹ ^ (turns l + 1) * F l else 0

open Classical in
/-- The same over the continuations of `N` excursions. -/
def contSumN (h k q : Fin 5) (N : ℕ) (F : List Exc → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' l : List Exc, if Cont h k q l ∧ l.length = N then 4⁻¹ ^ (turns l + 1) * F l else 0

theorem contSum_eq_tsum (h k q : Fin 5) (F : List Exc → ℝ≥0∞) :
    contSum h k q F = ∑' N, contSumN h k q N F := by
  unfold contSum contSumN
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun l => ?_
  rw [tsum_eq_single l.length]
  · by_cases hc : Cont h k q l
    · rw [if_pos hc, if_pos ⟨hc, rfl⟩]
    · rw [if_neg hc, if_neg (fun h' => hc h'.1)]
  · intro N hN
    rw [if_neg (fun h' => hN h'.2.symm)]

theorem contSumN_zero (h k q : Fin 5) (F : List Exc → ℝ≥0∞) :
    contSumN h k q 0 F = if q = k then 4⁻¹ * F [] else 0 := by
  unfold contSumN
  rw [tsum_list]
  have hcons : ∀ (x : Exc) (l : List Exc),
      (if Cont h k q (x :: l) ∧ (x :: l).length = 0 then (4⁻¹ : ℝ≥0∞) ^ (turns (x :: l) + 1) * F (x :: l)
        else 0) = 0 := fun x l => if_neg (fun h' => Nat.succ_ne_zero _ h'.2)
  simp only [hcons, tsum_zero, add_zero]
  by_cases hq : q = k
  · rw [if_pos ⟨hq, rfl⟩, if_pos hq, turns_nil, zero_add, pow_one]
  · rw [if_neg (fun h' => hq h'.1), if_neg hq]

theorem contSumN_succ (h k q : Fin 5) (N : ℕ) (F : List Exc → ℝ≥0∞) :
    contSumN h k q (N + 1) F = ∑' x : Exc, if Leaves h k q x.first then
      4⁻¹ * wt x * contSumN h k x.last N (fun l => F (x :: l)) else 0 := by
  unfold contSumN
  rw [tsum_list]
  have h0 : (if Cont h k q [] ∧ ([] : List Exc).length = N + 1 then
      (4⁻¹ : ℝ≥0∞) ^ (turns [] + 1) * F [] else 0) = 0 :=
    if_neg (fun h' => Nat.succ_ne_zero N h'.2.symm)
  rw [h0, zero_add]
  refine tsum_congr fun x => ?_
  by_cases hL : Leaves h k q x.first
  · rw [if_pos hL, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun l => ?_
    have hc : (Cont h k q (x :: l) ∧ (x :: l).length = N + 1) ↔
        (Cont h k x.last l ∧ l.length = N) := by
      simp only [Cont, List.length_cons, hL, true_and, Nat.add_right_cancel_iff]
    by_cases h1 : Cont h k x.last l ∧ l.length = N
    · rw [if_pos (hc.2 h1), if_pos h1, turns_cons, wt]
      ring
    · rw [if_neg (fun h2 => h1 (hc.1 h2)), if_neg h1, mul_zero]
  · rw [if_neg hL]
    refine ENNReal.tsum_eq_zero.2 fun l => ?_
    rw [if_neg]
    rintro ⟨⟨h2, -⟩, -⟩
    exact hL h2

open Classical in
/-- The sum over the first returns to the reference turn, each with the probability `4⁻¹ ^ T` of its `T`
turns, of a quantity `F` read on them. -/
def wordSum (h k : Fin 5) (F : List Exc → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' l : List Exc, if IsReturnWord h k l then 4⁻¹ ^ turns l * F l else 0

theorem wordSum_eq (h k : Fin 5) (F : List Exc → ℝ≥0∞) :
    wordSum h k F = ∑' x : Exc, if x.first = h then
      wt x * contSum h k x.last (fun l => F (x :: l)) else 0 := by
  unfold wordSum contSum
  rw [tsum_list]
  have h0 : (if IsReturnWord h k [] then (4⁻¹ : ℝ≥0∞) ^ turns [] * F [] else 0) = 0 :=
    if_neg (fun h' => h')
  rw [h0, zero_add]
  refine tsum_congr fun x => ?_
  by_cases hx : x.first = h
  · rw [if_pos hx, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun l => ?_
    have hc : IsReturnWord h k (x :: l) ↔ Cont h k x.last l := by
      simp only [IsReturnWord, hx, true_and]
    by_cases h1 : Cont h k x.last l
    · rw [if_pos (hc.2 h1), if_pos h1, turns_cons, wt]
      ring
    · rw [if_neg (fun h2 => h1 (hc.1 h2)), if_neg h1, mul_zero]
  · rw [if_neg hx]
    refine ENNReal.tsum_eq_zero.2 fun l => ?_
    rw [if_neg]
    rintro ⟨h2, -⟩
    exact hx h2

/-! ## The chain of the arrivals at the origin -/

/-- `121` times the probability that an excursion that leaves along `p` arrives along `q`. -/
def retN (p q : Fin 5) : ℕ := if p = q then 21 else 25

theorem returnProb_eq_retN (p q : Fin 5) : returnProb p q = (retN p q : ℝ) / 121 := by
  rw [returnProb_eq, retN]
  split_ifs <;> norm_num

/-- `484` times the probability that an arrival at the origin along `q` is followed, without the closing
turn, by an excursion that arrives along `q'`. -/
def chainN (h k q q' : Fin 5) : ℕ := ∑ p : Fin 5, if Leaves h k q p then retN p q' else 0

theorem chainN_row : ∀ h k q : Fin 5, h ≠ k →
    ∑ q', chainN h k q q' = if q = k then 363 else 484 := by
  decide +kernel

theorem chainN_col : ∀ h k q' : Fin 5, h ≠ k →
    ∑ q, chainN h k q q' + retN h q' = 484 := by
  decide +kernel

/-- A positive vector that the chain contracts. -/
def boundN (k q : Fin 5) : ℕ := if q = k then 9 else 10

theorem chainN_bound : ∀ h k q : Fin 5, h ≠ k →
    400 * ∑ q', chainN h k q q' * boundN k q' ≤ 484 * 393 * boundN k q := by
  decide +kernel

/-- The chain as a matrix of probabilities. -/
def chainR (h k q q' : Fin 5) : ℝ := (chainN h k q q' : ℝ) / 484

theorem chainR_eq (h k q q' : Fin 5) :
    chainR h k q q' = ∑ p : Fin 5, if Leaves h k q p then returnProb p q' / 4 else 0 := by
  rw [chainR, chainN, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs
  · rw [returnProb_eq_retN]
    ring
  · simp

theorem chainR_nonneg (h k q q' : Fin 5) : 0 ≤ chainR h k q q' := by
  unfold chainR
  positivity

/-- The chain on vectors of the arrival lines. -/
def chainOp (h k : Fin 5) (v : Fin 5 → ℝ) (q : Fin 5) : ℝ := ∑ q', chainR h k q q' * v q'

/-- The same on vectors of extended nonnegative numbers. -/
def chainE (h k : Fin 5) (v : Fin 5 → ℝ≥0∞) (q : Fin 5) : ℝ≥0∞ :=
  ∑ q', ENNReal.ofReal (chainR h k q q') * v q'

/-- One excursion after an arrival along `q`, without the closing turn: the chain. -/
theorem tsum_leaves (h k q : Fin 5) (v : Fin 5 → ℝ≥0∞) :
    ∑' x : Exc, (if Leaves h k q x.first then 4⁻¹ * wt x * v x.last else 0) = chainE h k v q := by
  have e1 := tsum_lines_wt (fun p q' => (if Leaves h k q p then (4⁻¹ : ℝ≥0∞) else 0) * v q')
  have e2 : ∑' x : Exc, (if Leaves h k q x.first then 4⁻¹ * wt x * v x.last else 0) =
      ∑' x : Exc, (if Leaves h k q x.first then (4⁻¹ : ℝ≥0∞) else 0) * v x.last * wt x := by
    refine tsum_congr fun x => ?_
    split_ifs <;> ring
  rw [e2, e1, Finset.sum_comm]
  unfold chainE
  refine Finset.sum_congr rfl fun q' _ => ?_
  rw [chainR_eq, ENNReal.ofReal_sum_of_nonneg ?_, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hL : Leaves h k q p
    · simp only [hL, if_true]
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (returnProb_nonneg' p q'),
        ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
      ring
    · simp only [hL, if_false, zero_mul, ENNReal.ofReal_zero]
  · intro p _
    split_ifs
    · exact div_nonneg (returnProb_nonneg' p q') (by norm_num)
    · exact le_refl 0

theorem chainE_ofReal (h k : Fin 5) (v : Fin 5 → ℝ) (hv : ∀ q, 0 ≤ v q) (q : Fin 5) :
    chainE h k (fun q => ENNReal.ofReal (v q)) q = ENNReal.ofReal (chainOp h k v q) := by
  unfold chainE chainOp
  rw [ENNReal.ofReal_sum_of_nonneg (fun q' _ => mul_nonneg (chainR_nonneg h k q q') (hv q'))]
  refine Finset.sum_congr rfl fun q' _ => ?_
  rw [ENNReal.ofReal_mul (chainR_nonneg h k q q')]

theorem chainOp_nonneg (h k : Fin 5) (v : Fin 5 → ℝ) (hv : ∀ q, 0 ≤ v q) (q : Fin 5) :
    0 ≤ chainOp h k v q :=
  Finset.sum_nonneg fun q' _ => mul_nonneg (chainR_nonneg h k q q') (hv q')

theorem iterate_chainOp_nonneg (h k : Fin 5) (n : ℕ) (v : Fin 5 → ℝ) (hv : ∀ q, 0 ≤ v q) (q : Fin 5) :
    0 ≤ (chainOp h k)^[n] v q := by
  induction n generalizing v with
  | zero => exact hv q
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (chainOp_nonneg h k v hv)

theorem iterate_chainE_ofReal (h k : Fin 5) (n : ℕ) (v : Fin 5 → ℝ) (hv : ∀ q, 0 ≤ v q) (q : Fin 5) :
    (chainE h k)^[n] (fun q => ENNReal.ofReal (v q)) q = ENNReal.ofReal ((chainOp h k)^[n] v q) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have e : chainE h k (fun q => ENNReal.ofReal (v q)) =
        fun q => ENNReal.ofReal (chainOp h k v q) := funext (chainE_ofReal h k v hv)
    rw [e, ih _ (chainOp_nonneg h k v hv)]

/-- **The continuations close with probability one**: the series of the chain started at the closing
departure sums to one from every arrival line. -/
theorem hasSum_chain_closing (h k : Fin 5) (hk : h ≠ k) (q : Fin 5) :
    HasSum (fun N : ℕ => (chainOp h k)^[N] (fun q' => if q' = k then 4⁻¹ else 0) q) 1 := by
  set T : (Fin 5 → ℝ) → Fin 5 → ℝ := fun v q => 4 * chainOp h k v q with hT
  have hadd : ∀ u w i, T (u + w) i = T u i + T w i := by
    intro u w i
    simp only [hT, chainOp, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hsmul : ∀ (a : ℝ) u i, T (a • u) i = a * T u i := by
    intro a u i
    simp only [hT, chainOp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hmono : ∀ u w, (∀ i, u i ≤ w i) → ∀ i, T u i ≤ T w i := by
    intro u w huw i
    simp only [hT, chainOp]
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (huw j) (chainR_nonneg h k i j)
    linarith
  have hrow : ∀ i, ∑ j, chainR h k i j = if i = k then 3 / 4 else 1 := by
    intro i
    have h1 := chainN_row h k i hk
    simp only [chainR, ← Finset.sum_div]
    rw [← Nat.cast_sum, h1]
    split_ifs <;> norm_num
  have hx : ∀ i, 4 * (1 : ℝ) = (if i = k then 1 else 0) + T (fun _ => 1) i := by
    intro i
    simp only [hT, chainOp, mul_one]
    rw [hrow i]
    split_ifs <;> norm_num
  have hy : ∀ i, T (fun j => (boundN k j : ℝ)) i ≤ 393 / 100 * (boundN k i : ℝ) := by
    intro i
    have h1 := chainN_bound h k i hk
    have h2 : (400 : ℝ) * ∑ j, (chainN h k i j : ℝ) * (boundN k j : ℝ) ≤
        484 * 393 * (boundN k i : ℝ) := by exact_mod_cast h1
    simp only [hT, chainOp, chainR]
    have e : (4 : ℝ) * ∑ j, (chainN h k i j : ℝ) / 484 * (boundN k j : ℝ) =
        (400 * ∑ j, (chainN h k i j : ℝ) * (boundN k j : ℝ)) / (100 * 484) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e, div_le_iff₀ (by norm_num)]
    linarith
  have hbpos : ∀ j, (9 : ℝ) ≤ (boundN k j : ℝ) := by
    intro j
    unfold boundN
    split_ifs <;> norm_num
  have hxM : ∀ i, |(fun _ : Fin 5 => (1 : ℝ)) i| ≤ 1 * (boundN k i : ℝ) := by
    intro i
    have := hbpos i
    simp only [abs_one, one_mul]
    linarith
  have hσM : ∀ i, |(if i = k then (1 : ℝ) else 0)| ≤ 1 * (boundN k i : ℝ) := by
    intro i
    have := hbpos i
    have h01 : |(if i = k then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
    linarith
  have key := hasSum_of_fixed_point T hadd hsmul hmono (fun v => v q) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ h => h q) (fun i => if i = k then 1 else 0) (fun _ => 1)
    (fun j => (boundN k j : ℝ)) (393 / 100) 1 (by norm_num) (by norm_num) (by norm_num)
    hx hy hxM hσM
  -- the terms of the series are those of the chain
  have hiter : ∀ (n : ℕ) (v : Fin 5 → ℝ), T^[n] v = (4 : ℝ) ^ n • (chainOp h k)^[n] v := by
    intro n
    induction n with
    | zero => intro v; simp
    | succ n ih =>
      intro v
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      funext i
      simp only [hT, chainOp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, pow_succ]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
  have hlin : ∀ (n : ℕ) (v : Fin 5 → ℝ) (c : ℝ), (chainOp h k)^[n] (c • v) = c • (chainOp h k)^[n] v := by
    intro n
    induction n with
    | zero => intro v c; rfl
    | succ n ih =>
      intro v c
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      have e : chainOp h k (c • v) = c • chainOp h k v := by
        funext i
        simp only [chainOp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [e, ih]
  have hfun : (fun N : ℕ => (chainOp h k)^[N] (fun q' => if q' = k then (4⁻¹ : ℝ) else 0) q) =
      fun n : ℕ => (T^[n] (fun i => if i = k then (1 : ℝ) else 0)) q / 4 ^ (n + 1) := by
    funext n
    have e : (fun q' : Fin 5 => if q' = k then (4⁻¹ : ℝ) else 0) =
        (4⁻¹ : ℝ) • (fun i : Fin 5 => if i = k then (1 : ℝ) else 0) := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      split_ifs <;> norm_num
    rw [e, hlin, hiter]
    simp only [Pi.smul_apply, smul_eq_mul]
    have h4 : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    rw [pow_succ, mul_div_mul_left _ _ h4]
    ring
  rw [hfun]
  exact key

theorem chainStart_nonneg (k : Fin 5) (i : Fin 5) :
    0 ≤ (fun q' : Fin 5 => if q' = k then (4⁻¹ : ℝ) else 0) i := by
  show 0 ≤ (if i = k then (4⁻¹ : ℝ) else 0)
  split_ifs <;> norm_num

/-- The probability of the continuations of `N` excursions: the chain started at the closing. -/
theorem contSumN_one (h k : Fin 5) (N : ℕ) (q : Fin 5) : contSumN h k q N (fun _ => 1) =
    ENNReal.ofReal ((chainOp h k)^[N] (fun q' => if q' = k then (4⁻¹ : ℝ) else 0) q) := by
  induction N generalizing q with
  | zero =>
    rw [contSumN_zero, Function.iterate_zero, id_eq]
    show (if q = k then (4⁻¹ : ℝ≥0∞) * 1 else 0) =
      ENNReal.ofReal (if q = k then (4⁻¹ : ℝ) else 0)
    split_ifs
    · rw [mul_one, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    · simp
  | succ N ih =>
    rw [contSumN_succ]
    simp only [ih]
    rw [tsum_leaves h k q (fun q' => ENNReal.ofReal
      ((chainOp h k)^[N] (fun q' => if q' = k then (4⁻¹ : ℝ) else 0) q')),
      Function.iterate_succ_apply']
    exact chainE_ofReal h k _ (iterate_chainOp_nonneg h k N _ (chainStart_nonneg k)) q

/-- The probability of the continuations after an arrival along `q` is one. -/
theorem contSum_one (h k : Fin 5) (hk : h ≠ k) (q : Fin 5) :
    contSum h k q (fun _ => 1) = 1 := by
  rw [contSum_eq_tsum]
  simp only [contSumN_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun N => iterate_chainOp_nonneg h k N _
    (chainStart_nonneg k) q) (hasSum_chain_closing h k hk q).summable,
    (hasSum_chain_closing h k hk q).tsum_eq, ENNReal.ofReal_one]

/-- **A first return to the reference turn is certain**: the probabilities `4⁻¹ ^ T` of the first
returns sum to one. -/
theorem wordSum_one (h k : Fin 5) (hk : h ≠ k) : wordSum h k (fun _ => 1) = 1 := by
  rw [wordSum_eq]
  simp only [contSum_one h k hk, mul_one]
  rw [← tsum_first_wt h]
  refine tsum_congr fun x => ?_
  split_ifs <;> simp

/-! ## Quantities read additively along a first return -/

theorem contSumN_add (h k q : Fin 5) (N : ℕ) (F G : List Exc → ℝ≥0∞) :
    contSumN h k q N (fun l => F l + G l) = contSumN h k q N F + contSumN h k q N G := by
  unfold contSumN
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun l => ?_
  split_ifs
  · ring
  · simp

theorem contSumN_const (h k q : Fin 5) (N : ℕ) (c : ℝ≥0∞) :
    contSumN h k q N (fun _ => c) = c * contSumN h k q N (fun _ => 1) := by
  unfold contSumN
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun l => ?_
  split_ifs
  · ring
  · simp

theorem contSum_add (h k q : Fin 5) (F G : List Exc → ℝ≥0∞) :
    contSum h k q (fun l => F l + G l) = contSum h k q F + contSum h k q G := by
  unfold contSum
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun l => ?_
  split_ifs
  · ring
  · simp

theorem contSum_const (h k q : Fin 5) (c : ℝ≥0∞) :
    contSum h k q (fun _ => c) = c * contSum h k q (fun _ => 1) := by
  unfold contSum
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun l => ?_
  split_ifs
  · ring
  · simp

/-- A quantity read additively on the continuation after an arrival along `q`: `inc q x` on an
excursion `x` that follows the arrival along `q`, and `incEnd q` on the closing departure that follows
an arrival along `q`. -/
def addRead (inc : Fin 5 → Exc → ℝ≥0∞) (incEnd : Fin 5 → ℝ≥0∞) : Fin 5 → List Exc → ℝ≥0∞
  | q, [] => incEnd q
  | q, x :: l => inc q x + addRead inc incEnd x.last l

/-- The same on a first return to the reference turn, read by `inc₁` on its first excursion. -/
def wordRead (inc₁ : Exc → ℝ≥0∞) (inc : Fin 5 → Exc → ℝ≥0∞) (incEnd : Fin 5 → ℝ≥0∞) :
    List Exc → ℝ≥0∞
  | [] => 0
  | x :: l => inc₁ x + addRead inc incEnd x.last l

/-- One excursion read by `inc` after an arrival along `q`, followed by a quantity of its arrival line. -/
def incOp (h k : Fin 5) (inc : Fin 5 → Exc → ℝ≥0∞) (v : Fin 5 → ℝ≥0∞) (q : Fin 5) : ℝ≥0∞ :=
  ∑' x : Exc, if Leaves h k q x.first then 4⁻¹ * wt x * (inc q x * v x.last) else 0

/-- The closing departure read by `incEnd`. -/
def endVec (k : Fin 5) (incEnd : Fin 5 → ℝ≥0∞) (q : Fin 5) : ℝ≥0∞ :=
  if q = k then 4⁻¹ * incEnd q else 0

/-- The probability of the continuations of `N` excursions, as a vector of the arrival lines. -/
def sVec (h k : Fin 5) (N : ℕ) (q : Fin 5) : ℝ≥0∞ := contSumN h k q N (fun _ => 1)

theorem chainE_add_sum (h k : Fin 5) (a : Fin 5 → ℝ≥0∞) (b : ℕ → Fin 5 → ℝ≥0∞) (s : Finset ℕ)
    (q : Fin 5) :
    chainE h k (fun q' => a q' + ∑ j ∈ s, b j q') q = chainE h k a q + ∑ j ∈ s, chainE h k (b j) q := by
  unfold chainE
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_comm

theorem iterate_chainE_add (h k : Fin 5) (i : ℕ) (a b : Fin 5 → ℝ≥0∞) (q : Fin 5) :
    (chainE h k)^[i] (fun q' => a q' + b q') q = (chainE h k)^[i] a q + (chainE h k)^[i] b q := by
  induction i generalizing q with
  | zero => rfl
  | succ i ih =>
    simp only [Function.iterate_succ_apply']
    have e : (fun q' => (chainE h k)^[i] (fun q' => a q' + b q') q') =
        fun q' => (chainE h k)^[i] a q' + ∑ j ∈ ({0} : Finset ℕ), (fun _ => (chainE h k)^[i] b) j q' := by
      funext q'
      rw [ih q', Finset.sum_singleton]
    rw [show (chainE h k)^[i] (fun q' => a q' + b q') = fun q' => (chainE h k)^[i] (fun q' => a q' + b q') q'
      from rfl, e, chainE_add_sum, Finset.sum_singleton]

theorem tsum_nat_succ (f : ℕ → ℝ≥0∞) : ∑' n, f n = f 0 + ∑' n, f (n + 1) := by
  rw [ENNReal.tsum_eq_add_tsum_ite 0]
  congr 1
  rw [← (add_left_injective 1 : Function.Injective fun n : ℕ => n + 1).tsum_eq]
  · refine tsum_congr fun n => ?_
    rw [if_neg (Nat.succ_ne_zero n)]
  · intro m hm
    rcases m with _ | m
    · exact absurd (if_pos rfl) hm
    · exact ⟨m, rfl⟩

/-- A double series summed along the antidiagonals. -/
theorem tsum_range_antidiag (f : ℕ → ℕ → ℝ≥0∞) :
    ∑' N, ∑ j ∈ Finset.range N, f (N - 1 - j) j = ∑' i, ∑' j, f i j := by
  have h1 : ∀ N, ∑ j ∈ Finset.range N, f (N - 1 - j) j =
      ∑' j, if j < N then f (N - 1 - j) j else 0 := by
    intro N
    rw [tsum_eq_sum (s := Finset.range N)]
    · exact Finset.sum_congr rfl fun j hj => (if_pos (Finset.mem_range.1 hj)).symm
    · intro j hj
      exact if_neg (fun h' => hj (Finset.mem_range.2 h'))
  have h3 : ∀ j, ∑' N, (if j < N then f (N - 1 - j) j else 0) = ∑' i, f i j := by
    intro j
    rw [← (add_left_injective (j + 1) : Function.Injective fun i : ℕ => i + (j + 1)).tsum_eq]
    · refine tsum_congr fun i => ?_
      rw [if_pos (by omega)]
      congr 1
      omega
    · intro N hN
      by_cases hjN : j < N
      · exact ⟨N - (j + 1), by show N - (j + 1) + (j + 1) = N; omega⟩
      · exact absurd (if_neg hjN) hN
  simp only [h1]
  rw [ENNReal.tsum_comm]
  simp only [h3]
  exact ENNReal.tsum_comm

theorem tsum_chainE (h k : Fin 5) (v : ℕ → Fin 5 → ℝ≥0∞) (q : Fin 5) :
    ∑' j, chainE h k (v j) q = chainE h k (fun q' => ∑' j, v j q') q := by
  unfold chainE
  calc ∑' j, ∑ q', ENNReal.ofReal (chainR h k q q') * v j q'
      = ∑' j, ∑' q', ENNReal.ofReal (chainR h k q q') * v j q' := by
        congr 1
        funext j
        exact (tsum_fintype _).symm
    _ = ∑' q', ∑' j, ENNReal.ofReal (chainR h k q q') * v j q' := ENNReal.tsum_comm
    _ = ∑' q', ENNReal.ofReal (chainR h k q q') * ∑' j, v j q' := by
        congr 1
        funext q'
        exact ENNReal.tsum_mul_left
    _ = ∑ q', ENNReal.ofReal (chainR h k q q') * ∑' j, v j q' := tsum_fintype _

theorem tsum_iterate_chainE (h k : Fin 5) (i : ℕ) (v : ℕ → Fin 5 → ℝ≥0∞) (q : Fin 5) :
    ∑' j, (chainE h k)^[i] (v j) q = (chainE h k)^[i] (fun q' => ∑' j, v j q') q := by
  induction i generalizing q with
  | zero => rfl
  | succ i ih =>
    simp only [Function.iterate_succ_apply']
    rw [tsum_chainE h k (fun j => (chainE h k)^[i] (v j))]
    congr 1
    funext q'
    exact ih q'

theorem tsum_incOp (h k : Fin 5) (inc : Fin 5 → Exc → ℝ≥0∞) (v : ℕ → Fin 5 → ℝ≥0∞) (q : Fin 5) :
    ∑' j, incOp h k inc (v j) q = incOp h k inc (fun q' => ∑' j, v j q') q := by
  unfold incOp
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  split_ifs
  · rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  · simp

/-- The reading on the continuations of `N` excursions. -/
theorem contSumN_addRead (h k : Fin 5) (inc : Fin 5 → Exc → ℝ≥0∞) (incEnd : Fin 5 → ℝ≥0∞)
    (N : ℕ) (q : Fin 5) :
    contSumN h k q N (addRead inc incEnd q) =
      (chainE h k)^[N] (endVec k incEnd) q +
        ∑ j ∈ Finset.range N, (chainE h k)^[N - 1 - j] (incOp h k inc (sVec h k j)) q := by
  induction N generalizing q with
  | zero =>
    rw [contSumN_zero, Finset.sum_range_zero, add_zero, Function.iterate_zero, id_eq]
    rfl
  | succ N ih =>
    rw [contSumN_succ]
    set V : Fin 5 → ℝ≥0∞ := fun q' => (chainE h k)^[N] (endVec k incEnd) q' +
      ∑ j ∈ Finset.range N, (chainE h k)^[N - 1 - j] (incOp h k inc (sVec h k j)) q' with hV
    have e2 : ∀ x : Exc, (if Leaves h k q x.first then
        4⁻¹ * wt x * contSumN h k x.last N (fun l => addRead inc incEnd q (x :: l)) else 0) =
        (if Leaves h k q x.first then 4⁻¹ * wt x * (inc q x * sVec h k N x.last) else 0) +
        (if Leaves h k q x.first then 4⁻¹ * wt x * V x.last else 0) := by
      intro x
      have e1 : contSumN h k x.last N (fun l => addRead inc incEnd q (x :: l)) =
          inc q x * sVec h k N x.last + V x.last := by
        show contSumN h k x.last N (fun l => inc q x + addRead inc incEnd x.last l) = _
        rw [contSumN_add, contSumN_const, ih]
        rfl
      rw [e1]
      split_ifs
      · ring
      · simp
    rw [tsum_congr e2, ENNReal.tsum_add, tsum_leaves h k q V]
    have e3 : (∑' x : Exc, if Leaves h k q x.first then
        4⁻¹ * wt x * (inc q x * sVec h k N x.last) else 0) = incOp h k inc (sVec h k N) q := rfl
    rw [e3, hV, chainE_add_sum, Finset.sum_range_succ, Function.iterate_succ_apply']
    have e4 : ∀ j ∈ Finset.range N,
        chainE h k ((chainE h k)^[N - 1 - j] (incOp h k inc (sVec h k j))) q =
        (chainE h k)^[N + 1 - 1 - j] (incOp h k inc (sVec h k j)) q := by
      intro j hj
      have hj' := Finset.mem_range.1 hj
      rw [show N + 1 - 1 - j = (N - 1 - j) + 1 by omega, Function.iterate_succ_apply']
    rw [Finset.sum_congr rfl e4, show N + 1 - 1 - N = 0 by omega, Function.iterate_zero, id_eq]
    ring

/-- **The reading on the continuations**: the chain summed from the closing and from one excursion. -/
theorem contSum_addRead (h k : Fin 5) (hk : h ≠ k) (inc : Fin 5 → Exc → ℝ≥0∞)
    (incEnd : Fin 5 → ℝ≥0∞) (q : Fin 5) :
    contSum h k q (addRead inc incEnd q) =
      ∑' i, (chainE h k)^[i] (fun q' => endVec k incEnd q' + incOp h k inc (fun _ => 1) q') q := by
  rw [contSum_eq_tsum]
  simp only [contSumN_addRead]
  rw [ENNReal.tsum_add,
    tsum_range_antidiag (fun i j => (chainE h k)^[i] (incOp h k inc (sVec h k j)) q)]
  have e' : (fun q'' => ∑' j, sVec h k j q'') = fun _ => (1 : ℝ≥0∞) := by
    funext q''
    show ∑' j, contSumN h k q'' j (fun _ => 1) = 1
    rw [← contSum_eq_tsum, contSum_one h k hk]
  have e : (fun q' => ∑' j, incOp h k inc (sVec h k j) q') = incOp h k inc (fun _ => 1) := by
    funext q'
    rw [tsum_incOp, e']
  have e1 : ∀ i, ∑' j, (chainE h k)^[i] (incOp h k inc (sVec h k j)) q =
      (chainE h k)^[i] (incOp h k inc (fun _ => 1)) q := by
    intro i
    rw [tsum_iterate_chainE h k i (fun j => incOp h k inc (sVec h k j)), e]
  simp only [e1]
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun i => ?_
  rw [iterate_chainE_add]

/-- The chain read backwards, on a vector of the arrival lines. -/
def chainET (h k : Fin 5) (w : Fin 5 → ℝ≥0∞) (q : Fin 5) : ℝ≥0∞ :=
  ∑ q', w q' * ENNReal.ofReal (chainR h k q' q)

theorem sum_mul_iterate_chainE (h k : Fin 5) (i : ℕ) (w g : Fin 5 → ℝ≥0∞) :
    ∑ q, w q * (chainE h k)^[i] g q = ∑ q, (chainET h k)^[i] w q * g q := by
  induction i generalizing w with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ← ih (chainET h k w)]
    generalize (chainE h k)^[i] g = G
    unfold chainE chainET
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring

/-- The chain read backwards on real vectors. -/
def chainETR (h k : Fin 5) (w : Fin 5 → ℝ) (q : Fin 5) : ℝ := ∑ q', w q' * chainR h k q' q

theorem chainET_ofReal (h k : Fin 5) (w : Fin 5 → ℝ) (hw : ∀ q, 0 ≤ w q) (q : Fin 5) :
    chainET h k (fun q => ENNReal.ofReal (w q)) q = ENNReal.ofReal (chainETR h k w q) := by
  unfold chainET chainETR
  rw [ENNReal.ofReal_sum_of_nonneg (fun q' _ => mul_nonneg (hw q') (chainR_nonneg h k q' q))]
  refine Finset.sum_congr rfl fun q' _ => ?_
  rw [ENNReal.ofReal_mul (hw q')]

theorem chainETR_nonneg (h k : Fin 5) (w : Fin 5 → ℝ) (hw : ∀ q, 0 ≤ w q) (q : Fin 5) :
    0 ≤ chainETR h k w q :=
  Finset.sum_nonneg fun q' _ => mul_nonneg (hw q') (chainR_nonneg h k q' q)

theorem iterate_chainETR_nonneg (h k : Fin 5) (n : ℕ) (w : Fin 5 → ℝ) (hw : ∀ q, 0 ≤ w q)
    (q : Fin 5) : 0 ≤ (chainETR h k)^[n] w q := by
  induction n generalizing w with
  | zero => exact hw q
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (chainETR_nonneg h k w hw)

theorem iterate_chainET_ofReal (h k : Fin 5) (n : ℕ) (w : Fin 5 → ℝ) (hw : ∀ q, 0 ≤ w q)
    (q : Fin 5) :
    (chainET h k)^[n] (fun q => ENNReal.ofReal (w q)) q = ENNReal.ofReal ((chainETR h k)^[n] w q) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have e : chainET h k (fun q => ENNReal.ofReal (w q)) =
        fun q => ENNReal.ofReal (chainETR h k w q) := funext (chainET_ofReal h k w hw)
    rw [e, ih _ (chainETR_nonneg h k w hw)]

/-- **Every arrival line at the origin is met four times, on average, in a first return to the reference
turn**: the chain read backwards from the first arrival sums to four. -/
theorem hasSum_arrivals (h k : Fin 5) (hk : h ≠ k) (q : Fin 5) :
    HasSum (fun n : ℕ => (chainETR h k)^[n] (fun q' => returnProb h q') q) 4 := by
  set T : (Fin 5 → ℝ) → Fin 5 → ℝ := fun v q => 4 * chainETR h k v q with hT
  have hadd : ∀ u w i, T (u + w) i = T u i + T w i := by
    intro u w i
    simp only [hT, chainETR, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  have hsmul : ∀ (a : ℝ) u i, T (a • u) i = a * T u i := by
    intro a u i
    simp only [hT, chainETR, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hmono : ∀ u w, (∀ i, u i ≤ w i) → ∀ i, T u i ≤ T w i := by
    intro u w huw i
    simp only [hT, chainETR]
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_right (huw j) (chainR_nonneg h k j i)
    linarith
  have hcol : ∀ i, ∑ j, chainR h k j i = 1 - returnProb h i / 4 := by
    intro i
    have h1 := chainN_col h k i hk
    have h2 : ∑ j, (chainN h k j i : ℝ) = 484 - retN h i := by
      have : (∑ j, (chainN h k j i : ℝ)) + (retN h i : ℝ) = 484 := by exact_mod_cast h1
      linarith
    simp only [chainR, ← Finset.sum_div]
    rw [h2, returnProb_eq_retN]
    ring
  have hx : ∀ i, 4 * (1 : ℝ) = returnProb h i + T (fun _ => 1) i := by
    intro i
    simp only [hT, chainETR, one_mul]
    rw [hcol i]
    ring
  have hret : ∀ i, 21 / 121 ≤ returnProb h i := by
    intro i
    rw [returnProb_eq_retN, retN]
    split_ifs <;> norm_num
  have hret' : ∀ i, returnProb h i ≤ 1 := by
    intro i
    rw [returnProb_eq_retN, retN]
    split_ifs <;> norm_num
  have hy : ∀ i, T (fun _ => 1) i ≤ (4 - 21 / 121) * 1 := by
    intro i
    have := hx i
    have := hret i
    linarith
  have hxM : ∀ i, |(fun _ : Fin 5 => (1 : ℝ)) i| ≤ 1 * (fun _ : Fin 5 => (1 : ℝ)) i := by
    intro i
    simp
  have hσM : ∀ i, |returnProb h i| ≤ 1 * (fun _ : Fin 5 => (1 : ℝ)) i := by
    intro i
    rw [abs_of_nonneg (returnProb_nonneg' h i)]
    simpa using hret' i
  have key := hasSum_of_fixed_point T hadd hsmul hmono (fun v => v q) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ h => h q) (fun i => returnProb h i) (fun _ => 1) (fun _ => 1)
    (4 - 21 / 121) 1 (by norm_num) (by norm_num) (by norm_num) hx hy hxM hσM
  have hiter : ∀ (n : ℕ) (v : Fin 5 → ℝ), T^[n] v = (4 : ℝ) ^ n • (chainETR h k)^[n] v := by
    intro n
    induction n with
    | zero => intro v; simp
    | succ n ih =>
      intro v
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      funext i
      simp only [hT, chainETR, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, pow_succ]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
  have hfun : (fun n : ℕ => (chainETR h k)^[n] (fun q' => returnProb h q') q) =
      fun n : ℕ => 4 * ((T^[n] (fun i => returnProb h i)) q / 4 ^ (n + 1)) := by
    funext n
    rw [hiter]
    simp only [Pi.smul_apply, smul_eq_mul]
    have h4 : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    rw [pow_succ, mul_div_mul_left _ _ h4]
    ring
  rw [hfun]
  have := key.mul_left 4
  simpa using this

theorem tsum_iterate_chainET (h k : Fin 5) (hk : h ≠ k) (q : Fin 5) :
    ∑' i, (chainET h k)^[i] (fun q' => ENNReal.ofReal (returnProb h q')) q = 4 := by
  simp only [iterate_chainET_ofReal h k _ _ (returnProb_nonneg' h)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => iterate_chainETR_nonneg h k n _
    (returnProb_nonneg' h) q) (hasSum_arrivals h k hk q).summable,
    (hasSum_arrivals h k hk q).tsum_eq]
  norm_num

theorem tsum_sum_comm' (F : ℕ → Fin 5 → ℝ≥0∞) : ∑' i, ∑ q, F i q = ∑ q, ∑' i, F i q := by
  have e : ∑ q, ∑' i, F i q = ∑' q, ∑' i, F i q := (tsum_fintype _).symm
  rw [e, ← ENNReal.tsum_comm]
  exact tsum_congr fun i => (tsum_fintype _).symm

/-- The arrivals at the origin: each line four times, on average. -/
theorem arrivals_sum (h k : Fin 5) (hk : h ≠ k) (g : Fin 5 → ℝ≥0∞) :
    ∑ q', (∑' i, (chainE h k)^[i] g q') * ENNReal.ofReal (returnProb h q') = 4 * ∑ q, g q := by
  calc ∑ q', (∑' i, (chainE h k)^[i] g q') * ENNReal.ofReal (returnProb h q')
      = ∑ q', ∑' i, ENNReal.ofReal (returnProb h q') * (chainE h k)^[i] g q' := by
        refine Finset.sum_congr rfl fun q' _ => ?_
        rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun i => mul_comm _ _
    _ = ∑' i, ∑ q', ENNReal.ofReal (returnProb h q') * (chainE h k)^[i] g q' :=
        (tsum_sum_comm' _).symm
    _ = ∑' i, ∑ q, (chainET h k)^[i] (fun q' => ENNReal.ofReal (returnProb h q')) q * g q :=
        tsum_congr fun i => sum_mul_iterate_chainE h k i _ g
    _ = ∑ q, ∑' i, (chainET h k)^[i] (fun q' => ENNReal.ofReal (returnProb h q')) q * g q :=
        tsum_sum_comm' _
    _ = ∑ q, (∑' i, (chainET h k)^[i] (fun q' => ENNReal.ofReal (returnProb h q')) q) * g q :=
        Finset.sum_congr rfl fun q _ => ENNReal.tsum_mul_right
    _ = ∑ q, 4 * g q := by simp only [tsum_iterate_chainET h k hk]
    _ = 4 * ∑ q, g q := (Finset.mul_sum _ _ _).symm

/-- **A quantity read additively along a first return**: its mean is its mean on the first excursion,
and four times its mean on one excursion or one closing after each arrival line. -/
theorem wordSum_wordRead (h k : Fin 5) (hk : h ≠ k) (inc₁ : Exc → ℝ≥0∞)
    (inc : Fin 5 → Exc → ℝ≥0∞) (incEnd : Fin 5 → ℝ≥0∞) :
    wordSum h k (wordRead inc₁ inc incEnd) =
      ∑' x : Exc, (if x.first = h then 1 else 0) * wt x * inc₁ x +
        4 * ∑ q, (endVec k incEnd q + incOp h k inc (fun _ => 1) q) := by
  rw [wordSum_eq]
  have e1 : ∀ x : Exc, (if x.first = h then
      wt x * contSum h k x.last (fun l => wordRead inc₁ inc incEnd (x :: l)) else 0) =
      (if x.first = h then 1 else 0) * wt x * inc₁ x +
        ((if x.first = h then 1 else 0) * contSum h k x.last (addRead inc incEnd x.last)) * wt x := by
    intro x
    have e : contSum h k x.last (fun l => wordRead inc₁ inc incEnd (x :: l)) =
        inc₁ x + contSum h k x.last (addRead inc incEnd x.last) := by
      show contSum h k x.last (fun l => inc₁ x + addRead inc incEnd x.last l) = _
      rw [contSum_add, contSum_const, contSum_one h k hk, mul_one]
    rw [e]
    split_ifs
    · ring
    · simp
  rw [tsum_congr e1, ENNReal.tsum_add]
  congr 1
  rw [tsum_lines_wt (fun p q' => (if p = h then 1 else 0) * contSum h k q' (addRead inc incEnd q')),
    Finset.sum_eq_single h (fun b _ hb => by simp [hb]) (by simp)]
  simp only [eq_self_iff_true, if_true, one_mul]
  simp only [contSum_addRead h k hk]
  exact arrivals_sum h k hk (fun q => endVec k incEnd q + incOp h k inc (fun _ => 1) q)

/-! ## The turns of an excursion away from the origin -/

/-- After the arrival `y`, the line `s` can be taken without arriving at the origin. -/
def Ok (y : Flag) (s : Fin 5) : Prop := s ≠ y.2 ∧ step y.1 s ≠ vEmpty

instance (y : Flag) (s : Fin 5) : Decidable (Ok y s) := by
  unfold Ok
  infer_instance

/-- The arrivals from which the line `q` leads into the origin. -/
def Pre (q : Fin 5) (x : Flag) : Prop := x.1 = step vEmpty q ∧ x.2 ≠ q

instance (q : Fin 5) (x : Flag) : Decidable (Pre q x) := by
  unfold Pre
  infer_instance

/-- The number of times the path from the arrival `y` along the lines `w` takes the turn `τ`. -/
def cntPath (τ : Turn) : Flag → List (Fin 5) → ℕ
  | _, [] => 0
  | y, s :: w => (if y = τ.1.1 ∧ s = τ.1.2 then 1 else 0) + cntPath τ (step y.1 s, s) w

theorem cntPath_cons (τ : Turn) (y : Flag) (s : Fin 5) (w : List (Fin 5)) :
    cntPath τ y (s :: w) = (if y = τ.1.1 ∧ s = τ.1.2 then 1 else 0) + cntPath τ (step y.1 s, s) w :=
  rfl

theorem cntPath_append_single (τ : Turn) (y : Flag) (w : List (Fin 5)) (q : Fin 5) :
    cntPath τ y (w ++ [q]) =
      cntPath τ y w + (if final step y w = τ.1.1 ∧ q = τ.1.2 then 1 else 0) := by
  induction w generalizing y with
  | nil =>
    show (if y = τ.1.1 ∧ q = τ.1.2 then 1 else 0) + 0 = 0 + (if y = τ.1.1 ∧ q = τ.1.2 then 1 else 0)
    ring
  | cons s w ih =>
    rw [List.cons_append, cntPath_cons, cntPath_cons, ih]
    show _ = _ + _ + (if final step (step y.1 s, s) w = τ.1.1 ∧ q = τ.1.2 then 1 else 0)
    ring

/-- The number of times an excursion takes the turn `τ` (away from the origin). -/
def countIn (τ : Turn) (x : Exc) : ℕ :=
  cntPath τ (step vEmpty x.first, x.first) (x.mid ++ [x.last])

/-- A path from the arrival `x0` along the lines `w` that avoids the origin and ends at the arrival
`x`. -/
def IsPath (x0 x : Flag) (w : List (Fin 5)) : Prop :=
  NoRepeat (x0.2 :: w) ∧ Avoid step (fun S => S = vEmpty) x0.1 w ∧ final step x0 w = x

/-- The number of paths of `n` lines from `x0` to `x` that avoid the origin. -/
def pathCount (n : ℕ) (x0 x : Flag) : ℕ := ∑ w ∈ words n, if IsPath x0 x w then 1 else 0

/-- The number of times these paths take the turn `τ`. -/
def turnCount (τ : Turn) (n : ℕ) (x0 x : Flag) : ℕ :=
  ∑ w ∈ words n, if IsPath x0 x w then cntPath τ x0 w else 0

theorem isPath_cons (x0 x : Flag) (s : Fin 5) (w : List (Fin 5)) :
    IsPath x0 x (s :: w) ↔ Ok x0 s ∧ IsPath (step x0.1 s, s) x w := by
  show (NoRepeat (x0.2 :: s :: w) ∧ Avoid step (fun S => S = vEmpty) x0.1 (s :: w) ∧
      final step x0 (s :: w) = x) ↔
    ((s ≠ x0.2 ∧ step x0.1 s ≠ vEmpty) ∧ NoRepeat (s :: w) ∧
      Avoid step (fun S => S = vEmpty) (step x0.1 s) w ∧ final step (step x0.1 s, s) w = x)
  have e1 : NoRepeat (x0.2 :: s :: w) ↔ x0.2 ≠ s ∧ NoRepeat (s :: w) := Iff.rfl
  have e2 : Avoid step (fun S => S = vEmpty) x0.1 (s :: w) ↔
      ¬ step x0.1 s = vEmpty ∧ Avoid step (fun S => S = vEmpty) (step x0.1 s) w := Iff.rfl
  have e3 : final step x0 (s :: w) = final step (step x0.1 s, s) w := rfl
  rw [e1, e2, e3]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
    exact ⟨⟨Ne.symm h1, h3⟩, h2, h4, h5⟩
  · rintro ⟨⟨h1, h3⟩, h2, h4, h5⟩
    exact ⟨⟨Ne.symm h1, h2⟩, ⟨h3, h4⟩, h5⟩

theorem pathCount_zero (x0 x : Flag) : pathCount 0 x0 x = if x0 = x then 1 else 0 := by
  have hP : IsPath x0 x [] ↔ x0 = x := ⟨fun h => h.2.2, fun h => ⟨trivial, trivial, h⟩⟩
  unfold pathCount
  show (∑ w ∈ ({[]} : Finset (List (Fin 5))), if IsPath x0 x w then 1 else 0) = _
  rw [Finset.sum_singleton]
  by_cases h : x0 = x
  · rw [if_pos (hP.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hP.1 h')), if_neg h]

theorem pathCount_succ (n : ℕ) (x0 x : Flag) :
    pathCount (n + 1) x0 x = ∑ s : Fin 5, if Ok x0 s then pathCount n (step x0.1 s, s) x else 0 := by
  unfold pathCount
  rw [sum_words_succ]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [isPath_cons]
  by_cases hs : Ok x0 s
  · simp only [hs, true_and, if_true]
  · simp only [hs, false_and, if_false, Finset.sum_const_zero]

theorem turnCount_zero (τ : Turn) (x0 x : Flag) : turnCount τ 0 x0 x = 0 := by
  unfold turnCount
  show (∑ w ∈ ({[]} : Finset (List (Fin 5))), if IsPath x0 x w then cntPath τ x0 w else 0) = 0
  rw [Finset.sum_singleton]
  split_ifs <;> rfl

theorem turnCount_succ (τ : Turn) (n : ℕ) (x0 x : Flag) :
    turnCount τ (n + 1) x0 x = ∑ s : Fin 5, if Ok x0 s then
      ((if x0 = τ.1.1 ∧ s = τ.1.2 then pathCount n (step x0.1 s, s) x else 0) +
        turnCount τ n (step x0.1 s, s) x) else 0 := by
  unfold turnCount pathCount
  rw [sum_words_succ]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [isPath_cons, cntPath_cons]
  by_cases hs : Ok x0 s
  · simp only [hs, true_and, if_true]
    by_cases hQ : x0 = τ.1.1 ∧ s = τ.1.2
    · simp only [if_pos hQ]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs <;> simp
    · simp only [if_neg hQ, zero_add]
  · simp only [hs, false_and, if_false, Finset.sum_const_zero]

theorem turnCount_succ' (τ : Turn) (n : ℕ) (x0 x : Flag) :
    turnCount τ (n + 1) x0 x = (if x0 = τ.1.1 then 1 else 0) *
        ((if Ok τ.1.1 τ.1.2 then 1 else 0) * pathCount n τ.target x) +
      ∑ s : Fin 5, if Ok x0 s then turnCount τ n (step x0.1 s, s) x else 0 := by
  rw [turnCount_succ]
  have e : ∀ s : Fin 5, (if Ok x0 s then
      ((if x0 = τ.1.1 ∧ s = τ.1.2 then pathCount n (step x0.1 s, s) x else 0) +
        turnCount τ n (step x0.1 s, s) x) else 0) =
      (if s = τ.1.2 then (if x0 = τ.1.1 ∧ Ok x0 s then pathCount n (step x0.1 s, s) x else 0)
        else 0) + (if Ok x0 s then turnCount τ n (step x0.1 s, s) x else 0) := by
    intro s
    by_cases hq : s = τ.1.2
    · subst hq
      by_cases hx : x0 = τ.1.1
      · subst hx
        split_ifs <;> simp_all
      · simp [hx]
    · simp [hq]
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  congr 1
  by_cases hx : x0 = τ.1.1
  · subst hx
    simp only [true_and, if_true, one_mul]
    split_ifs <;> simp [Turn.target]
  · simp [hx]

/-- **The turns along the paths**: a turn is taken at the end of a path to its arrival, followed by a
path from the arrival it leads to. -/
theorem turnCount_eq (τ : Turn) (n : ℕ) (x0 x : Flag) :
    turnCount τ n x0 x = ∑ m ∈ Finset.range n, pathCount m x0 τ.1.1 *
      ((if Ok τ.1.1 τ.1.2 then 1 else 0) * pathCount (n - 1 - m) τ.target x) := by
  induction n generalizing x0 with
  | zero => rw [turnCount_zero, Finset.sum_range_zero]
  | succ n ih =>
    rw [turnCount_succ', Finset.sum_range_succ', pathCount_zero]
    simp only [ih]
    have e : ∀ s : Fin 5, (if Ok x0 s then ∑ m ∈ Finset.range n,
        pathCount m (step x0.1 s, s) τ.1.1 *
          ((if Ok τ.1.1 τ.1.2 then 1 else 0) * pathCount (n - 1 - m) τ.target x) else 0) =
        ∑ m ∈ Finset.range n, (if Ok x0 s then pathCount m (step x0.1 s, s) τ.1.1 else 0) *
          ((if Ok τ.1.1 τ.1.2 then 1 else 0) * pathCount (n - 1 - m) τ.target x) := by
      intro s
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_comm]
    have e2 : ∀ m ∈ Finset.range n, ∑ s : Fin 5,
        (if Ok x0 s then pathCount m (step x0.1 s, s) τ.1.1 else 0) *
          ((if Ok τ.1.1 τ.1.2 then 1 else 0) * pathCount (n - 1 - m) τ.target x) =
        pathCount (m + 1) x0 τ.1.1 *
          ((if Ok τ.1.1 τ.1.2 then 1 else 0) * pathCount (n + 1 - 1 - (m + 1)) τ.target x) := by
      intro m _
      rw [← Finset.sum_mul, ← pathCount_succ, show n + 1 - 1 - (m + 1) = n - 1 - m by omega]
    rw [Finset.sum_congr rfl e2, show n + 1 - 1 - 0 = n by omega]
    ring

/-- The generating function of the paths from `x0` to `x` that avoid the origin. -/
def pathGen (x0 x : Flag) : ℝ≥0∞ := ∑' n, (pathCount n x0 x : ℝ≥0∞) * 4⁻¹ ^ n

theorem tsum_turnCount (τ : Turn) (x0 x : Flag) :
    ∑' n, 4⁻¹ ^ (n + 1) * (turnCount τ n x0 x : ℝ≥0∞) =
      4⁻¹ ^ 2 * (if Ok τ.1.1 τ.1.2 then 1 else 0) * pathGen x0 τ.1.1 * pathGen τ.target x := by
  have e : ∀ n, 4⁻¹ ^ (n + 1) * (turnCount τ n x0 x : ℝ≥0∞) =
      ∑ m ∈ Finset.range n, (fun i j => 4⁻¹ ^ 2 * (if Ok τ.1.1 τ.1.2 then (1 : ℝ≥0∞) else 0) *
        ((pathCount j x0 τ.1.1 : ℝ≥0∞) * 4⁻¹ ^ j) * ((pathCount i τ.target x : ℝ≥0∞) * 4⁻¹ ^ i))
        (n - 1 - m) m := by
    intro n
    rw [turnCount_eq, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.1 hm
    have hn : (4⁻¹ : ℝ≥0∞) ^ (n + 1) = 4⁻¹ ^ 2 * 4⁻¹ ^ m * 4⁻¹ ^ (n - 1 - m) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [hn]
    simp only [Nat.cast_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    split_ifs <;> ring
  rw [tsum_congr e, tsum_range_antidiag (fun i j => 4⁻¹ ^ 2 *
    (if Ok τ.1.1 τ.1.2 then (1 : ℝ≥0∞) else 0) *
    ((pathCount j x0 τ.1.1 : ℝ≥0∞) * 4⁻¹ ^ j) * ((pathCount i τ.target x : ℝ≥0∞) * 4⁻¹ ^ i))]
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  unfold pathGen
  ring

theorem tsum_finsum_comm {ι : Type*} [Fintype ι] (F : ℕ → ι → ℝ≥0∞) :
    ∑' n, ∑ i, F n i = ∑ i, ∑' n, F n i := by
  have e : ∑ i, ∑' n, F n i = ∑' i, ∑' n, F n i := (tsum_fintype _).symm
  rw [e, ← ENNReal.tsum_comm]
  exact tsum_congr fun n => (tsum_fintype _).symm

/-- The first returns leave along `p` and take the paths that avoid the origin, then one line into it. -/
theorem sum_middles (p q : Fin 5) (n : ℕ) (F : List (Fin 5) → ℕ) :
    ∑ w ∈ middles p q n, F w =
      ∑ x : Flag, if Pre q x then
        ∑ w ∈ words n, (if IsPath (step vEmpty p, p) x w then F w else 0) else 0 := by
  have e1 : ∀ x : Flag, (if Pre q x then
      ∑ w ∈ words n, (if IsPath (step vEmpty p, p) x w then F w else 0) else 0) =
      ∑ w ∈ words n, (if Pre q x ∧ IsPath (step vEmpty p, p) x w then F w else 0) := by
    intro x
    by_cases hx : Pre q x
    · simp only [hx, true_and, if_true]
    · simp only [hx, false_and, if_false, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun x _ => e1 x, Finset.sum_comm, middles, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single (final step (step vEmpty p, p) w)]
  · have hiff : (Pre q (final step (step vEmpty p, p) w) ∧
        IsPath (step vEmpty p, p) (final step (step vEmpty p, p) w) w) ↔
        IsFirstReturn (p :: w ++ [q]) := by
      rw [isFirstReturn_iff]
      exact ⟨fun ⟨⟨h3, h4⟩, h1, h2, _⟩ => ⟨h1, h2, h3, h4⟩,
        fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h3, h4⟩, h1, h2, rfl⟩⟩
    by_cases hF : IsFirstReturn (p :: w ++ [q])
    · rw [if_pos hF, if_pos (hiff.2 hF)]
    · rw [if_neg hF, if_neg (fun h' => hF (hiff.1 h'))]
  · intro x _ hx
    rw [if_neg]
    rintro ⟨-, -, -, h'⟩
    exact hx h'.symm
  · intro h'
    exact absurd (Finset.mem_univ _) h'

/-- The probability that the walk from the arrival `z` arrives at the origin. -/
def retFrom (z : Flag) : ℝ≥0∞ :=
  ∑ q : Fin 5, ∑ x : Flag, if Pre q x then 4⁻¹ * pathGen z x else 0

theorem sum_cntPath_snoc (τ : Turn) (n : ℕ) (x0 x : Flag) (q : Fin 5) :
    ∑ w ∈ words n, (if IsPath x0 x w then cntPath τ x0 (w ++ [q]) else 0) =
      turnCount τ n x0 x + (if x = τ.1.1 ∧ q = τ.1.2 then pathCount n x0 x else 0) := by
  unfold turnCount pathCount
  by_cases hc : x = τ.1.1 ∧ q = τ.1.2
  · rw [if_pos hc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : IsPath x0 x w
    · rw [if_pos hw, if_pos hw, if_pos hw, cntPath_append_single, hw.2.2, if_pos hc]
    · rw [if_neg hw, if_neg hw, if_neg hw]
  · rw [if_neg hc, add_zero]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : IsPath x0 x w
    · rw [if_pos hw, if_pos hw, cntPath_append_single, hw.2.2, if_neg hc, add_zero]
    · rw [if_neg hw, if_neg hw]

/-- **The turns of the excursions**: the excursions that leave along `p` take the turn `τ`, on average,
as often as the paths from their first arrival reach the arrival of `τ`, times the probability `4⁻¹` of
its line, times the probability that the walk then arrives at the origin. -/
theorem tsum_countIn (τ : Turn) (p : Fin 5) :
    ∑' x : Exc, (if x.first = p then 1 else 0) * wt x * (countIn τ x : ℝ≥0∞) =
      4⁻¹ * pathGen (step vEmpty p, p) τ.1.1 *
        ((if Ok τ.1.1 τ.1.2 then 1 else 0) * retFrom τ.target +
          (if Pre τ.1.2 τ.1.1 then 1 else 0)) := by
  have e1 : ∑' x : Exc, (if x.first = p then 1 else 0) * wt x * (countIn τ x : ℝ≥0∞) =
      ∑ q : Fin 5, ∑' n : ℕ, 4⁻¹ ^ (n + 1) *
        ((∑ w ∈ middles p q n, cntPath τ (step vEmpty p, p) (w ++ [q]) : ℕ) : ℝ≥0∞) := by
    rw [tsum_exc, Finset.sum_eq_single p (fun b _ hb => by simp [hb]) (by simp)]
    refine Finset.sum_congr rfl fun q _ => tsum_congr fun n => ?_
    rw [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_coe_sort (middles p q n)]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [wt, countIn, eq_self_iff_true, if_true, one_mul]
  have e2 : ∀ (q : Fin 5) (n : ℕ),
      ((∑ w ∈ middles p q n, cntPath τ (step vEmpty p, p) (w ++ [q]) : ℕ) : ℝ≥0∞) =
      ∑ x : Flag, if Pre q x then ((turnCount τ n (step vEmpty p, p) x : ℝ≥0∞) +
        (if x = τ.1.1 ∧ q = τ.1.2 then (pathCount n (step vEmpty p, p) x : ℝ≥0∞) else 0)) else 0 := by
    intro q n
    rw [sum_middles, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hP : Pre q x
    · rw [if_pos hP, if_pos hP]
      exact_mod_cast sum_cntPath_snoc τ n (step vEmpty p, p) x q
    · rw [if_neg hP, if_neg hP, Nat.cast_zero]
  have e3 : ∀ q : Fin 5, ∑' n : ℕ, 4⁻¹ ^ (n + 1) *
      ((∑ w ∈ middles p q n, cntPath τ (step vEmpty p, p) (w ++ [q]) : ℕ) : ℝ≥0∞) =
      ∑ x : Flag, if Pre q x then
        (4⁻¹ ^ 2 * (if Ok τ.1.1 τ.1.2 then 1 else 0) * pathGen (step vEmpty p, p) τ.1.1 *
          pathGen τ.target x +
         (if x = τ.1.1 ∧ q = τ.1.2 then 4⁻¹ * pathGen (step vEmpty p, p) x else 0)) else 0 := by
    intro q
    simp only [e2, Finset.mul_sum]
    rw [tsum_finsum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hP : Pre q x
    · simp only [hP, if_true, mul_add]
      rw [ENNReal.tsum_add, tsum_turnCount]
      congr 1
      by_cases hc : x = τ.1.1 ∧ q = τ.1.2
      · simp only [if_pos hc]
        unfold pathGen
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun n => by ring
      · simp only [if_neg hc, mul_zero, tsum_zero]
    · simp only [hP, if_false, mul_zero, tsum_zero]
  have e4 : ∀ (q : Fin 5) (x : Flag), (if Pre q x then
      (4⁻¹ ^ 2 * (if Ok τ.1.1 τ.1.2 then 1 else 0) * pathGen (step vEmpty p, p) τ.1.1 *
        pathGen τ.target x +
       (if x = τ.1.1 ∧ q = τ.1.2 then 4⁻¹ * pathGen (step vEmpty p, p) x else 0)) else 0) =
      4⁻¹ * pathGen (step vEmpty p, p) τ.1.1 * (if Ok τ.1.1 τ.1.2 then 1 else 0) *
        (if Pre q x then 4⁻¹ * pathGen τ.target x else 0) +
      (if x = τ.1.1 then (if q = τ.1.2 then
        (if Pre q x then 4⁻¹ * pathGen (step vEmpty p, p) τ.1.1 else 0) else 0) else 0) := by
    intro q x
    by_cases hP : Pre q x
    · by_cases hx : x = τ.1.1
      · subst hx
        by_cases hq : q = τ.1.2
        · subst hq
          simp only [hP, and_self, if_true]
          split_ifs <;> ring
        · simp only [hP, hq, and_false, if_true, if_false, add_zero]
          split_ifs <;> ring
      · simp only [hP, hx, false_and, if_true, if_false, add_zero]
        split_ifs <;> ring
    · simp only [hP, if_false, mul_zero, add_zero]
      split_ifs <;> simp
  rw [e1]
  simp only [e3]
  rw [Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun x _ => e4 q x]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  unfold retFrom
  split_ifs <;> ring

/-! ## The walk from every arrival arrives at the origin -/

theorem pathGen_eq (z x : Flag) :
    pathGen z x = (if z = x then 1 else 0) +
      4⁻¹ * ∑ s : Fin 5, if Ok z s then pathGen (step z.1 s, s) x else 0 := by
  unfold pathGen
  rw [tsum_nat_succ, pathCount_zero]
  congr 1
  · split_ifs <;> simp
  · simp only [pathCount_succ, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Finset.sum_mul]
    rw [tsum_finsum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : Ok z s
    · simp only [hs, if_true]
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun n => by ring
    · simp only [hs, if_false, zero_mul, tsum_zero, mul_zero]

/-- The number of lines from the arrival `z` into the origin (zero or one). -/
def ell (z : Flag) : ℕ := ∑ q : Fin 5, if Pre q z then 1 else 0

theorem ell_add_ok : ∀ z : Flag, ell z + ∑ s : Fin 5, (if Ok z s then 1 else 0) = 4 := by
  decide +kernel

theorem retFrom_eq_ell (z : Flag) :
    retFrom z = 4⁻¹ * ∑ x : Flag, (ell x : ℝ≥0∞) * pathGen z x := by
  unfold retFrom ell
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> simp

theorem retFrom_eq (z : Flag) :
    retFrom z = 4⁻¹ * (ell z : ℝ≥0∞) +
      4⁻¹ * ∑ s : Fin 5, if Ok z s then retFrom (step z.1 s, s) else 0 := by
  simp only [retFrom_eq_ell]
  have e : ∀ x : Flag, (ell x : ℝ≥0∞) * pathGen z x = (if z = x then (ell z : ℝ≥0∞) else 0) +
      4⁻¹ * ∑ s : Fin 5, if Ok z s then (ell x : ℝ≥0∞) * pathGen (step z.1 s, s) x else 0 := by
    intro x
    rw [pathGen_eq z x, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · split_ifs with hzx
      · rw [hzx, mul_one]
      · rw [mul_zero]
    · refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs <;> ring
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  have e2 : ∑ x : Flag, 4⁻¹ * ∑ s : Fin 5,
      (if Ok z s then (ell x : ℝ≥0∞) * pathGen (step z.1 s, s) x else 0) =
      4⁻¹ * ∑ s : Fin 5, if Ok z s then ∑ x : Flag, (ell x : ℝ≥0∞) * pathGen (step z.1 s, s) x
        else 0 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp
  rw [e2, mul_add]
  congr 1
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp

/-- The terms of the series of the return. -/
def retTerm (n : ℕ) (z : Flag) : ℝ≥0∞ :=
  4⁻¹ ^ (n + 1) * ∑ x : Flag, (ell x : ℝ≥0∞) * (pathCount n z x : ℝ≥0∞)

theorem retFrom_eq_tsum (z : Flag) : retFrom z = ∑' n, retTerm n z := by
  rw [retFrom_eq_ell]
  unfold retTerm pathGen
  simp only [Finset.mul_sum]
  rw [tsum_finsum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  ring

theorem retTerm_zero (z : Flag) : retTerm 0 z = 4⁻¹ * (ell z : ℝ≥0∞) := by
  unfold retTerm
  simp only [pathCount_zero, zero_add, pow_one, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

theorem retTerm_succ (n : ℕ) (z : Flag) :
    retTerm (n + 1) z = 4⁻¹ * ∑ s : Fin 5, if Ok z s then retTerm n (step z.1 s, s) else 0 := by
  have e : ∑ x : Flag, (ell x : ℝ≥0∞) * (pathCount (n + 1) z x : ℝ≥0∞) =
      ∑ s : Fin 5, if Ok z s then
        ∑ x : Flag, (ell x : ℝ≥0∞) * (pathCount n (step z.1 s, s) x : ℝ≥0∞) else 0 := by
    simp only [pathCount_succ, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun s _ => by split_ifs <;> simp)
  unfold retTerm
  rw [e, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · ring
  · simp

theorem sum_retTerm_le (N : ℕ) : ∀ z : Flag, ∑ n ∈ Finset.range N, retTerm n z ≤ 1 := by
  induction N with
  | zero => intro z; simp
  | succ N ih =>
    intro z
    rw [Finset.sum_range_succ', retTerm_zero]
    simp only [retTerm_succ]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h1 : ∑ s : Fin 5, ∑ n ∈ Finset.range N,
        (if Ok z s then retTerm n (step z.1 s, s) else 0) ≤
        ∑ s : Fin 5, (if Ok z s then (1 : ℝ≥0∞) else 0) := by
      refine Finset.sum_le_sum fun s _ => ?_
      by_cases hs : Ok z s
      · simp only [hs, if_true]
        exact ih _
      · simp only [hs, if_false, Finset.sum_const_zero, le_refl]
    have h2 : ((ell z : ℕ) : ℝ≥0∞) + ∑ s : Fin 5, (if Ok z s then (1 : ℝ≥0∞) else 0) = 4 := by
      have := ell_add_ok z
      exact_mod_cast this
    calc 4⁻¹ * ∑ s : Fin 5, ∑ n ∈ Finset.range N,
          (if Ok z s then retTerm n (step z.1 s, s) else 0) + 4⁻¹ * (ell z : ℝ≥0∞)
        ≤ 4⁻¹ * ∑ s : Fin 5, (if Ok z s then (1 : ℝ≥0∞) else 0) + 4⁻¹ * (ell z : ℝ≥0∞) := by
          gcongr
      _ = 4⁻¹ * 4 := by rw [← h2]; ring
      _ = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem retFrom_le_one (z : Flag) : retFrom z ≤ 1 := by
  rw [retFrom_eq_tsum]
  exact ENNReal.tsum_le_of_sum_range_le fun N => sum_retTerm_le N z

theorem eq_of_sum_eq {ι : Type*} [Fintype ι] (f g : ι → ℝ≥0∞) (hfg : ∀ i, f i ≤ g i)
    (hg : ∀ i, g i ≠ ⊤) (h : ∑ i, f i = ∑ i, g i) (i : ι) : f i = g i := by
  have hf : ∀ i, f i ≠ ⊤ := fun i => ne_top_of_le_ne_top (hg i) (hfg i)
  have h2 : ∑ j, (f j).toReal = ∑ j, (g j).toReal := by
    rw [← ENNReal.toReal_sum (fun j _ => hf j), ← ENNReal.toReal_sum (fun j _ => hg j), h]
  have h3 := (Finset.sum_eq_sum_iff_of_le (fun j _ => ENNReal.toReal_mono (hg j) (hfg j))).1 h2 i
    (Finset.mem_univ i)
  exact (ENNReal.toReal_eq_toReal_iff' (hf i) (hg i)).1 h3

/-- If the walk from an arrival arrives at the origin with certainty, so does the walk from every
arrival that follows it. -/
theorem retFrom_succ_eq_one (z : Flag) (hz : retFrom z = 1) (s0 : Fin 5) (hs0 : Ok z s0) :
    retFrom (step z.1 s0, s0) = 1 := by
  have h := retFrom_eq z
  rw [hz] at h
  have h4 : (4 : ℝ≥0∞) =
      (ell z : ℝ≥0∞) + ∑ s : Fin 5, if Ok z s then retFrom (step z.1 s, s) else 0 := by
    have h5 := congrArg (fun t => 4 * t) h
    simp only [mul_one] at h5
    rw [h5, mul_add, ← mul_assoc, ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul, one_mul]
  have h2 : ((ell z : ℕ) : ℝ≥0∞) + ∑ s : Fin 5, (if Ok z s then (1 : ℝ≥0∞) else 0) = 4 := by
    exact_mod_cast ell_add_ok z
  have hA : (∑ s : Fin 5, if Ok z s then retFrom (step z.1 s, s) else 0) =
      ∑ s : Fin 5, (if Ok z s then (1 : ℝ≥0∞) else 0) :=
    (ENNReal.add_right_inj (ENNReal.natCast_ne_top _)).1 (h4.symm.trans h2.symm)
  have := eq_of_sum_eq (fun s => if Ok z s then retFrom (step z.1 s, s) else 0)
    (fun s => if Ok z s then (1 : ℝ≥0∞) else 0)
    (fun s => by
      by_cases hs : Ok z s
      · simp only [hs, if_true]
        exact retFrom_le_one _
      · simp only [hs, if_false, le_refl])
    (fun s => by by_cases hs : Ok z s <;> simp [hs]) hA s0
  simpa [hs0] using this

theorem card_middles_eq (p q : Fin 5) (n : ℕ) :
    (middles p q n).card = ∑ x : Flag, if Pre q x then pathCount n (step vEmpty p, p) x else 0 := by
  rw [Finset.card_eq_sum_ones, sum_middles]
  rfl

/-- From the first arrival of an excursion the walk arrives at the origin with certainty. -/
theorem retFrom_start (p : Fin 5) : retFrom (step vEmpty p, p) = 1 := by
  have e : ∀ q : Fin 5, (∑ x : Flag, if Pre q x then 4⁻¹ * pathGen (step vEmpty p, p) x else 0) =
      ENNReal.ofReal (returnProb p q) := by
    intro q
    rw [← tsum_card_middles]
    simp only [card_middles_eq, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Finset.sum_mul]
    rw [tsum_finsum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hP : Pre q x
    · simp only [hP, if_true]
      unfold pathGen
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun n => by ring
    · simp only [hP, if_false, zero_mul, tsum_zero]
  unfold retFrom
  simp only [e]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ => returnProb_nonneg' p q), sum_returnProb,
    ENNReal.ofReal_one]

/-- Every arrival away from the origin is reached from a first arrival in at most two steps. -/
theorem reach : ∀ z : Flag, z.1 ≠ vEmpty → ∃ p : Fin 5, z = (step vEmpty p, p) ∨
    (∃ s : Fin 5, Ok (step vEmpty p, p) s ∧ z = (step (step vEmpty p) s, s)) ∨
    (∃ s s' : Fin 5, Ok (step vEmpty p, p) s ∧ Ok (step (step vEmpty p) s, s) s' ∧
      z = (step (step (step vEmpty p) s) s', s')) := by
  decide +kernel

/-- **The walk from every arrival away from the origin arrives at the origin.** -/
theorem retFrom_eq_one (z : Flag) (hz : z.1 ≠ vEmpty) : retFrom z = 1 := by
  obtain ⟨p, h1 | ⟨s, hs, h2⟩ | ⟨s, s', hs, hs', h3⟩⟩ := reach z hz
  · rw [h1]
    exact retFrom_start p
  · rw [h2]
    exact retFrom_succ_eq_one _ (retFrom_start p) s hs
  · rw [h3]
    exact retFrom_succ_eq_one _ (retFrom_succ_eq_one _ (retFrom_start p) s hs) s' hs'

/-! ## Every arrival away from the origin once, on average, from the five first arrivals -/

theorem killB_iter_startLine (p : Fin 5) (n : ℕ) (x : Flag) :
    (killB^[n] (startLine p)) x = (pathCount n (step vEmpty p, p) x : ℤ) := by
  have h := pullK_iter_delta step step (fun S => S = vEmpty) step_step step_step n
    (step vEmpty p, p) x
  have hs : startLine p = fun x' => if x' = (step vEmpty p, p) then 1 else 0 := rfl
  rw [killB_eq_pullK, hs, h, pathCount, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold IsPath
  split_ifs <;> simp_all

theorem uniform_fixed : ∀ z : Flag,
    4 * (if z.1 = vEmpty then (0 : ℤ) else 1) = 4 * (∑ p : Fin 5, startLine p z) +
      killF (fun y => if y.1 = vEmpty then 0 else 1) z := by
  decide +kernel

theorem uniform_bound : ∀ z : Flag, (z.1 ≠ vEmpty → 14 ≤ flagVec flagBound z) ∧
    0 ≤ flagVec flagBound z ∧ 56 * (∑ p : Fin 5, startLine p z) ≤ flagVec flagBound z ∧
      0 ≤ ∑ p : Fin 5, startLine p z := by
  decide +kernel

theorem iterate_killB_sum (n : ℕ) (z : Flag) :
    (killB^[n] (fun y => ∑ p : Fin 5, startLine p y)) z =
      ∑ p : Fin 5, (pathCount n (step vEmpty p, p) z : ℤ) := by
  have e : (fun y => ∑ p : Fin 5, startLine p y) = ∑ p : Fin 5, startLine p := by
    funext y
    rw [Finset.sum_apply]
  rw [e, killB_eq_pullK, pullK_iter_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← killB_eq_pullK, killB_iter_startLine]

/-- **From the five first arrivals together, every arrival away from the origin is met once on
average.** -/
theorem sum_pathGen_start (y : Flag) (hy : y.1 ≠ vEmpty) :
    ∑ p : Fin 5, pathGen (step vEmpty p, p) y = 1 := by
  set σ : Flag → ℝ := fun z => ((∑ p : Fin 5, startLine p z : ℤ) : ℝ) with hσ
  set X : Flag → ℝ := fun z => if z.1 = vEmpty then 0 else 1 / 4 with hX
  set Y : Flag → ℝ := fun z => (flagVec flagBound z : ℝ) with hY
  have hx : ∀ i, 4 * X i = σ i + killR X i := by
    intro i
    have h1 := uniform_fixed i
    have hXe : X = fun z => ((if z.1 = vEmpty then (0 : ℤ) else 1 : ℤ) : ℝ) / 4 := by
      funext z
      simp only [hX]
      split_ifs <;> norm_num
    rw [hXe, killR_div, ← cast_killF]
    have h2 : ((4 * (if i.1 = vEmpty then (0 : ℤ) else 1) : ℤ) : ℝ) =
        ((4 * (∑ p : Fin 5, startLine p i) + killF (fun y => if y.1 = vEmpty then 0 else 1) i : ℤ) : ℝ) := by
      rw [h1]
    push_cast at h2
    simp only [hσ]
    push_cast
    linarith
  have hy' : ∀ i, killR Y i ≤ 15 / 4 * Y i := by
    intro i
    have h1 := flagBound_contracts i
    have h2 : ((4 * killF (flagVec flagBound) i : ℤ) : ℝ) ≤ ((15 * flagVec flagBound i : ℤ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h2
    rw [show killR Y i = (killF (flagVec flagBound) i : ℝ) from (cast_killF _ i).symm]
    simp only [hY]
    linarith
  have hxM : ∀ i, |X i| ≤ 1 / 56 * Y i := by
    intro i
    obtain ⟨h1, h2, -, -⟩ := uniform_bound i
    simp only [hX, hY]
    by_cases hi : i.1 = vEmpty
    · rw [if_pos hi, abs_zero]
      have : (0 : ℝ) ≤ (flagVec flagBound i : ℝ) := by exact_mod_cast h2
      linarith
    · rw [if_neg hi, abs_of_pos (by norm_num)]
      have : (14 : ℝ) ≤ (flagVec flagBound i : ℝ) := by exact_mod_cast h1 hi
      linarith
  have hσM : ∀ i, |σ i| ≤ 1 / 56 * Y i := by
    intro i
    obtain ⟨-, -, h3, h4⟩ := uniform_bound i
    simp only [hσ, hY]
    have h5 : (0 : ℝ) ≤ ((∑ p : Fin 5, startLine p i : ℤ) : ℝ) := by exact_mod_cast h4
    rw [abs_of_nonneg h5]
    have h6 : (56 : ℝ) * ((∑ p : Fin 5, startLine p i : ℤ) : ℝ) ≤ (flagVec flagBound i : ℝ) := by
      exact_mod_cast h3
    linarith
  have key := hasSum_of_fixed_point killR killR_add killR_smul killR_mono (fun v => v y)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ h => h y) σ X Y (15 / 4) (1 / 56)
    (by norm_num) (by norm_num) (by norm_num) hx hy' hxM hσM
  have hiter : ∀ n : ℕ, (killR^[n] σ) y = ∑ p : Fin 5, (pathCount n (step vEmpty p, p) y : ℝ) := by
    intro n
    have h1 := congrFun (cast_iterate_killB n (fun z => ∑ p : Fin 5, startLine p z)) y
    rw [hσ, ← h1, iterate_killB_sum]
    push_cast
    rfl
  have hXy : X y = 1 / 4 := by simp only [hX, if_neg hy]
  have hs : HasSum (fun n : ℕ => (∑ p : Fin 5, (pathCount n (step vEmpty p, p) y : ℝ)) /
      4 ^ (n + 1)) (1 / 4) := by
    have e : (fun n : ℕ => (∑ p : Fin 5, (pathCount n (step vEmpty p, p) y : ℝ)) / 4 ^ (n + 1)) =
        fun n : ℕ => (fun v : Flag → ℝ => v y) (killR^[n] σ) / 4 ^ (n + 1) := by
      funext n
      simp only [hiter]
    rw [e, ← hXy]
    exact key
  have hs4 := hs.mul_left 4
  -- the extended series
  have e1 : ∑ p : Fin 5, pathGen (step vEmpty p, p) y =
      ∑' n : ℕ, ENNReal.ofReal (4 * ((∑ p : Fin 5, (pathCount n (step vEmpty p, p) y : ℝ)) /
        4 ^ (n + 1))) := by
    unfold pathGen
    rw [← tsum_finsum_comm]
    refine tsum_congr fun n => ?_
    rw [show 4 * ((∑ p : Fin 5, (pathCount n (step vEmpty p, p) y : ℝ)) / 4 ^ (n + 1)) =
      (∑ p : Fin 5, (pathCount n (step vEmpty p, p) y : ℝ)) / 4 ^ n by
        rw [pow_succ]; ring]
    rw [ofReal_div_four_pow _ (Finset.sum_nonneg fun p _ => Nat.cast_nonneg _),
      ENNReal.ofReal_sum_of_nonneg (fun p _ => Nat.cast_nonneg _), Finset.sum_mul]
    simp only [ENNReal.ofReal_natCast]
  rw [e1, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs4.summable, hs4.tsum_eq]
  norm_num

/-- **The excursions, summed over their first line, take every turn away from the origin a quarter of
a time on average.** -/
theorem sum_tsum_countIn (τ : Turn) (hτ : τ.1.1.1 ≠ vEmpty) :
    ∑ p : Fin 5, ∑' x : Exc, (if x.first = p then 1 else 0) * wt x * (countIn τ x : ℝ≥0∞) = 4⁻¹ := by
  have hb : (if Ok τ.1.1 τ.1.2 then (1 : ℝ≥0∞) else 0) * retFrom τ.target +
      (if Pre τ.1.2 τ.1.1 then 1 else 0) = 1 := by
    have ht : τ.1.2 ≠ τ.1.1.2 := τ.2
    by_cases hok : Ok τ.1.1 τ.1.2
    · have hz : τ.target.1 ≠ vEmpty := hok.2
      have hnp : ¬ Pre τ.1.2 τ.1.1 := by
        rintro ⟨h1, -⟩
        apply hok.2
        rw [h1, step_step]
      rw [if_pos hok, if_neg hnp, retFrom_eq_one _ hz]
      simp
    · have hp : Pre τ.1.2 τ.1.1 := by
        refine ⟨?_, Ne.symm ht⟩
        have h0 : step τ.1.1.1 τ.1.2 = vEmpty := by
          by_contra hne
          exact hok ⟨ht, hne⟩
        exact (step_eq_vEmpty_iff _ _).1 h0
      rw [if_neg hok, if_pos hp]
      simp
  simp only [tsum_countIn, hb, mul_one]
  rw [← Finset.mul_sum, sum_pathGen_start _ hτ, mul_one]

/-! ## Every turn once, on average, between two occurrences of the reference turn -/

theorem tsum_finsum_comm' {α ι : Type*} [Fintype ι] (F : α → ι → ℝ≥0∞) :
    ∑' a, ∑ i, F a i = ∑ i, ∑' a, F a i := by
  have e : ∑ i, ∑' a, F a i = ∑' i, ∑' a, F a i := (tsum_fintype _).symm
  rw [e, ← ENNReal.tsum_comm]
  exact tsum_congr fun a => (tsum_fintype _).symm

/-- One excursion after an arrival along `q`, read by a quantity of the excursion: grouped by its first
line. -/
theorem tsum_leaves_first (h k q : Fin 5) (f : Exc → ℝ≥0∞) :
    ∑' x : Exc, (if Leaves h k q x.first then 4⁻¹ * wt x * f x else 0) =
      4⁻¹ * ∑ p : Fin 5, (if Leaves h k q p then 1 else 0) *
        ∑' x : Exc, (if x.first = p then 1 else 0) * wt x * f x := by
  have e : ∀ x : Exc, (if Leaves h k q x.first then 4⁻¹ * wt x * f x else 0) =
      ∑ p : Fin 5, 4⁻¹ * ((if Leaves h k q p then 1 else 0) *
        ((if x.first = p then 1 else 0) * wt x * f x)) := by
    intro x
    rw [Finset.sum_eq_single x.first]
    · simp only [eq_self_iff_true, if_true, one_mul]
      split_ifs <;> ring
    · intro b _ hb
      rw [if_neg (Ne.symm hb)]
      ring
    · simp
  rw [tsum_congr e, tsum_finsum_comm', Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]

/-- The first arrival of an excursion is away from the origin, and so is every arrival of a path from
there. -/
theorem isPath_away {x0 x : Flag} {w : List (Fin 5)} (hw : IsPath x0 x w) (h0 : x0.1 ≠ vEmpty) :
    x.1 ≠ vEmpty := by
  induction w generalizing x0 with
  | nil =>
    rw [← hw.2.2]
    exact h0
  | cons s w ih =>
    rw [isPath_cons] at hw
    exact ih hw.2 hw.1.2

theorem pathGen_origin (x0 y : Flag) (h0 : x0.1 ≠ vEmpty) (hy : y.1 = vEmpty) : pathGen x0 y = 0 := by
  unfold pathGen
  refine ENNReal.tsum_eq_zero.2 fun n => ?_
  have hp : pathCount n x0 y = 0 := by
    unfold pathCount
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [if_neg]
    intro hw
    exact isPath_away hw h0 hy
  rw [hp]
  simp

theorem step_vEmpty_away (p : Fin 5) : (step vEmpty p, p).1 ≠ vEmpty := step_vEmpty_ne p

/-- The number of times a first return takes the turn `τ` after an arrival at the origin along `q`: the
turns at the origin (the arrival along `q` with the departure that follows it), and the turns of the
excursions that follow. -/
def countAfter (h : Fin 5) (τ : Turn) : Fin 5 → List Exc → ℕ
  | q, [] => if τ.1.1 = (vEmpty, q) ∧ τ.1.2 = h then 1 else 0
  | q, x :: l => (if τ.1.1 = (vEmpty, q) ∧ τ.1.2 = x.first then 1 else 0) + countIn τ x +
      countAfter h τ x.last l

/-- **The number of times a first return to the reference turn takes the turn `τ`.** -/
def count (h : Fin 5) (τ : Turn) : List Exc → ℕ
  | [] => 0
  | x :: l => countIn τ x + countAfter h τ x.last l

theorem count_eq_wordRead (h : Fin 5) (τ : Turn) (l : List Exc) :
    (count h τ l : ℝ≥0∞) = wordRead (fun x => (countIn τ x : ℝ≥0∞))
      (fun q x => (if τ.1.1 = (vEmpty, q) ∧ τ.1.2 = x.first then 1 else 0) + (countIn τ x : ℝ≥0∞))
      (fun q => if τ.1.1 = (vEmpty, q) ∧ τ.1.2 = h then 1 else 0) l := by
  have key : ∀ (l : List Exc) (q : Fin 5), (countAfter h τ q l : ℝ≥0∞) =
      addRead (fun q x => (if τ.1.1 = (vEmpty, q) ∧ τ.1.2 = x.first then 1 else 0) +
        (countIn τ x : ℝ≥0∞)) (fun q => if τ.1.1 = (vEmpty, q) ∧ τ.1.2 = h then 1 else 0) q l := by
    intro l
    induction l with
    | nil =>
      intro q
      simp only [countAfter, addRead, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    | cons x l ih =>
      intro q
      simp only [countAfter, addRead, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ih]
  cases l with
  | nil => simp only [count, wordRead, Nat.cast_zero]
  | cons x l => simp only [count, wordRead, Nat.cast_add, key]

theorem leaves_count : ∀ h k p : Fin 5, h ≠ k →
    ∑ q : Fin 5, (if Leaves h k q p then 1 else 0) = if p = h then 3 else 4 := by
  decide +kernel

theorem origin_count : ∀ h k q₀ p₀ : Fin 5, h ≠ k → p₀ ≠ q₀ →
    ∑ q : Fin 5, ((if q = k then (if q₀ = q ∧ p₀ = h then 1 else 0) else 0) +
      ∑ p : Fin 5, (if Leaves h k q p then 1 else 0) * (if q₀ = q ∧ p₀ = p then 1 else 0)) = 1 := by
  decide +kernel

/-- The mean number of times the excursions that leave along `p` take the turn `τ`. -/
def turnMean (τ : Turn) (p : Fin 5) : ℝ≥0∞ :=
  ∑' x : Exc, (if x.first = p then 1 else 0) * wt x * (countIn τ x : ℝ≥0∞)

/-- **Every turn occurs once, on average, in a first return to the reference turn** (the occupation
formula of Kac, on the first returns as words). -/
theorem wordSum_count (h k : Fin 5) (hk : h ≠ k) (τ : Turn) :
    wordSum h k (fun l => (count h τ l : ℝ≥0∞)) = 1 := by
  have e0 : (fun l => (count h τ l : ℝ≥0∞)) = wordRead (fun x => (countIn τ x : ℝ≥0∞))
      (fun q x => (if τ.1.1 = (vEmpty, q) ∧ τ.1.2 = x.first then 1 else 0) + (countIn τ x : ℝ≥0∞))
      (fun q => if τ.1.1 = (vEmpty, q) ∧ τ.1.2 = h then 1 else 0) := funext (count_eq_wordRead h τ)
  rw [e0, wordSum_wordRead h k hk]
  have hinc : ∀ q, incOp h k (fun q x => (if τ.1.1 = (vEmpty, q) ∧ τ.1.2 = x.first then 1 else 0) +
      (countIn τ x : ℝ≥0∞)) (fun _ => 1) q =
      4⁻¹ * ∑ p : Fin 5, (if Leaves h k q p then 1 else 0) *
        ((if τ.1.1 = (vEmpty, q) ∧ τ.1.2 = p then 1 else 0) + turnMean τ p) := by
    intro q
    unfold incOp
    have e1 : ∀ x : Exc, (if Leaves h k q x.first then 4⁻¹ * wt x *
        (((if τ.1.1 = (vEmpty, q) ∧ τ.1.2 = x.first then 1 else 0) + (countIn τ x : ℝ≥0∞)) * 1)
        else 0) =
        (if Leaves h k q x.first then 4⁻¹ * wt x *
          (if τ.1.1 = (vEmpty, q) ∧ τ.1.2 = x.first then 1 else 0) else 0) +
        (if Leaves h k q x.first then 4⁻¹ * wt x * (countIn τ x : ℝ≥0∞) else 0) := by
      intro x
      split_ifs <;> ring
    rw [tsum_congr e1, ENNReal.tsum_add, tsum_leaves_first, tsum_leaves_first, ← mul_add,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← mul_add]
    refine congrArg₂ (· * ·) rfl (congrArg₂ (· + ·) ?_ rfl)
    have e2 : ∀ x : Exc, (if x.first = p then 1 else 0) * wt x *
        (if τ.1.1 = (vEmpty, q) ∧ τ.1.2 = x.first then (1 : ℝ≥0∞) else 0) =
        (if τ.1.1 = (vEmpty, q) ∧ τ.1.2 = p then 1 else 0) * ((if x.first = p then 1 else 0) * wt x) := by
      intro x
      by_cases hx : x.first = p
      · rw [hx]
        ring
      · simp [hx]
    rw [tsum_congr e2, ENNReal.tsum_mul_left, tsum_first_wt p, mul_one]
  simp only [hinc]
  show turnMean τ h + _ = 1
  by_cases hτ : τ.1.1.1 = vEmpty
  · -- a turn at the origin: an arrival along `q₀` followed by the departure along `p₀`
    have hG0 : ∀ p, turnMean τ p = 0 := by
      intro p
      unfold turnMean
      rw [tsum_countIn, pathGen_origin _ _ (step_vEmpty_away p) hτ]
      simp
    simp only [hG0, add_zero, zero_add]
    obtain ⟨⟨⟨S, q₀⟩, p₀⟩, hτ'⟩ := τ
    simp only at hτ hτ' ⊢
    subst hτ
    have key := origin_count h k q₀ p₀ hk hτ'
    have e : ∀ q : Fin 5, endVec k (fun q => if (vEmpty, q₀) = (vEmpty, q) ∧ p₀ = h then 1 else 0) q +
        4⁻¹ * ∑ p : Fin 5, (if Leaves h k q p then (1 : ℝ≥0∞) else 0) *
          (if (vEmpty, q₀) = (vEmpty, q) ∧ p₀ = p then 1 else 0) =
        4⁻¹ * (((if q = k then (if q₀ = q ∧ p₀ = h then 1 else 0) else 0) +
          ∑ p : Fin 5, (if Leaves h k q p then 1 else 0) * (if q₀ = q ∧ p₀ = p then 1 else 0) : ℕ) :
            ℝ≥0∞) := by
      intro q
      unfold endVec
      simp only [Prod.mk.injEq, true_and]
      push_cast
      split_ifs <;> ring
    simp only [e]
    rw [← Finset.mul_sum, ← Nat.cast_sum, key, Nat.cast_one, mul_one,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  · -- a turn away from the origin
    have hno : ∀ q : Fin 5, ¬ τ.1.1 = (vEmpty, q) := fun q h' => hτ (congrArg Prod.fst h')
    simp only [hno, false_and, if_false, zero_add]
    have hend : ∀ q, endVec k (fun _ => (0 : ℝ≥0∞)) q = 0 := by
      intro q
      unfold endVec
      split_ifs <;> simp
    simp only [hend, zero_add]
    have e5 : ∑ q : Fin 5, 4⁻¹ * ∑ p : Fin 5, (if Leaves h k q p then (1 : ℝ≥0∞) else 0) *
        turnMean τ p = 4⁻¹ * ∑ p : Fin 5, (if p = h then 3 else 4) * turnMean τ p := by
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_comm.trans (Finset.sum_congr rfl fun p _ => ?_)
      rw [← Finset.sum_mul]
      congr 1
      have h3 : ∑ q : Fin 5, (if Leaves h k q p then (1 : ℝ≥0∞) else 0) =
          ((∑ q : Fin 5, (if Leaves h k q p then 1 else 0) : ℕ) : ℝ≥0∞) := by simp
      rw [h3, leaves_count h k p hk]
      split_ifs <;> simp
    have e6 : ∑ p : Fin 5, 4 * turnMean τ p =
        (∑ p : Fin 5, (if p = h then 3 else 4) * turnMean τ p) + turnMean τ h := by
      have e7 : ∀ p : Fin 5, 4 * turnMean τ p =
          (if p = h then 3 else 4) * turnMean τ p + (if p = h then turnMean τ p else 0) := by
        intro p
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun p _ => e7 p, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    have hsum : ∑ p : Fin 5, turnMean τ p = 4⁻¹ := sum_tsum_countIn τ hτ
    rw [e5, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul, add_comm,
      ← e6, ← Finset.mul_sum, hsum, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

/-- The turns of the excursions away from the origin: as many as their lines after the first. -/
theorem sum_cntPath (y : Flag) (w : List (Fin 5)) (hw : NoRepeat (y.2 :: w)) :
    ∑ τ : Turn, cntPath τ y w = w.length := by
  induction w generalizing y with
  | nil => simp [cntPath]
  | cons s w ih =>
    have hs : s ≠ y.2 := Ne.symm hw.1
    simp only [cntPath_cons, Finset.sum_add_distrib, List.length_cons]
    rw [ih (step y.1 s, s) hw.2]
    have e : ∑ τ : Turn, (if y = τ.1.1 ∧ s = τ.1.2 then 1 else 0) = 1 := by
      rw [Fintype.sum_eq_single (⟨(y, s), hs⟩ : Turn)]
      · simp
      · intro τ hτ
        rw [if_neg]
        rintro ⟨h1, h2⟩
        apply hτ
        exact Subtype.ext (Prod.ext h1.symm h2.symm)
    rw [e]
    ring

theorem sum_countIn (x : Exc) : ∑ τ : Turn, countIn τ x = x.n + 1 := by
  unfold countIn
  have hw : NoRepeat ((step vEmpty x.first, x.first).2 :: (x.mid ++ [x.last])) := x.isFirstReturn.2.1
  rw [sum_cntPath _ _ hw, List.length_append, x.mid_length]
  rfl

theorem sum_turn_origin (q p : Fin 5) (hpq : p ≠ q) :
    ∑ τ : Turn, (if τ.1.1 = (vEmpty, q) ∧ τ.1.2 = p then 1 else 0) = 1 := by
  rw [Fintype.sum_eq_single (⟨((vEmpty, q), p), hpq⟩ : Turn)]
  · simp
  · intro τ hτ
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply hτ
    exact Subtype.ext (Prod.ext h1 h2)

theorem sum_countAfter (h k : Fin 5) (hk : h ≠ k) (l : List Exc) (q : Fin 5) (hl : Cont h k q l) :
    ∑ τ : Turn, countAfter h τ q l = turns l + 1 := by
  induction l generalizing q with
  | nil =>
    have hqk : q = k := hl
    simp only [countAfter]
    rw [sum_turn_origin q h (by rw [hqk]; exact hk), turns_nil]
  | cons x l ih =>
    obtain ⟨hL, hl'⟩ := hl
    simp only [countAfter, Finset.sum_add_distrib]
    rw [sum_turn_origin q x.first hL.1, sum_countIn, ih x.last hl', turns_cons]
    ring

/-- The turns of a first return to the reference turn: `T` in all. -/
theorem sum_count (h k : Fin 5) (hk : h ≠ k) (l : List Exc) (hl : IsReturnWord h k l) :
    ∑ τ : Turn, count h τ l = turns l := by
  cases l with
  | nil => exact absurd hl id
  | cons x l =>
    obtain ⟨-, hl'⟩ := hl
    simp only [count, Finset.sum_add_distrib]
    rw [sum_countIn, sum_countAfter h k hk l x.last hl', turns_cons]
    ring

theorem wordSum_sum_turn (h k : Fin 5) (F : Turn → List Exc → ℝ≥0∞) :
    wordSum h k (fun l => ∑ τ, F τ l) = ∑ τ, wordSum h k (F τ) := by
  unfold wordSum
  rw [← tsum_finsum_comm']
  refine tsum_congr fun l => ?_
  split_ifs
  · rw [Finset.mul_sum]
  · simp

theorem wordSum_congr (h k : Fin 5) (F G : List Exc → ℝ≥0∞)
    (hFG : ∀ l, IsReturnWord h k l → F l = G l) : wordSum h k F = wordSum h k G := by
  unfold wordSum
  refine tsum_congr fun l => ?_
  split_ifs with hl
  · rw [hFG l hl]
  · rfl

theorem wordSum_const_mul (h k : Fin 5) (c : ℝ≥0∞) (F : List Exc → ℝ≥0∞) :
    wordSum h k (fun l => c * F l) = c * wordSum h k F := by
  unfold wordSum
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun l => ?_
  split_ifs <;> ring

/-- **The mean number of turns of a first return is `320`**, the number of turns. -/
theorem wordSum_turns (h k : Fin 5) (hk : h ≠ k) :
    wordSum h k (fun l => (turns l : ℝ≥0∞)) = 320 := by
  rw [wordSum_congr h k _ (fun l => ∑ τ : Turn, (count h τ l : ℝ≥0∞)) (fun l hl => by
    rw [← sum_count h k hk l hl]; norm_cast)]
  rw [wordSum_sum_turn]
  simp only [wordSum_count h k hk, Finset.sum_const, Finset.card_univ, card_turn, nsmul_eq_mul,
    mul_one]
  norm_num

/-- The detections over the turns of a first return. -/
def detectionsOf (h : Fin 5) (l : List Exc) : ℕ := ∑ τ : Turn, detections h τ * count h τ l

/-- **The mean number of detections over a first return is `1836`.** -/
theorem wordSum_detections (h k : Fin 5) (hk : h ≠ k) :
    wordSum h k (fun l => (detectionsOf h l : ℝ≥0∞)) = 1836 := by
  have e : (fun l => (detectionsOf h l : ℝ≥0∞)) =
      fun l => ∑ τ : Turn, (detections h τ : ℝ≥0∞) * (count h τ l : ℝ≥0∞) := by
    funext l
    unfold detectionsOf
    norm_cast
  rw [e, wordSum_sum_turn]
  simp only [wordSum_const_mul, wordSum_count h k hk, mul_one]
  have := sum_detections h
  exact_mod_cast this

/-! ## The first returns as a probability space -/

/-- **The first returns to the reference turn** `e = (o; k → h)`, as words cut at their arrivals at the
origin. -/
abbrev Word (h k : Fin 5) : Type := {l : List Exc // IsReturnWord h k l}

instance (h k : Fin 5) : MeasurableSpace (Word h k) := ⊤

instance (h k : Fin 5) : MeasurableSingletonClass (Word h k) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

instance (h k : Fin 5) : DiscreteMeasurableSpace (Word h k) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem tsum_word (h k : Fin 5) (F : List Exc → ℝ≥0∞) :
    ∑' ω : Word h k, 4⁻¹ ^ turns ω.1 * F ω.1 = wordSum h k F := by
  unfold wordSum
  rw [← (Subtype.val_injective : Function.Injective (Subtype.val : Word h k → List Exc)).tsum_eq]
  · refine tsum_congr fun ω => ?_
    rw [if_pos ω.2]
  · intro l hl
    by_cases hP : IsReturnWord h k l
    · exact ⟨⟨l, hP⟩, rfl⟩
    · exact absurd (if_neg hP) hl

/-- **The probability of a first return**: `4⁻¹` for each of its turns. They sum to one. -/
def returnPMF (h k : Fin 5) (hk : h ≠ k) : PMF (Word h k) :=
  ⟨fun ω => 4⁻¹ ^ turns ω.1, by
    have h1 := tsum_word h k (fun _ => 1)
    simp only [mul_one] at h1
    rw [wordSum_one h k hk] at h1
    exact ENNReal.summable.hasSum_iff.2 h1⟩

theorem returnPMF_apply (h k : Fin 5) (hk : h ≠ k) (ω : Word h k) :
    returnPMF h k hk ω = 4⁻¹ ^ turns ω.1 := rfl

theorem lintegral_return (h k : Fin 5) (hk : h ≠ k) (f : Word h k → ℝ≥0∞) :
    ∫⁻ ω, f ω ∂(returnPMF h k hk).toMeasure = ∑' ω, 4⁻¹ ^ turns ω.1 * f ω := by
  rw [MeasureTheory.lintegral_countable']
  refine tsum_congr fun ω => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω), returnPMF_apply, mul_comm]

theorem lintegral_return_word (h k : Fin 5) (hk : h ≠ k) (F : List Exc → ℝ≥0∞) :
    ∫⁻ ω, F ω.1 ∂(returnPMF h k hk).toMeasure = wordSum h k F := by
  rw [lintegral_return, tsum_word]

/-- The mean of a real quantity of the first returns that is nonnegative and has a finite mean. -/
theorem integral_return_of_nonneg (h k : Fin 5) (hk : h ≠ k) (f : List Exc → ℝ)
    (hf : ∀ l, 0 ≤ f l) (a : ℝ) (ha : 0 ≤ a)
    (hsum : wordSum h k (fun l => ENNReal.ofReal (f l)) = ENNReal.ofReal a) :
    MeasureTheory.Integrable (fun ω : Word h k => f ω.1) (returnPMF h k hk).toMeasure ∧
      ∫ ω, f ω.1 ∂(returnPMF h k hk).toMeasure = a := by
  have hm : MeasureTheory.AEStronglyMeasurable (fun ω : Word h k => f ω.1)
      (returnPMF h k hk).toMeasure := (Measurable.of_discrete).aestronglyMeasurable
  have hl : ∫⁻ ω, ENNReal.ofReal (f ω.1) ∂(returnPMF h k hk).toMeasure = ENNReal.ofReal a := by
    rw [lintegral_return_word h k hk (fun l => ENNReal.ofReal (f l)), hsum]
  have hnn : 0 ≤ᵐ[(returnPMF h k hk).toMeasure] (fun ω : Word h k => f ω.1) :=
    Filter.Eventually.of_forall fun ω : Word h k => hf ω.1
  refine ⟨⟨hm, ?_⟩, ?_⟩
  · rw [MeasureTheory.hasFiniteIntegral_iff_ofReal hnn, hl]
    exact ENNReal.ofReal_lt_top
  · rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae hnn hm, hl, ENNReal.toReal_ofReal ha]

/-- **The mean number of turns of a first return to the reference turn is `320`.** -/
theorem mean_turns (h k : Fin 5) (hk : h ≠ k) :
    ∫ ω, (turns ω.1 : ℝ) ∂(returnPMF h k hk).toMeasure = 320 := by
  refine (integral_return_of_nonneg h k hk (fun l => (turns l : ℝ)) (fun l => Nat.cast_nonneg _) 320
    (by norm_num) ?_).2
  have e : (fun l => ENNReal.ofReal ((turns l : ℝ))) = fun l => (turns l : ℝ≥0∞) := by
    funext l
    exact ENNReal.ofReal_natCast _
  rw [e, wordSum_turns h k hk]
  norm_num

/-- **The mean number of detections over a first return to the reference turn is `1836`.** -/
theorem mean_detections_return (h k : Fin 5) (hk : h ≠ k) :
    ∫ ω, (detectionsOf h ω.1 : ℝ) ∂(returnPMF h k hk).toMeasure = 1836 := by
  refine (integral_return_of_nonneg h k hk (fun l => (detectionsOf h l : ℝ))
    (fun l => Nat.cast_nonneg _) 1836 (by norm_num) ?_).2
  have e : (fun l => ENNReal.ofReal ((detectionsOf h l : ℝ))) = fun l => (detectionsOf h l : ℝ≥0∞) := by
    funext l
    exact ENNReal.ofReal_natCast _
  rw [e, wordSum_detections h k hk]
  norm_num

/-! ## The signs of the excursions -/

/-- The sign of an excursion: the sign of the word of its lines in the joint records, for the quotient
`e` of the products of the five lines. -/
def sgnE (e : ZMod 2) (x : Exc) : ℤ := sgnW e (spell x.word)

theorem sgnE_cases (e : ZMod 2) (x : Exc) : sgnE e x = 1 ∨ sgnE e x = -1 :=
  (abs_eq zero_le_one).1 (abs_sgnW e _)

/-- The middles of the excursions from `p` to `q` with `n` middle lines and the sign `s`. -/
def middlesS (e : ZMod 2) (s : ℤ) (p q : Fin 5) (n : ℕ) : Finset (List (Fin 5)) :=
  (middles p q n).filter fun w => sgnW e (spell (p :: w ++ [q])) = s

theorem sum_middles_sgn (e : ZMod 2) (p q : Fin 5) (n : ℕ) (G : ℤ → ℝ≥0∞) :
    ∑ w ∈ middles p q n, G (sgnW e (spell (p :: w ++ [q]))) =
      G 1 * ((middlesS e 1 p q n).card : ℝ≥0∞) + G (-1) * ((middlesS e (-1) p q n).card : ℝ≥0∞) := by
  simp only [middlesS, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rcases (abs_eq zero_le_one).1 (abs_sgnW e (spell (p :: w ++ [q]))) with hw | hw <;> rw [hw] <;>
    norm_num

theorem two_card_middlesS (e : ZMod 2) (s : ℤ) (hs : s = 1 ∨ s = -1) (p q : Fin 5) (n : ℕ) :
    2 * ((middlesS e s p q n).card : ℤ) = retLines p q n + s * sretLines e p q n := by
  have h1 : retLines p q n = ∑ w ∈ middles p q n, (1 : ℤ) := by
    rw [← card_middles, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  have h2 : sretLines e p q n = ∑ w ∈ middles p q n, sgnW e (spell (p :: w ++ [q])) := by
    rw [sretLines_eq_sum_words, middles, Finset.sum_filter]
  have h3 : ((middlesS e s p q n).card : ℤ) =
      ∑ w ∈ middles p q n, (if sgnW e (spell (p :: w ++ [q])) = s then (1 : ℤ) else 0) := by
    simp only [middlesS, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [h1, h2, h3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rcases (abs_eq zero_le_one).1 (abs_sgnW e (spell (p :: w ++ [q]))) with hw | hw <;>
    rcases hs with rfl | rfl <;> rw [hw] <;> norm_num

/-- The probability of the excursions from `p` to `q` with the sign `s`. -/
def massS (e : ZMod 2) (s : ℤ) (p q : Fin 5) : ℝ := (returnProb p q + s * signedReturn e p q) / 2

theorem massS_eq (e : ZMod 2) (s : ℤ) (p q : Fin 5) :
    massS e s p q = ((retN p q : ℝ) / 121 - s / 95) / 2 := by
  unfold massS
  rw [returnProb_eq_retN, signedReturn_eq]
  ring

theorem massS_nonneg (e : ZMod 2) (s : ℤ) (hs : s = 1 ∨ s = -1) (p q : Fin 5) :
    0 ≤ massS e s p q := by
  rw [massS_eq]
  unfold retN
  rcases hs with rfl | rfl <;> split_ifs <;> norm_num

/-- The two signs differ by the signed weight `-1/95` of every pair of lines. -/
theorem massS_sub (e : ZMod 2) (p q : Fin 5) : massS e 1 p q - massS e (-1) p q = -1 / 95 := by
  rw [massS_eq, massS_eq]
  push_cast
  ring

theorem card_middlesS_real (e : ZMod 2) (s : ℤ) (hs : s = 1 ∨ s = -1) (p q : Fin 5) (n : ℕ) :
    ((middlesS e s p q n).card : ℝ) = ((retLines p q n : ℝ) + s * (sretLines e p q n : ℝ)) / 2 := by
  have h := two_card_middlesS e s hs p q n
  have h' : (2 : ℝ) * ((middlesS e s p q n).card : ℝ) =
      (retLines p q n : ℝ) + (s : ℝ) * (sretLines e p q n : ℝ) := by
    exact_mod_cast h
  linarith

theorem tsum_card_middlesS (e : ZMod 2) (s : ℤ) (hs : s = 1 ∨ s = -1) (p q : Fin 5) :
    ∑' n : ℕ, ((middlesS e s p q n).card : ℝ≥0∞) * 4⁻¹ ^ (n + 1) =
      ENNReal.ofReal (massS e s p q) := by
  have hsum : HasSum (fun n : ℕ => ((middlesS e s p q n).card : ℝ) / 4 ^ (n + 1))
      (massS e s p q) := by
    have h3 := (((summable_returnProb p q).hasSum).add
      (((summable_signedReturn e p q).hasSum).mul_left (s : ℝ))).div_const 2
    have e1 : (fun n : ℕ => ((middlesS e s p q n).card : ℝ) / 4 ^ (n + 1)) =
        fun n : ℕ => ((retLines p q n : ℝ) / 4 ^ (n + 1) +
          (s : ℝ) * ((sretLines e p q n : ℝ) / 4 ^ (n + 1))) / 2 := by
      funext n
      rw [card_middlesS_real e s hs]
      ring
    rw [e1]
    unfold massS returnProb signedReturn
    exact h3
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum.summable]
  refine tsum_congr fun n => ?_
  rw [ofReal_div_four_pow _ (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- **The excursions by their lines and their signs.** -/
theorem tsum_lines_wt_sgn (e : ZMod 2) (g : Fin 5 → Fin 5 → ℤ → ℝ≥0∞) :
    ∑' x : Exc, g x.first x.last (sgnE e x) * wt x =
      ∑ p, ∑ q, (g p q 1 * ENNReal.ofReal (massS e 1 p q) +
        g p q (-1) * ENNReal.ofReal (massS e (-1) p q)) := by
  rw [tsum_exc]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [← tsum_card_middlesS e 1 (Or.inl rfl), ← tsum_card_middlesS e (-1) (Or.inr rfl),
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine tsum_congr fun n => ?_
  calc _ = ∑ w : ↥(middles p q n), g p q (sgnW e (spell (p :: w.1 ++ [q]))) * 4⁻¹ ^ (n + 1) :=
        Finset.sum_congr rfl fun w _ => rfl
    _ = (∑ w ∈ middles p q n, g p q (sgnW e (spell (p :: w ++ [q])))) * 4⁻¹ ^ (n + 1) := by
        rw [Finset.sum_mul, ← Finset.sum_coe_sort (middles p q n)]
    _ = _ := by
        rw [sum_middles_sgn e p q n (g p q)]
        ring

/-- One excursion after an arrival along `q`, without the closing turn, read with its sign. -/
theorem tsum_leaves_sgn (e : ZMod 2) (h k q : Fin 5) (v : ℤ → Fin 5 → ℝ≥0∞) :
    ∑' x : Exc, (if Leaves h k q x.first then 4⁻¹ * wt x * v (sgnE e x) x.last else 0) =
      ∑ p, (if Leaves h k q p then 4⁻¹ else 0) * ∑ q', (ENNReal.ofReal (massS e 1 p q') * v 1 q' +
        ENNReal.ofReal (massS e (-1) p q') * v (-1) q') := by
  have e1 := tsum_lines_wt_sgn e (fun p q' s => (if Leaves h k q p then (4⁻¹ : ℝ≥0∞) else 0) * v s q')
  have e2 : ∑' x : Exc, (if Leaves h k q x.first then 4⁻¹ * wt x * v (sgnE e x) x.last else 0) =
      ∑' x : Exc, (if Leaves h k q x.first then (4⁻¹ : ℝ≥0∞) else 0) * v (sgnE e x) x.last * wt x := by
    refine tsum_congr fun x => ?_
    split_ifs <;> ring
  rw [e2, e1]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q' _ => ?_
  ring

/-! ## The continuations after an arrival, excursion by excursion -/

theorem contSum_cons (h k q : Fin 5) (F : List Exc → ℝ≥0∞) :
    contSum h k q F = (if q = k then 4⁻¹ * F [] else 0) +
      ∑' y : Exc, if Leaves h k q y.first then
        4⁻¹ * wt y * contSum h k y.last (fun l => F (y :: l)) else 0 := by
  rw [contSum_eq_tsum, tsum_nat_succ, contSumN_zero]
  congr 1
  simp only [contSumN_succ]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun y => ?_
  by_cases hL : Leaves h k q y.first
  · simp only [hL, if_true]
    rw [ENNReal.tsum_mul_left, contSum_eq_tsum]
  · simp only [hL, if_false, tsum_zero]

theorem contSum_mul_left (h k q : Fin 5) (c : ℝ≥0∞) (F : List Exc → ℝ≥0∞) :
    contSum h k q (fun l => c * F l) = c * contSum h k q F := by
  unfold contSum
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun l => ?_
  split_ifs <;> ring

theorem contSum_mono (h k q : Fin 5) (F G : List Exc → ℝ≥0∞) (hFG : ∀ l, F l ≤ G l) :
    contSum h k q F ≤ contSum h k q G := by
  unfold contSum
  refine ENNReal.tsum_le_tsum fun l => ?_
  split_ifs
  · exact mul_le_mul_of_nonneg_left (hFG l) zero_le
  · exact le_refl _

theorem contSum_zero (h k q : Fin 5) : contSum h k q (fun _ => 0) = 0 := by
  unfold contSum
  simp

theorem wordSum_tsum (h k : Fin 5) (F : ℕ → List Exc → ℝ≥0∞) :
    wordSum h k (fun l => ∑' j, F j l) = ∑' j, wordSum h k (F j) := by
  unfold wordSum
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun l => ?_
  split_ifs
  · rw [ENNReal.tsum_mul_left]
  · simp

/-! ## The closed returns at the recorded endpoint -/

/-- The three lines `C` other than the two lines of the reference turn. -/
def InC (h k q : Fin 5) : Prop := q ≠ h ∧ q ≠ k

instance (h k q : Fin 5) : Decidable (InC h k q) := by
  unfold InC
  infer_instance

/-- `L_C`: the number of consecutive first arrivals at the origin along lines of `C`. -/
def lenC (h k : Fin 5) : List Exc → ℕ
  | [] => 0
  | x :: l => if InC h k x.last then lenC h k l + 1 else 0

/-- The event `H_m`: the first `m` arrivals at the origin are along lines of `C`. -/
def HC (h k : Fin 5) (m : ℕ) (l : List Exc) : Prop := m ≤ lenC h k l

theorem HC_zero (h k : Fin 5) (l : List Exc) : HC h k 0 l := Nat.zero_le _

theorem HC_succ_nil (h k : Fin 5) (m : ℕ) : ¬ HC h k (m + 1) [] := by
  simp [HC, lenC]

theorem HC_succ_cons (h k : Fin 5) (m : ℕ) (x : Exc) (l : List Exc) :
    HC h k (m + 1) (x :: l) ↔ InC h k x.last ∧ HC h k m l := by
  unfold HC
  simp only [lenC]
  split_ifs with hx
  · simp [hx]
  · simp [hx]

/-- The indicator of `H_m`. -/
def hInd (h k : Fin 5) (m : ℕ) (l : List Exc) : ℝ≥0∞ := if HC h k m l then 1 else 0

theorem hInd_succ_cons (h k : Fin 5) (m : ℕ) (x : Exc) :
    (fun l => hInd h k (m + 1) (x :: l)) =
      fun l => (if InC h k x.last then 1 else 0) * hInd h k m l := by
  funext l
  unfold hInd
  by_cases hc : InC h k x.last
  · simp [HC_succ_cons, hc]
  · simp [HC_succ_cons, hc]

theorem contSum_hInd_succ (h k q₀ : Fin 5) (m : ℕ) :
    contSum h k q₀ (hInd h k (m + 1)) =
      chainE h k (fun q' => if InC h k q' then contSum h k q' (hInd h k m) else 0) q₀ := by
  rw [contSum_cons, ← tsum_leaves]
  have h0 : hInd h k (m + 1) [] = 0 := by
    unfold hInd
    rw [if_neg (HC_succ_nil h k m)]
  rw [h0, mul_zero, ite_self, zero_add]
  refine tsum_congr fun y => ?_
  by_cases hL : Leaves h k q₀ y.first
  · rw [if_pos hL, if_pos hL, hInd_succ_cons, contSum_mul_left]
    by_cases hc : InC h k y.last <;> simp [hc]
  · rw [if_neg hL, if_neg hL]

theorem chainC_sum : ∀ h k q : Fin 5, h ≠ k → InC h k q →
    ∑ q' : Fin 5, (if InC h k q' then chainN h k q q' else 0) = 292 := by
  decide +kernel

theorem retC_sum : ∀ h k : Fin 5, h ≠ k → ∑ q : Fin 5, (if InC h k q then retN h q else 0) = 75 := by
  decide +kernel

/-- After an arrival along a line of `C`, the next `m` arrivals are along lines of `C` with the
probability `(73/121)^m`. -/
theorem contSum_hInd (h k : Fin 5) (hk : h ≠ k) (m : ℕ) :
    ∀ q₀, InC h k q₀ → contSum h k q₀ (hInd h k m) = ENNReal.ofReal ((73 / 121 : ℝ) ^ m) := by
  induction m with
  | zero =>
    intro q₀ _
    have e : hInd h k 0 = fun _ => 1 := by
      funext l
      unfold hInd
      rw [if_pos (HC_zero h k l)]
    rw [e, contSum_one h k hk, pow_zero, ENNReal.ofReal_one]
  | succ m ih =>
    intro q₀ hq₀
    rw [contSum_hInd_succ]
    unfold chainE
    have e : ∀ q', ENNReal.ofReal (chainR h k q₀ q') *
        (if InC h k q' then contSum h k q' (hInd h k m) else 0) =
        ENNReal.ofReal ((if InC h k q' then chainR h k q₀ q' else 0) * (73 / 121 : ℝ) ^ m) := by
      intro q'
      by_cases hq : InC h k q'
      · rw [if_pos hq, if_pos hq, ih q' hq, ← ENNReal.ofReal_mul (chainR_nonneg h k q₀ q')]
      · rw [if_neg hq, if_neg hq, mul_zero, zero_mul, ENNReal.ofReal_zero]
    rw [Finset.sum_congr rfl fun q' _ => e q', ← ENNReal.ofReal_sum_of_nonneg]
    · congr 1
      rw [← Finset.sum_mul]
      have h1 : ∑ q' : Fin 5, (if InC h k q' then chainR h k q₀ q' else 0) = 73 / 121 := by
        have e2 : ∀ q' : Fin 5, (if InC h k q' then chainR h k q₀ q' else 0) =
            ((if InC h k q' then chainN h k q₀ q' else 0 : ℕ) : ℝ) / 484 := by
          intro q'
          unfold chainR
          split_ifs <;> simp
        rw [Finset.sum_congr rfl fun q' _ => e2 q', ← Finset.sum_div, ← Nat.cast_sum,
          chainC_sum h k q₀ hk hq₀]
        norm_num
      rw [h1, pow_succ]
      ring
    · intro q' _
      split_ifs
      · exact mul_nonneg (chainR_nonneg h k q₀ q') (by positivity)
      · simp

/-- **`Pr(H_{m+1}) = (75/121) (73/121)^m`.** -/
theorem wordSum_hInd (h k : Fin 5) (hk : h ≠ k) (m : ℕ) :
    wordSum h k (hInd h k (m + 1)) = ENNReal.ofReal (75 / 121 * (73 / 121 : ℝ) ^ m) := by
  rw [wordSum_eq]
  have e : ∀ x : Exc, (if x.first = h then
      wt x * contSum h k x.last (fun l => hInd h k (m + 1) (x :: l)) else 0) =
      (fun p q => if p = h then (if InC h k q then ENNReal.ofReal ((73 / 121 : ℝ) ^ m) else 0)
        else 0) x.first x.last * wt x := by
    intro x
    rw [hInd_succ_cons, contSum_mul_left]
    by_cases hx : x.first = h
    · by_cases hc : InC h k x.last
      · simp only [hx, hc, eq_self_iff_true, if_true, one_mul, contSum_hInd h k hk m x.last hc]
        ring
      · simp only [hx, hc, eq_self_iff_true, if_true, if_false, zero_mul, mul_zero]
    · simp only [hx, if_false, zero_mul]
  rw [tsum_congr e, tsum_lines_wt (fun p q => if p = h then
    (if InC h k q then ENNReal.ofReal ((73 / 121 : ℝ) ^ m) else 0) else 0)]
  rw [Finset.sum_eq_single h (fun b _ hb => by simp [hb]) (by simp)]
  simp only [eq_self_iff_true, if_true]
  have e2 : ∀ q : Fin 5, (if InC h k q then ENNReal.ofReal ((73 / 121 : ℝ) ^ m) else 0) *
      ENNReal.ofReal (returnProb h q) =
      ENNReal.ofReal ((if InC h k q then returnProb h q else 0) * (73 / 121 : ℝ) ^ m) := by
    intro q
    by_cases hq : InC h k q
    · rw [if_pos hq, if_pos hq,
        ← ENNReal.ofReal_mul (pow_nonneg (show (0 : ℝ) ≤ 73 / 121 by norm_num) m)]
      congr 1
      ring
    · rw [if_neg hq, if_neg hq, zero_mul, zero_mul, ENNReal.ofReal_zero]
  rw [Finset.sum_congr rfl fun q _ => e2 q, ← ENNReal.ofReal_sum_of_nonneg, ← Finset.sum_mul]
  · congr 1
    have h1 : ∑ q : Fin 5, (if InC h k q then returnProb h q else 0) = 75 / 121 := by
      have e3 : ∀ q : Fin 5, (if InC h k q then returnProb h q else 0) =
          ((if InC h k q then retN h q else 0 : ℕ) : ℝ) / 121 := by
        intro q
        rw [returnProb_eq_retN]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl fun q _ => e3 q, ← Finset.sum_div, ← Nat.cast_sum, retC_sum h k hk]
      norm_num
    rw [h1]
  · intro q _
    split_ifs
    · exact mul_nonneg (returnProb_nonneg' h q) (by positivity)
    · simp

/-- The weight `c_m` given to the closed returns of `m` arrivals on `C`. -/
def cW (m : ℕ) : ℝ := (121 / 125) * (363 / 365) ^ (m - 1)

/-- **The closed returns are matched at each length**: `c_m Pr(H_m) = (3/5)^m`. -/
theorem cW_mul_prob (m : ℕ) : cW (m + 1) * (75 / 121 * (73 / 121 : ℝ) ^ m) = (3 / 5) ^ (m + 1) := by
  unfold cW
  rw [Nat.add_sub_cancel]
  have h1 : (363 / 365 : ℝ) ^ m * (73 / 121) ^ m = (3 / 5) ^ m := by
    rw [← mul_pow]
    norm_num
  calc (121 / 125 : ℝ) * (363 / 365) ^ m * (75 / 121 * (73 / 121) ^ m)
      = (121 / 125 * (75 / 121)) * ((363 / 365 : ℝ) ^ m * (73 / 121) ^ m) := by ring
    _ = (3 / 5) ^ (m + 1) := by
        rw [h1, pow_succ]
        ring

/-- **The closed returns at the recorded endpoint**: `X = ∑_{m=1}^{L_C} c_m / m`. -/
def readX (h k : Fin 5) (l : List Exc) : ℝ :=
  ∑ j ∈ Finset.range (lenC h k l), cW (j + 1) / ((j : ℝ) + 1)

theorem readX_nonneg (h k : Fin 5) (l : List Exc) : 0 ≤ readX h k l := by
  unfold readX cW
  positivity

theorem ofReal_readX (h k : Fin 5) (l : List Exc) :
    ENNReal.ofReal (readX h k l) =
      ∑' j : ℕ, hInd h k (j + 1) l * ENNReal.ofReal (cW (j + 1) / ((j : ℝ) + 1)) := by
  unfold readX
  rw [ENNReal.ofReal_sum_of_nonneg (s := Finset.range (lenC h k l))
      (f := fun j : ℕ => cW (j + 1) / ((j : ℝ) + 1)) (fun j _ => by unfold cW; positivity),
    tsum_eq_sum (s := Finset.range (lenC h k l))]
  · refine Finset.sum_congr rfl fun j hj => ?_
    unfold hInd HC
    rw [if_pos (show j + 1 ≤ lenC h k l from Finset.mem_range.1 hj), one_mul]
  · intro j hj
    unfold hInd HC
    rw [if_neg (show ¬ (j + 1 ≤ lenC h k l) from fun h' => hj (Finset.mem_range.2 h')), zero_mul]

/-- **The mean closed returns: `E X = ∑ (3/5)^m / m = ln (5/2)`.** -/
theorem wordSum_readX (h k : Fin 5) (hk : h ≠ k) :
    wordSum h k (fun l => ENNReal.ofReal (readX h k l)) = ENNReal.ofReal (Real.log (5 / 2)) := by
  simp only [ofReal_readX]
  rw [wordSum_tsum]
  have e : ∀ j : ℕ, wordSum h k (fun l => hInd h k (j + 1) l *
      ENNReal.ofReal (cW (j + 1) / ((j : ℝ) + 1))) =
      ENNReal.ofReal ((3 / 5 : ℝ) ^ (j + 1) / ((j : ℝ) + 1)) := by
    intro j
    have e1 : (fun l => hInd h k (j + 1) l * ENNReal.ofReal (cW (j + 1) / ((j : ℝ) + 1))) =
        fun l => ENNReal.ofReal (cW (j + 1) / ((j : ℝ) + 1)) * hInd h k (j + 1) l := by
      funext l
      ring
    rw [e1, wordSum_const_mul, wordSum_hInd h k hk j,
      ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ cW (j + 1) / ((j : ℝ) + 1) by unfold cW; positivity)]
    congr 1
    rw [div_mul_eq_mul_div, cW_mul_prob]
  simp only [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hasSum_closed_returns.summable,
    hasSum_closed_returns.tsum_eq]

/-! ## The signed readings of the turn and of its field -/

/-- The signed reading of a prescribed sequence of arrival lines `q₁, …, q_m` at the origin: the product
of the signs of the first `m` excursions if they arrive along `q₁, …, q_m` in this order, and `0`
otherwise. It is closed (the first return ends with them) or open (any continuation). -/
def prefSgn (e : ZMod 2) (closed : Bool) : List (Fin 5) → List Exc → ℤ
  | [], [] => 1
  | [], _ :: _ => if closed then 0 else 1
  | _ :: _, [] => 0
  | q :: qs, x :: l => if x.last = q then sgnE e x * prefSgn e closed qs l else 0

theorem prefSgn_cases (e : ZMod 2) (c : Bool) :
    ∀ (qs : List (Fin 5)) (l : List Exc),
      prefSgn e c qs l = 1 ∨ prefSgn e c qs l = 0 ∨ prefSgn e c qs l = -1
  | [], [] => by simp [prefSgn]
  | [], _ :: _ => by cases c <;> simp [prefSgn]
  | _ :: _, [] => by simp [prefSgn]
  | q :: qs, x :: l => by
    simp only [prefSgn]
    split_ifs
    · rcases prefSgn_cases e c qs l with h1 | h1 | h1 <;> rcases sgnE_cases e x with hx | hx <;>
        rw [h1, hx] <;> norm_num
    · simp

theorem prefSgn_true (e : ZMod 2) : ∀ (qs : List (Fin 5)) (l : List Exc),
    prefSgn e true qs l = if l.map Exc.last = qs then (l.map (sgnE e)).prod else 0
  | [], [] => by simp [prefSgn]
  | [], x :: l => by simp [prefSgn]
  | q :: qs, [] => by simp [prefSgn]
  | q :: qs, x :: l => by
    simp only [prefSgn, prefSgn_true e qs l, List.map_cons, List.cons.injEq, List.prod_cons]
    by_cases hx : x.last = q
    · by_cases hl : l.map Exc.last = qs <;> simp [hx, hl]
    · simp [hx]

theorem prefSgn_false (e : ZMod 2) : ∀ (qs : List (Fin 5)) (l : List Exc),
    prefSgn e false qs l = if (l.take qs.length).map Exc.last = qs then
      ((l.take qs.length).map (sgnE e)).prod else 0
  | [], [] => by simp [prefSgn]
  | [], x :: l => by simp [prefSgn]
  | q :: qs, [] => by simp [prefSgn]
  | q :: qs, x :: l => by
    simp only [prefSgn, prefSgn_false e qs l, List.length_cons, List.take_succ_cons, List.map_cons,
      List.cons.injEq, List.prod_cons]
    by_cases hx : x.last = q
    · by_cases hl : (l.take qs.length).map Exc.last = qs <;> simp [hx, hl]
    · simp [hx]

/-- The part of the signed reading with the sign `s`. -/
def prefPart (e : ZMod 2) (c : Bool) (s : ℤ) (qs : List (Fin 5)) (l : List Exc) : ℝ≥0∞ :=
  if prefSgn e c qs l = s then 1 else 0

theorem prefPart_cons (e : ZMod 2) (c : Bool) (s : ℤ) (q : Fin 5) (qs : List (Fin 5)) (x : Exc)
    (l : List Exc) (hs : s ≠ 0) :
    prefPart e c s (q :: qs) (x :: l) =
      if x.last = q then prefPart e c (sgnE e x * s) qs l else 0 := by
  unfold prefPart
  by_cases hq : x.last = q
  · have hP0 : prefSgn e c (q :: qs) (x :: l) = sgnE e x * prefSgn e c qs l := by
      simp only [prefSgn, if_pos hq]
    rw [hP0, if_pos hq]
    rcases sgnE_cases e x with hx | hx
    · rw [hx, one_mul, one_mul]
    · rw [hx]
      by_cases hP : prefSgn e c qs l = -1 * s
      · rw [if_pos hP, if_pos (show -1 * prefSgn e c qs l = s by rw [hP]; ring)]
      · rw [if_neg hP, if_neg (show ¬ (-1 * prefSgn e c qs l = s) from
          fun h' => hP (by linarith))]
  · have hP0 : prefSgn e c (q :: qs) (x :: l) = 0 := by
      simp only [prefSgn, if_neg hq]
    rw [hP0, if_neg hq, if_neg (Ne.symm hs)]

theorem contSum_prefPart_tail (e : ZMod 2) (c : Bool) (s : ℤ) (hs : s ≠ 0) (h k q : Fin 5)
    (qs : List (Fin 5)) (y : Exc) :
    contSum h k y.last (fun l => prefPart e c s (q :: qs) (y :: l)) =
      if y.last = q then contSum h k q (prefPart e c (sgnE e y * s) qs) else 0 := by
  simp only [prefPart_cons e c s q qs y _ hs]
  by_cases hy : y.last = q
  · simp only [hy, eq_self_iff_true, if_true]
  · simp only [hy, if_false]
    exact contSum_zero h k y.last

theorem contSum_prefPart_cons (e : ZMod 2) (c : Bool) (s : ℤ) (hs : s ≠ 0) (h k q₀ q : Fin 5)
    (qs : List (Fin 5)) :
    contSum h k q₀ (prefPart e c s (q :: qs)) =
      ∑ p, (if Leaves h k q₀ p then 4⁻¹ else 0) *
        (ENNReal.ofReal (massS e 1 p q) * contSum h k q (prefPart e c s qs) +
          ENNReal.ofReal (massS e (-1) p q) * contSum h k q (prefPart e c (-s) qs)) := by
  have h0 : prefPart e c s (q :: qs) [] = 0 := by
    simp [prefPart, prefSgn, hs, Ne.symm hs]
  have e2 : (∑' y : Exc, if Leaves h k q₀ y.first then 4⁻¹ * wt y *
      contSum h k y.last (fun l => prefPart e c s (q :: qs) (y :: l)) else 0) =
      ∑' y : Exc, if Leaves h k q₀ y.first then 4⁻¹ * wt y *
        (if y.last = q then contSum h k q (prefPart e c (sgnE e y * s) qs) else 0) else 0 :=
    tsum_congr fun y => by rw [contSum_prefPart_tail e c s hs h k q qs y]
  rw [contSum_cons, h0, mul_zero, ite_self, zero_add, e2,
    tsum_leaves_sgn e h k q₀
      (fun σ q' => if q' = q then contSum h k q (prefPart e c (σ * s) qs) else 0)]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  rw [Finset.sum_add_distrib]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, one_mul, neg_one_mul]

theorem contSum_prefPart_le (e : ZMod 2) (c : Bool) (s : ℤ) (h k : Fin 5) (hk : h ≠ k) (q : Fin 5)
    (qs : List (Fin 5)) : contSum h k q (prefPart e c s qs) ≤ 1 := by
  calc contSum h k q (prefPart e c s qs) ≤ contSum h k q (fun _ => 1) :=
        contSum_mono h k q _ _ fun l => by unfold prefPart; split_ifs <;> simp
    _ = 1 := contSum_one h k hk q

theorem contSum_prefPart_ne_top (e : ZMod 2) (c : Bool) (s : ℤ) (h k : Fin 5) (hk : h ≠ k)
    (q : Fin 5) (qs : List (Fin 5)) : contSum h k q (prefPart e c s qs) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (contSum_prefPart_le e c s h k hk q qs)

theorem toReal_contSum_prefPart_cons (e : ZMod 2) (c : Bool) (s : ℤ) (hs : s ≠ 0) (h k : Fin 5)
    (hk : h ≠ k) (q₀ q : Fin 5) (qs : List (Fin 5)) :
    (contSum h k q₀ (prefPart e c s (q :: qs))).toReal =
      ∑ p, (if Leaves h k q₀ p then (1 / 4 : ℝ) else 0) *
        (massS e 1 p q * (contSum h k q (prefPart e c s qs)).toReal +
          massS e (-1) p q * (contSum h k q (prefPart e c (-s) qs)).toReal) := by
  have hA := contSum_prefPart_ne_top e c s h k hk q qs
  have hB := contSum_prefPart_ne_top e c (-s) h k hk q qs
  rw [contSum_prefPart_cons e c s hs h k q₀ q qs, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (massS_nonneg e 1 (Or.inl rfl) p q),
      ENNReal.toReal_ofReal (massS_nonneg e (-1) (Or.inr rfl) p q)]
    congr 1
    split_ifs <;> norm_num
  · intro p _
    refine ENNReal.mul_ne_top (by split_ifs <;> simp) (ENNReal.add_ne_top.2 ⟨?_, ?_⟩)
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB

/-- The signed sum, over the continuations after an arrival along `q₀`, of the signed reading of the
prescribed arrival lines `qs`. -/
def prefDiff (e : ZMod 2) (c : Bool) (h k q₀ : Fin 5) (qs : List (Fin 5)) : ℝ :=
  (contSum h k q₀ (prefPart e c 1 qs)).toReal - (contSum h k q₀ (prefPart e c (-1) qs)).toReal

/-- The number of departures after an arrival at the origin along `q`, without the closing turn. -/
def nLeaves (h k q : Fin 5) : ℕ := ∑ p : Fin 5, if Leaves h k q p then 1 else 0

/-- `4 ^ (m + 1)` times the absolute weight of `m` further prescribed arrival lines after an arrival
along `q₀` (open or closed). -/
def valN (c : Bool) (h k : Fin 5) : Fin 5 → List (Fin 5) → ℕ
  | q₀, [] => if c then (if q₀ = k then 1 else 0) else 4
  | q₀, q :: qs => nLeaves h k q₀ * valN c h k q qs

theorem nLeaves_real (h k q₀ : Fin 5) :
    ∑ p : Fin 5, (if Leaves h k q₀ p then (1 / 4 : ℝ) else 0) = (nLeaves h k q₀ : ℝ) / 4 := by
  unfold nLeaves
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

theorem prefDiff_eq (e : ZMod 2) (c : Bool) (h k : Fin 5) (hk : h ≠ k) :
    ∀ (qs : List (Fin 5)) (q₀ : Fin 5), prefDiff e c h k q₀ qs =
      (-1 / 95 : ℝ) ^ qs.length * (valN c h k q₀ qs : ℝ) / 4 ^ (qs.length + 1)
  | [], q₀ => by
    unfold prefDiff
    have hneg : prefPart e c (-1) [] = fun _ => 0 := by
      funext l
      unfold prefPart
      cases l <;> cases c <;> norm_num [prefSgn]
    rw [hneg, contSum_zero, ENNReal.toReal_zero, sub_zero]
    cases c
    · have hpos : prefPart e false 1 [] = fun _ => 1 := by
        funext l
        unfold prefPart
        cases l <;> simp [prefSgn]
      rw [hpos, contSum_one h k hk q₀]
      norm_num [valN]
    · have hpos : contSum h k q₀ (prefPart e true 1 []) = if q₀ = k then 4⁻¹ else 0 := by
        rw [contSum_cons]
        have h1 : prefPart e true 1 [] [] = 1 := by simp [prefPart, prefSgn]
        have h2 : ∀ y : Exc, contSum h k y.last (fun l => prefPart e true 1 [] (y :: l)) = 0 := by
          intro y
          have h3 : (fun l => prefPart e true 1 [] (y :: l)) = fun _ => 0 := by
            funext l
            simp [prefPart, prefSgn]
          rw [h3, contSum_zero]
        simp only [h1, h2, mul_one, mul_zero, ite_self, tsum_zero, add_zero]
      rw [hpos]
      by_cases hq : q₀ = k
      · norm_num [valN, hq]
      · norm_num [valN, hq]
  | q :: qs, q₀ => by
    have ih := prefDiff_eq e c h k hk qs q
    unfold prefDiff at ih ⊢
    rw [toReal_contSum_prefPart_cons e c 1 one_ne_zero h k hk q₀ q qs,
      toReal_contSum_prefPart_cons e c (-1) (by norm_num) h k hk q₀ q qs, neg_neg,
      ← Finset.sum_sub_distrib]
    have e3 : ∀ p : Fin 5,
        (if Leaves h k q₀ p then (1 / 4 : ℝ) else 0) *
          (massS e 1 p q * (contSum h k q (prefPart e c 1 qs)).toReal +
            massS e (-1) p q * (contSum h k q (prefPart e c (-1) qs)).toReal) -
        (if Leaves h k q₀ p then (1 / 4 : ℝ) else 0) *
          (massS e 1 p q * (contSum h k q (prefPart e c (-1) qs)).toReal +
            massS e (-1) p q * (contSum h k q (prefPart e c 1 qs)).toReal) =
        (if Leaves h k q₀ p then (1 / 4 : ℝ) else 0) * ((-1 / 95) *
          ((contSum h k q (prefPart e c 1 qs)).toReal -
            (contSum h k q (prefPart e c (-1) qs)).toReal)) := by
      intro p
      rw [← massS_sub e p q]
      ring
    rw [Finset.sum_congr rfl fun p _ => e3 p, ← Finset.sum_mul, nLeaves_real, ih]
    simp only [valN, List.length_cons, Nat.cast_mul]
    ring

theorem wordSum_prefPart_cons (e : ZMod 2) (c : Bool) (s : ℤ) (hs : s ≠ 0) (h k q : Fin 5)
    (qs : List (Fin 5)) :
    wordSum h k (prefPart e c s (q :: qs)) =
      ENNReal.ofReal (massS e 1 h q) * contSum h k q (prefPart e c s qs) +
        ENNReal.ofReal (massS e (-1) h q) * contSum h k q (prefPart e c (-s) qs) := by
  rw [wordSum_eq]
  have e1 : ∀ x : Exc, (if x.first = h then wt x *
      contSum h k x.last (fun l => prefPart e c s (q :: qs) (x :: l)) else 0) =
      (fun (p q' : Fin 5) (σ : ℤ) => if p = h then
        (if q' = q then contSum h k q (prefPart e c (σ * s) qs) else 0) else 0)
        x.first x.last (sgnE e x) * wt x := by
    intro x
    rw [contSum_prefPart_tail e c s hs h k q qs x]
    by_cases hx : x.first = h
    · simp only [hx, eq_self_iff_true, if_true]
      ring
    · simp only [hx, if_false, zero_mul]
  rw [tsum_congr e1, tsum_lines_wt_sgn e (fun (p q' : Fin 5) (σ : ℤ) => if p = h then
      (if q' = q then contSum h k q (prefPart e c (σ * s) qs) else 0) else 0)]
  rw [Finset.sum_eq_single h (fun b _ hb => by simp [hb]) (by simp)]
  simp only [eq_self_iff_true, if_true, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, one_mul, neg_one_mul]
  ring

/-- The signed mean of a prescribed sequence of arrival lines at the origin. -/
theorem toReal_wordSum_prefPart (e : ZMod 2) (c : Bool) (h k : Fin 5) (hk : h ≠ k) (q : Fin 5)
    (qs : List (Fin 5)) :
    (wordSum h k (prefPart e c 1 (q :: qs))).toReal -
        (wordSum h k (prefPart e c (-1) (q :: qs))).toReal =
      (-1 / 95) * prefDiff e c h k q qs := by
  have hA := contSum_prefPart_ne_top e c 1 h k hk q qs
  have hB := contSum_prefPart_ne_top e c (-1) h k hk q qs
  rw [wordSum_prefPart_cons e c 1 one_ne_zero h k q qs,
    wordSum_prefPart_cons e c (-1) (by norm_num) h k q qs, neg_neg,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB),
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (massS_nonneg e 1 (Or.inl rfl) h q),
    ENNReal.toReal_ofReal (massS_nonneg e (-1) (Or.inr rfl) h q)]
  unfold prefDiff
  rw [← massS_sub e h q]
  ring

/-! ## Means of readings that are signs -/

theorem wordSum_le_one (h k : Fin 5) (hk : h ≠ k) (F : List Exc → ℝ≥0∞) (hF : ∀ l, F l ≤ 1) :
    wordSum h k F ≤ 1 := by
  calc wordSum h k F ≤ wordSum h k (fun _ => 1) := by
        unfold wordSum
        refine ENNReal.tsum_le_tsum fun l => ?_
        split_ifs
        · exact mul_le_mul_of_nonneg_left (hF l) zero_le
        · exact le_refl _
    _ = 1 := wordSum_one h k hk

theorem integral_indicator (h k : Fin 5) (hk : h ≠ k) (P : List Exc → Prop) [DecidablePred P] :
    MeasureTheory.Integrable (fun ω : Word h k => if P ω.1 then (1 : ℝ) else 0)
        (returnPMF h k hk).toMeasure ∧
      ∫ ω, (if P ω.1 then (1 : ℝ) else 0) ∂(returnPMF h k hk).toMeasure =
        (wordSum h k (fun l => if P l then 1 else 0)).toReal := by
  have hle := wordSum_le_one h k hk (fun l => if P l then 1 else 0)
    (fun l => by by_cases hP : P l <;> simp [hP])
  have hne : wordSum h k (fun l => if P l then 1 else 0) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top hle
  refine integral_return_of_nonneg h k hk (fun l => if P l then (1 : ℝ) else 0)
    (fun l => by by_cases hP : P l <;> simp [hP]) _ ENNReal.toReal_nonneg ?_
  rw [ENNReal.ofReal_toReal hne]
  unfold wordSum
  refine tsum_congr fun l => ?_
  by_cases hP : P l <;> simp [hP]

theorem integral_signed (h k : Fin 5) (hk : h ≠ k) (f : List Exc → ℤ)
    (hf : ∀ l, f l = 1 ∨ f l = 0 ∨ f l = -1) :
    MeasureTheory.Integrable (fun ω : Word h k => (f ω.1 : ℝ)) (returnPMF h k hk).toMeasure ∧
      ∫ ω, (f ω.1 : ℝ) ∂(returnPMF h k hk).toMeasure =
        (wordSum h k (fun l => if f l = 1 then 1 else 0)).toReal -
          (wordSum h k (fun l => if f l = -1 then 1 else 0)).toReal := by
  obtain ⟨i1, e1⟩ := integral_indicator h k hk (fun l => f l = 1)
  obtain ⟨i2, e2⟩ := integral_indicator h k hk (fun l => f l = -1)
  have hfe : (fun ω : Word h k => (f ω.1 : ℝ)) =
      fun ω => (if f ω.1 = 1 then (1 : ℝ) else 0) - (if f ω.1 = -1 then (1 : ℝ) else 0) := by
    funext ω
    rcases hf ω.1 with h1 | h1 | h1 <;> rw [h1] <;> norm_num
  rw [hfe]
  exact ⟨i1.sub i2, by rw [MeasureTheory.integral_sub i1 i2, e1, e2]⟩

/-- **The signed mean of prescribed arrival lines**: `(-1/95)^m` times the weight of the departures in
between (and of the closing turn, for a closed reading). -/
theorem integral_prefSgn (e : ZMod 2) (c : Bool) (h k : Fin 5) (hk : h ≠ k) (q : Fin 5)
    (qs : List (Fin 5)) :
    MeasureTheory.Integrable (fun ω : Word h k => (prefSgn e c (q :: qs) ω.1 : ℝ))
        (returnPMF h k hk).toMeasure ∧
      ∫ ω, (prefSgn e c (q :: qs) ω.1 : ℝ) ∂(returnPMF h k hk).toMeasure =
        (-1 / 95 : ℝ) ^ (qs.length + 1) * (valN c h k q qs : ℝ) / 4 ^ (qs.length + 1) := by
  obtain ⟨hi, he⟩ := integral_signed h k hk (prefSgn e c (q :: qs)) (prefSgn_cases e c (q :: qs))
  refine ⟨hi, ?_⟩
  rw [he]
  have e1 : (fun l => if prefSgn e c (q :: qs) l = 1 then (1 : ℝ≥0∞) else 0) =
      prefPart e c 1 (q :: qs) := rfl
  have e2 : (fun l => if prefSgn e c (q :: qs) l = -1 then (1 : ℝ≥0∞) else 0) =
      prefPart e c (-1) (q :: qs) := rfl
  rw [e1, e2, toReal_wordSum_prefPart e c h k hk q qs, prefDiff_eq e c h k hk qs q]
  ring

/-- The weight of a prescribed sequence of arrival lines. -/
def wv (c : Bool) (h k : Fin 5) : List (Fin 5) → ℕ
  | [] => 0
  | q :: qs => valN c h k q qs

theorem integral_prefSgn' (e : ZMod 2) (c : Bool) (h k : Fin 5) (hk : h ≠ k) (qs : List (Fin 5))
    (n : ℕ) (hn : qs.length = n + 1) :
    MeasureTheory.Integrable (fun ω : Word h k => (prefSgn e c qs ω.1 : ℝ))
        (returnPMF h k hk).toMeasure ∧
      ∫ ω, (prefSgn e c qs ω.1 : ℝ) ∂(returnPMF h k hk).toMeasure =
        (-1 / 95 : ℝ) ^ (n + 1) * (wv c h k qs : ℝ) / 4 ^ (n + 1) := by
  cases qs with
  | nil => simp at hn
  | cons q qs =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hn
    rw [← hn]
    exact integral_prefSgn e c h k hk q qs

theorem sum_words_succ {β : Type*} [AddCommMonoid β] (n : ℕ) (f : List (Fin 5) → β) :
    ∑ w ∈ words (n + 1), f w = ∑ q : Fin 5, ∑ w ∈ words n, f (q :: w) := by
  rw [words, Finset.sum_image, Finset.sum_product]
  intro x _ y _ hxy
  exact Prod.ext (List.cons.inj hxy).1 (List.cons.inj hxy).2

theorem words_zero : words 0 = {[]} := by
  rw [words]

theorem prod_sgnE_cases (e : ZMod 2) :
    ∀ l : List Exc, (l.map (sgnE e)).prod = 1 ∨ (l.map (sgnE e)).prod = -1
  | [] => by simp
  | x :: l => by
    rw [List.map_cons, List.prod_cons]
    rcases sgnE_cases e x with hx | hx <;> rcases prod_sgnE_cases e l with hl | hl <;>
      rw [hx, hl] <;> norm_num

/-- The words of five distinct arrival lines. -/
def S5 : Finset (List (Fin 5)) := (words 5).filter List.Nodup

/-- `Σ₅ 1_{D₅}`: the product of the signs of the excursions of a first return made of five excursions
whose arrival lines are distinct (on a first return the fifth arrival is then along `k`, and the
departure along `h` that follows closes it). -/
def sig5 (e : ZMod 2) (l : List Exc) : ℤ :=
  if l.length = 5 ∧ (l.map Exc.last).Nodup then (l.map (sgnE e)).prod else 0

theorem sig5_eq_sum (e : ZMod 2) (l : List Exc) : sig5 e l = ∑ qs ∈ S5, prefSgn e true qs l := by
  simp only [prefSgn_true]
  rw [Finset.sum_ite_eq]
  unfold sig5 S5
  by_cases hc : l.length = 5 ∧ (l.map Exc.last).Nodup
  · rw [if_pos hc, if_pos]
    rw [Finset.mem_filter, mem_words, List.length_map]
    exact hc
  · rw [if_neg hc, if_neg]
    rw [Finset.mem_filter, mem_words, List.length_map]
    exact hc

theorem count5 : ∀ h k : Fin 5, h ≠ k →
    (∑ q1 : Fin 5, ∑ q2 : Fin 5, ∑ q3 : Fin 5, ∑ q4 : Fin 5, ∑ q5 : Fin 5,
      if [q1, q2, q3, q4, q5].Nodup then wv true h k [q1, q2, q3, q4, q5] else 0) = 6144 := by
  decide +kernel

theorem sum_S5 (h k : Fin 5) (hk : h ≠ k) : ∑ qs ∈ S5, (wv true h k qs : ℝ) = 6144 := by
  have e : ∑ qs ∈ S5, (wv true h k qs : ℝ) =
      ((∑ qs ∈ words 5, if qs.Nodup then wv true h k qs else 0 : ℕ) : ℝ) := by
    rw [S5, Finset.sum_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun qs _ => ?_
    split_ifs <;> simp
  rw [e]
  simp only [sum_words_succ, words_zero, Finset.sum_singleton]
  exact_mod_cast count5 h k hk

/-- **`E[Σ₅ 1_{D₅}] = (4!/4) (-1/95)^5`.** -/
theorem integral_sig5 (e : ZMod 2) (h k : Fin 5) (hk : h ≠ k) :
    MeasureTheory.Integrable (fun ω : Word h k => (sig5 e ω.1 : ℝ)) (returnPMF h k hk).toMeasure ∧
      ∫ ω, (sig5 e ω.1 : ℝ) ∂(returnPMF h k hk).toMeasure = 24 / 4 * (-1 / 95) ^ 5 := by
  have hint : ∀ qs ∈ S5, MeasureTheory.Integrable (fun ω : Word h k => (prefSgn e true qs ω.1 : ℝ))
      (returnPMF h k hk).toMeasure ∧
      ∫ ω, (prefSgn e true qs ω.1 : ℝ) ∂(returnPMF h k hk).toMeasure =
        (-1 / 95 : ℝ) ^ 5 * (wv true h k qs : ℝ) / 4 ^ 5 := by
    intro qs hqs
    exact integral_prefSgn' e true h k hk qs 4 (mem_words.1 (Finset.mem_filter.1 hqs).1)
  have hf : (fun ω : Word h k => (sig5 e ω.1 : ℝ)) =
      fun ω => ∑ qs ∈ S5, (prefSgn e true qs ω.1 : ℝ) := by
    funext ω
    rw [sig5_eq_sum, Int.cast_sum]
  rw [hf]
  refine ⟨MeasureTheory.integrable_finset_sum _ fun qs hqs => (hint qs hqs).1, ?_⟩
  rw [MeasureTheory.integral_finset_sum _ fun qs hqs => (hint qs hqs).1,
    Finset.sum_congr rfl fun qs hqs => (hint qs hqs).2, ← Finset.sum_div, ← Finset.mul_sum,
    sum_S5 h k hk]
  norm_num

/-- A triple of arrival lines that permutes `C`. -/
def PermC (h k : Fin 5) (t : List (Fin 5)) : Prop := t.length = 3 ∧ t.Nodup ∧ ∀ q ∈ t, InC h k q

instance (h k : Fin 5) (t : List (Fin 5)) : Decidable (PermC h k t) := by
  unfold PermC
  infer_instance

/-- The words of six arrival lines whose two triples permute `C`. -/
def S33 (h k : Fin 5) : Finset (List (Fin 5)) :=
  (words 6).filter fun qs => PermC h k (qs.take 3) ∧ PermC h k (qs.drop 3)

/-- `Σ₆ 1_{D₃₃}`: the product of the signs of the first six excursions of a first return, when each of
the first two triples of its arrival lines permutes `C`. -/
def sig33 (e : ZMod 2) (h k : Fin 5) (l : List Exc) : ℤ :=
  if ((l.take 6).map Exc.last).length = 6 ∧ PermC h k (((l.take 6).map Exc.last).take 3) ∧
      PermC h k (((l.take 6).map Exc.last).drop 3) then ((l.take 6).map (sgnE e)).prod else 0

theorem sig33_eq_sum (e : ZMod 2) (h k : Fin 5) (l : List Exc) :
    sig33 e h k l = ∑ qs ∈ S33 h k, prefSgn e false qs l := by
  have e1 : ∀ qs ∈ S33 h k, prefSgn e false qs l =
      if (l.take 6).map Exc.last = qs then ((l.take 6).map (sgnE e)).prod else 0 := by
    intro qs hqs
    have hlen : qs.length = 6 := mem_words.1 (Finset.mem_filter.1 hqs).1
    rw [prefSgn_false, hlen]
  rw [Finset.sum_congr rfl e1, Finset.sum_ite_eq]
  unfold sig33 S33
  by_cases hc : ((l.take 6).map Exc.last).length = 6 ∧
      PermC h k (((l.take 6).map Exc.last).take 3) ∧ PermC h k (((l.take 6).map Exc.last).drop 3)
  · rw [if_pos hc, if_pos]
    rw [Finset.mem_filter, mem_words]
    exact hc
  · rw [if_neg hc, if_neg]
    rw [Finset.mem_filter, mem_words]
    exact hc

theorem count3 : ∀ h k : Fin 5, h ≠ k →
    (∑ q1 : Fin 5, ∑ q2 : Fin 5, ∑ q3 : Fin 5, if PermC h k [q1, q2, q3] then 1 else 0 : ℕ) = 6 := by
  decide +kernel

theorem card_S33 (h k : Fin 5) (hk : h ≠ k) : (S33 h k).card = 36 := by
  rw [S33, Finset.card_filter]
  simp only [sum_words_succ, words_zero, Finset.sum_singleton, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero]
  have e : ∀ q1 q2 q3 q4 q5 q6 : Fin 5,
      (if PermC h k [q1, q2, q3] ∧ PermC h k [q4, q5, q6] then 1 else 0 : ℕ) =
        (if PermC h k [q1, q2, q3] then 1 else 0) * (if PermC h k [q4, q5, q6] then 1 else 0) := by
    intro q1 q2 q3 q4 q5 q6
    split_ifs <;> simp_all
  simp only [e]
  rw [show (∑ q1 : Fin 5, ∑ q2 : Fin 5, ∑ q3 : Fin 5, ∑ q4 : Fin 5, ∑ q5 : Fin 5, ∑ q6 : Fin 5,
      (if PermC h k [q1, q2, q3] then 1 else 0) * (if PermC h k [q4, q5, q6] then 1 else 0) : ℕ) =
      (∑ q1 : Fin 5, ∑ q2 : Fin 5, ∑ q3 : Fin 5, if PermC h k [q1, q2, q3] then 1 else 0) *
      (∑ q4 : Fin 5, ∑ q5 : Fin 5, ∑ q6 : Fin 5, if PermC h k [q4, q5, q6] then 1 else 0) by
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]]
  rw [count3 h k hk]

theorem nLeaves_C : ∀ h k q : Fin 5, InC h k q → nLeaves h k q = 4 := by
  decide +kernel

theorem valN_C (h k : Fin 5) : ∀ (qs : List (Fin 5)) (q₀ : Fin 5), InC h k q₀ →
    (∀ q ∈ qs, InC h k q) → valN false h k q₀ qs = 4 ^ (qs.length + 1)
  | [], q₀, _, _ => by simp [valN]
  | q :: qs, q₀, h0, hall => by
    simp only [valN, List.length_cons]
    rw [nLeaves_C h k q₀ h0, valN_C h k qs q (hall q (by simp)) (fun q' hq' => hall q' (by simp [hq']))]
    ring

/-- **`E[Σ₆ 1_{D₃₃}] = (3!)² (-1/95)^6`.** -/
theorem integral_sig33 (e : ZMod 2) (h k : Fin 5) (hk : h ≠ k) :
    MeasureTheory.Integrable (fun ω : Word h k => (sig33 e h k ω.1 : ℝ))
        (returnPMF h k hk).toMeasure ∧
      ∫ ω, (sig33 e h k ω.1 : ℝ) ∂(returnPMF h k hk).toMeasure = 36 * (-1 / 95) ^ 6 := by
  have hint : ∀ qs ∈ S33 h k, MeasureTheory.Integrable
      (fun ω : Word h k => (prefSgn e false qs ω.1 : ℝ)) (returnPMF h k hk).toMeasure ∧
      ∫ ω, (prefSgn e false qs ω.1 : ℝ) ∂(returnPMF h k hk).toMeasure = (-1 / 95 : ℝ) ^ 6 := by
    intro qs hqs
    obtain ⟨hw, hA, hB⟩ := Finset.mem_filter.1 hqs
    have hlen : qs.length = 6 := mem_words.1 hw
    have hC : ∀ q ∈ qs, InC h k q := by
      intro q hq
      rw [← List.take_append_drop 3 qs, List.mem_append] at hq
      rcases hq with hq | hq
      · exact hA.2.2 q hq
      · exact hB.2.2 q hq
    obtain ⟨i, he⟩ := integral_prefSgn' e false h k hk qs 5 hlen
    refine ⟨i, ?_⟩
    rw [he]
    have hv : wv false h k qs = 4 ^ 6 := by
      cases qs with
      | nil => simp at hlen
      | cons q qs' =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        show valN false h k q qs' = 4 ^ 6
        rw [valN_C h k qs' q (hC q (by simp)) (fun q' hq' => hC q' (by simp [hq'])), hlen]
    rw [hv]
    norm_num
  have hf : (fun ω : Word h k => (sig33 e h k ω.1 : ℝ)) =
      fun ω => ∑ qs ∈ S33 h k, (prefSgn e false qs ω.1 : ℝ) := by
    funext ω
    rw [sig33_eq_sum, Int.cast_sum]
  rw [hf]
  refine ⟨MeasureTheory.integrable_finset_sum _ fun qs hqs => (hint qs hqs).1, ?_⟩
  rw [MeasureTheory.integral_finset_sum _ fun qs hqs => (hint qs hqs).1,
    Finset.sum_congr rfl fun qs hqs => (hint qs hqs).2, Finset.sum_const, card_S33 h k hk,
    nsmul_eq_mul]
  norm_num

/-- **The signed reading of the turn**: `Z₅ = Σ₅ 1_{D₅} / (6 (t/5)^5)`, with the transmission
`t = 2/5`. -/
def readZ5 (e : ZMod 2) (l : List Exc) : ℝ := (sig5 e l : ℝ) / (6 * (2 / 25) ^ 5)

/-- **The signed reading of the field**: `Z₃₃ = Σ₆ 1_{D₃₃} / (36 (t/5)^6)`. -/
def readZ33 (e : ZMod 2) (h k : Fin 5) (l : List Exc) : ℝ :=
  (sig33 e h k l : ℝ) / (36 * (2 / 25) ^ 6)

/-- **`E Z₅ = (-a)^5`, `a = 5/38`.** -/
theorem integral_readZ5 (e : ZMod 2) (h k : Fin 5) (hk : h ≠ k) :
    MeasureTheory.Integrable (fun ω : Word h k => readZ5 e ω.1) (returnPMF h k hk).toMeasure ∧
      ∫ ω, readZ5 e ω.1 ∂(returnPMF h k hk).toMeasure = (-(5 / 38 : ℝ)) ^ 5 := by
  obtain ⟨i, he⟩ := integral_sig5 e h k hk
  refine ⟨i.div_const (6 * (2 / 25) ^ 5), ?_⟩
  unfold readZ5
  rw [MeasureTheory.integral_div, he]
  norm_num

/-- **`E Z₃₃ = (-a)^6`.** -/
theorem integral_readZ33 (e : ZMod 2) (h k : Fin 5) (hk : h ≠ k) :
    MeasureTheory.Integrable (fun ω : Word h k => readZ33 e h k ω.1) (returnPMF h k hk).toMeasure ∧
      ∫ ω, readZ33 e h k ω.1 ∂(returnPMF h k hk).toMeasure = (-(5 / 38 : ℝ)) ^ 6 := by
  obtain ⟨i, he⟩ := integral_sig33 e h k hk
  refine ⟨i.div_const (36 * (2 / 25) ^ 6), ?_⟩
  unfold readZ33
  rw [MeasureTheory.integral_div, he]
  norm_num

/-! ## The reading of a first return and its mean -/

/-- **The reading of a first return to the reference turn**:
`Y = N_e + X/6 + Z₅ − H_b(s*) Z₃₃`, with the lowest level `s*`. -/
def readY (e : ZMod 2) (h k : Fin 5) (l : List Exc) : ℝ :=
  (detectionsOf h l : ℝ) + readX h k l / 6 + readZ5 e l - response level * readZ33 e h k l

/-- **The mean reading of a first return is the rest energy**: `E_e Y = R`. -/
theorem mean_readY (e : ZMod 2) (h k : Fin 5) (hk : h ≠ k) :
    MeasureTheory.Integrable (fun ω : Word h k => readY e h k ω.1) (returnPMF h k hk).toMeasure ∧
      ∫ ω, readY e h k ω.1 ∂(returnPMF h k hk).toMeasure = restEnergyRatio := by
  have hN : wordSum h k (fun l => ENNReal.ofReal ((detectionsOf h l : ℝ))) = ENNReal.ofReal 1836 := by
    have e1 : (fun l => ENNReal.ofReal ((detectionsOf h l : ℝ))) =
        fun l => (detectionsOf h l : ℝ≥0∞) := by
      funext l
      exact ENNReal.ofReal_natCast _
    rw [e1, wordSum_detections h k hk]
    norm_num
  obtain ⟨iN, eN⟩ := integral_return_of_nonneg h k hk (fun l => (detectionsOf h l : ℝ))
    (fun l => Nat.cast_nonneg _) 1836 (by norm_num) hN
  obtain ⟨iX, eX⟩ := integral_return_of_nonneg h k hk (readX h k) (readX_nonneg h k)
    (Real.log (5 / 2)) (Real.log_nonneg (by norm_num)) (wordSum_readX h k hk)
  obtain ⟨i5, e5⟩ := integral_readZ5 e h k hk
  obtain ⟨i33, e33⟩ := integral_readZ33 e h k hk
  have iN' : MeasureTheory.Integrable (fun ω : Word h k => (detectionsOf h ω.1 : ℝ))
      (returnPMF h k hk).toMeasure := iN
  have iX6 : MeasureTheory.Integrable (fun ω : Word h k => readX h k ω.1 / 6)
      (returnPMF h k hk).toMeasure := iX.div_const 6
  have iNX : MeasureTheory.Integrable
      (fun ω : Word h k => (detectionsOf h ω.1 : ℝ) + readX h k ω.1 / 6)
      (returnPMF h k hk).toMeasure := iN'.add iX6
  have iNXZ : MeasureTheory.Integrable
      (fun ω : Word h k => (detectionsOf h ω.1 : ℝ) + readX h k ω.1 / 6 + readZ5 e ω.1)
      (returnPMF h k hk).toMeasure := iNX.add i5
  have iRZ : MeasureTheory.Integrable (fun ω : Word h k => response level * readZ33 e h k ω.1)
      (returnPMF h k hk).toMeasure := i33.const_mul _
  have eN' : ∫ ω, (detectionsOf h ω.1 : ℝ) ∂(returnPMF h k hk).toMeasure = 1836 := eN
  have eX' : ∫ ω, readX h k ω.1 ∂(returnPMF h k hk).toMeasure = Real.log (5 / 2) := eX
  have hY : (fun ω : Word h k => readY e h k ω.1) = fun ω =>
      ((detectionsOf h ω.1 : ℝ) + readX h k ω.1 / 6 + readZ5 e ω.1) -
        response level * readZ33 e h k ω.1 := rfl
  rw [hY]
  refine ⟨iNXZ.sub iRZ, ?_⟩
  rw [MeasureTheory.integral_sub iNXZ iRZ, MeasureTheory.integral_add iNX i5,
    MeasureTheory.integral_add iN' iX6, MeasureTheory.integral_div,
    MeasureTheory.integral_const_mul, eN', eX', e5, e33]
  have hl := level_root
  unfold levelEquation at hl
  unfold restEnergyRatio transmissionLog
  linear_combination (-1 : ℝ) * hl

/-! ## The bound on the reading -/

theorem detectionsOf_le (h k : Fin 5) (hk : h ≠ k) (l : List Exc) (hl : IsReturnWord h k l) :
    detectionsOf h l ≤ 7 * turns l := by
  unfold detectionsOf
  rw [← sum_count h k hk l hl, Finset.mul_sum]
  refine Finset.sum_le_sum fun τ _ => ?_
  have hd : detections h τ ≤ 7 := by
    unfold detections
    split_ifs <;> omega
  exact Nat.mul_le_mul_right _ hd

theorem readX_le (h k : Fin 5) (l : List Exc) : readX h k l ≤ 177 := by
  unfold readX
  have h1 : ∀ j ∈ Finset.range (lenC h k l),
      cW (j + 1) / ((j : ℝ) + 1) ≤ (121 / 125) * (363 / 365 : ℝ) ^ j := by
    intro j _
    unfold cW
    rw [Nat.add_sub_cancel]
    refine div_le_self (by positivity) ?_
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hs := summable_geometric_of_lt_one (show (0 : ℝ) ≤ 363 / 365 by norm_num)
    (show (363 / 365 : ℝ) < 1 by norm_num)
  have h2 : ∑ j ∈ Finset.range (lenC h k l), (363 / 365 : ℝ) ^ j ≤ 365 / 2 := by
    calc ∑ j ∈ Finset.range (lenC h k l), (363 / 365 : ℝ) ^ j ≤ ∑' j, (363 / 365 : ℝ) ^ j :=
          hs.sum_le_tsum _ (fun j _ => by positivity)
      _ = 365 / 2 := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
  calc ∑ j ∈ Finset.range (lenC h k l), cW (j + 1) / ((j : ℝ) + 1)
      ≤ ∑ j ∈ Finset.range (lenC h k l), (121 / 125) * (363 / 365 : ℝ) ^ j := Finset.sum_le_sum h1
    _ = (121 / 125) * ∑ j ∈ Finset.range (lenC h k l), (363 / 365 : ℝ) ^ j := by
        rw [Finset.mul_sum]
    _ ≤ (121 / 125) * (365 / 2) := by gcongr
    _ ≤ 177 := by norm_num

theorem abs_sig5_le (e : ZMod 2) (l : List Exc) : |(sig5 e l : ℝ)| ≤ 1 := by
  unfold sig5
  split_ifs
  · rcases prod_sgnE_cases e l with h1 | h1 <;> rw [h1] <;> norm_num
  · norm_num

theorem abs_sig33_le (e : ZMod 2) (h k : Fin 5) (l : List Exc) : |(sig33 e h k l : ℝ)| ≤ 1 := by
  unfold sig33
  split_ifs
  · rcases prod_sgnE_cases e (l.take 6) with h1 | h1 <;> rw [h1] <;> norm_num
  · norm_num

theorem response_level_bounds : 0 < response level ∧ response level ≤ 7 / 16 := by
  have hl := level_neg
  unfold response
  have a1 : (3 / 2) / (4 - level) ≤ 3 / 8 := by
    rw [div_le_iff₀ (show (0 : ℝ) < 4 - level by linarith)]
    linarith
  have a2 : (1 / 2) / (8 - level) ≤ 1 / 16 := by
    rw [div_le_iff₀ (show (0 : ℝ) < 8 - level by linarith)]
    linarith
  have b1 : 0 < (3 / 2) / (4 - level) := div_pos (by norm_num) (by linarith)
  have b2 : 0 < (1 / 2) / (8 - level) := div_pos (by norm_num) (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- **The bound on the reading**: `|Y| ≤ 7 T + K` on every first return, with `K = 10^5` bounding the
endpoint readings. -/
theorem abs_readY_le (e : ZMod 2) (h k : Fin 5) (hk : h ≠ k) (l : List Exc)
    (hl : IsReturnWord h k l) : |readY e h k l| ≤ 7 * (turns l : ℝ) + 100000 := by
  have hN : (detectionsOf h l : ℝ) ≤ 7 * (turns l : ℝ) := by
    exact_mod_cast detectionsOf_le h k hk l hl
  have hN0 : (0 : ℝ) ≤ detectionsOf h l := Nat.cast_nonneg _
  have hX := readX_le h k l
  have hX0 := readX_nonneg h k l
  have h5 : |readZ5 e l| ≤ 9765625 / 192 := by
    unfold readZ5
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6 * (2 / 25) ^ 5),
      div_le_iff₀ (show (0 : ℝ) < 6 * (2 / 25) ^ 5 by norm_num)]
    calc |(sig5 e l : ℝ)| ≤ 1 := abs_sig5_le e l
      _ = 9765625 / 192 * (6 * (2 / 25) ^ 5) := by norm_num
  have h33 : |readZ33 e h k l| ≤ 244140625 / 2304 := by
    unfold readZ33
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 36 * (2 / 25) ^ 6),
      div_le_iff₀ (show (0 : ℝ) < 36 * (2 / 25) ^ 6 by norm_num)]
    calc |(sig33 e h k l : ℝ)| ≤ 1 := abs_sig33_le e h k l
      _ = 244140625 / 2304 * (36 * (2 / 25) ^ 6) := by norm_num
  obtain ⟨r0, r1⟩ := response_level_bounds
  have hrz : |response level * readZ33 e h k l| ≤ 7 / 16 * (244140625 / 2304) := by
    rw [abs_mul, abs_of_pos r0]
    exact mul_le_mul r1 h33 (abs_nonneg _) (by norm_num)
  have hT : (0 : ℝ) ≤ turns l := Nat.cast_nonneg _
  obtain ⟨a5, b5⟩ := abs_le.1 h5
  obtain ⟨arz, brz⟩ := abs_le.1 hrz
  unfold readY
  rw [abs_le]
  constructor <;> linarith

/-! ## The phase emitted at the origin -/

/-- **The phase emitted at a joint outcome over one first return**: the detections of the turns that
start there and, at the origin, the phase `c* = ℓ_o + s*` carried by the closing departure along `h`. -/
def emitted (h : Fin 5) (x : Vtx) : ℝ :=
  (Motion.emission h x : ℝ) + (if x = vEmpty then transmissionLog + level else 0)

/-- `q_o = c* = R - 1836`. -/
theorem emitted_origin (h : Fin 5) : emitted h vEmpty = restEnergyRatio - 1836 := by
  have h0 : Motion.emission h vEmpty = 0 := by
    rw [Motion.emission_eq, if_pos rfl]
  unfold emitted restEnergyRatio
  rw [h0, if_pos rfl]
  push_cast
  ring

/-- `q_{h̄} = 100` and `q_x = 124` at the fourteen other joint outcomes. -/
theorem emitted_eq (h : Fin 5) (x : Vtx) (hx : x ≠ vEmpty) :
    emitted h x = if x = step vEmpty h then 100 else 124 := by
  unfold emitted
  rw [Motion.emission_eq, if_neg hx, if_neg hx, add_zero]
  split_ifs <;> norm_num

/-- **`∑_x q_x = c* + 100 + 14 · 124 = R`.** -/
theorem sum_emitted (h : Fin 5) : ∑ x : Vtx, emitted h x = restEnergyRatio := by
  have h1 : ∑ x : Vtx, (Motion.emission h x : ℝ) = 1836 := by
    rw [← Nat.cast_sum, Motion.sum_emission]
    norm_num
  have h2 : ∑ x : Vtx, (if x = vEmpty then transmissionLog + level else (0 : ℝ)) =
      transmissionLog + level := by
    rw [Finset.sum_ite_eq' Finset.univ vEmpty (fun _ => transmissionLog + level)]
    simp
  unfold emitted restEnergyRatio
  rw [Finset.sum_add_distrib, h1, h2]
  ring

/-! ## The emitted phase as the mean of a reading of the first returns -/

/-- The detections emitted at the joint outcome `x` on a first return: those of the visits of the turns
that start at `x`. -/
def emittedTurns (h : Fin 5) (x : Vtx) (l : List Exc) : ℕ :=
  ∑ τ : Turn, if τ.1.1.1 = x then detections h τ * count h τ l else 0

/-- **The phase emitted at the joint outcome `x` on a first return `l`**: the detections of the visits of
the turns that start at `x` and, at the origin, the endpoint readings `X/6 + Z₅ - H_b(s*) Z₃₃` carried by
the closing departure along `h`. -/
def emittedRead (e : ZMod 2) (h k : Fin 5) (x : Vtx) (l : List Exc) : ℝ :=
  (emittedTurns h x l : ℝ) +
    (if x = vEmpty then readX h k l / 6 + readZ5 e l - response level * readZ33 e h k l else 0)

/-- The phases emitted at the sixteen joint outcomes add up to the reading `Y` of the first return. -/
theorem sum_emittedRead (e : ZMod 2) (h k : Fin 5) (l : List Exc) :
    ∑ x : Vtx, emittedRead e h k x l = readY e h k l := by
  have h1n : ∑ x : Vtx, emittedTurns h x l = detectionsOf h l := by
    unfold emittedTurns detectionsOf
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  have h1 : ∑ x : Vtx, (emittedTurns h x l : ℝ) = (detectionsOf h l : ℝ) := by
    rw [← h1n, Nat.cast_sum]
  have h2 : ∑ x : Vtx, (if x = vEmpty then readX h k l / 6 + readZ5 e l -
      response level * readZ33 e h k l else (0 : ℝ)) =
      readX h k l / 6 + readZ5 e l - response level * readZ33 e h k l := by
    simp
  unfold emittedRead readY
  rw [Finset.sum_add_distrib, h1, h2]
  ring

/-- Every turn once on average: the mean detections emitted at `x` are the emission of the library. -/
theorem wordSum_emittedTurns (h k : Fin 5) (hk : h ≠ k) (x : Vtx) :
    wordSum h k (fun l => (emittedTurns h x l : ℝ≥0∞)) = (Motion.emission h x : ℝ≥0∞) := by
  have e1 : (fun l => (emittedTurns h x l : ℝ≥0∞)) = fun l => ∑ τ : Turn,
      (if τ.1.1.1 = x then (detections h τ : ℝ≥0∞) else 0) * (count h τ l : ℝ≥0∞) := by
    funext l
    unfold emittedTurns
    push_cast
    refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs <;> simp
  rw [e1, wordSum_sum_turn]
  simp only [wordSum_const_mul, wordSum_count h k hk, mul_one]
  unfold Motion.emission
  push_cast
  rw [Finset.sum_filter]

/-- **The emitted phase is the mean of the reading at each joint outcome**: at the origin the mean is
`c* = ℓ_o + s* = R - 1836`, elsewhere the detections of the library. -/
theorem mean_emittedRead (e : ZMod 2) (h k : Fin 5) (hk : h ≠ k) (x : Vtx) :
    MeasureTheory.Integrable (fun ω : Word h k => emittedRead e h k x ω.1)
        (returnPMF h k hk).toMeasure ∧
      ∫ ω, emittedRead e h k x ω.1 ∂(returnPMF h k hk).toMeasure = emitted h x := by
  have hT : wordSum h k (fun l => ENNReal.ofReal ((emittedTurns h x l : ℝ))) =
      ENNReal.ofReal (Motion.emission h x : ℝ) := by
    have e1 : (fun l => ENNReal.ofReal ((emittedTurns h x l : ℝ))) =
        fun l => (emittedTurns h x l : ℝ≥0∞) := by
      funext l
      exact ENNReal.ofReal_natCast _
    rw [e1, wordSum_emittedTurns h k hk x, ENNReal.ofReal_natCast]
  obtain ⟨iT, eT⟩ := integral_return_of_nonneg h k hk (fun l => (emittedTurns h x l : ℝ))
    (fun l => Nat.cast_nonneg _) (Motion.emission h x : ℝ) (Nat.cast_nonneg _) hT
  obtain ⟨iX, eX⟩ := integral_return_of_nonneg h k hk (readX h k) (readX_nonneg h k)
    (Real.log (5 / 2)) (Real.log_nonneg (by norm_num)) (wordSum_readX h k hk)
  obtain ⟨i5, e5⟩ := integral_readZ5 e h k hk
  obtain ⟨i33, e33⟩ := integral_readZ33 e h k hk
  have iT' : MeasureTheory.Integrable (fun ω : Word h k => (emittedTurns h x ω.1 : ℝ))
      (returnPMF h k hk).toMeasure := iT
  have eT' : ∫ ω, (emittedTurns h x ω.1 : ℝ) ∂(returnPMF h k hk).toMeasure =
      (Motion.emission h x : ℝ) := eT
  have iX6 : MeasureTheory.Integrable (fun ω : Word h k => readX h k ω.1 / 6)
      (returnPMF h k hk).toMeasure := iX.div_const 6
  have iX5 : MeasureTheory.Integrable (fun ω : Word h k => readX h k ω.1 / 6 + readZ5 e ω.1)
      (returnPMF h k hk).toMeasure := iX6.add i5
  have iR : MeasureTheory.Integrable (fun ω : Word h k => response level * readZ33 e h k ω.1)
      (returnPMF h k hk).toMeasure := i33.const_mul _
  have iE : MeasureTheory.Integrable (fun ω : Word h k => readX h k ω.1 / 6 + readZ5 e ω.1 -
      response level * readZ33 e h k ω.1) (returnPMF h k hk).toMeasure := iX5.sub iR
  have eX' : ∫ ω, readX h k ω.1 ∂(returnPMF h k hk).toMeasure = Real.log (5 / 2) := eX
  have eE : ∫ ω, (readX h k ω.1 / 6 + readZ5 e ω.1 - response level * readZ33 e h k ω.1)
      ∂(returnPMF h k hk).toMeasure = transmissionLog + level := by
    rw [MeasureTheory.integral_sub iX5 iR, MeasureTheory.integral_add iX6 i5,
      MeasureTheory.integral_div, MeasureTheory.integral_const_mul, eX', e5, e33]
    have hl := level_root
    unfold levelEquation at hl
    unfold transmissionLog
    linear_combination (-1 : ℝ) * hl
  by_cases hx : x = vEmpty
  · have hf : (fun ω : Word h k => emittedRead e h k x ω.1) = fun ω =>
        (emittedTurns h x ω.1 : ℝ) + (readX h k ω.1 / 6 + readZ5 e ω.1 -
          response level * readZ33 e h k ω.1) := by
      funext ω
      unfold emittedRead
      rw [if_pos hx]
    rw [hf]
    refine ⟨iT'.add iE, ?_⟩
    rw [MeasureTheory.integral_add iT' iE, eT', eE]
    unfold emitted
    rw [if_pos hx]
  · have hf : (fun ω : Word h k => emittedRead e h k x ω.1) = fun ω =>
        (emittedTurns h x ω.1 : ℝ) := by
      funext ω
      unfold emittedRead
      rw [if_neg hx, add_zero]
    rw [hf]
    refine ⟨iT', ?_⟩
    rw [eT']
    unfold emitted
    rw [if_neg hx, add_zero]

/-! ## The residue of the pole between two ends, on the two sheets -/

/-- The projector on the sum of the two sheets. -/
def parityPlus : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]

/-- The projector on the difference of the two sheets. -/
def parityMinus : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, -1 / 2; -1 / 2, 1 / 2]

/-- The kernel of one return at zero momentum, read by the weights `b n` of the returns of `n` turns:
`F_b(z) = (∑ b n z^n) P₊ + (∑ b n (-z)^n) P₋`. -/
def kernelF (b : ℕ → ℝ) (z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (∑' n, b n * z ^ n) • parityPlus + (∑' n, b n * (-z) ^ n) • parityMinus

/-- The two projectors multiply as two numbers each: `(x P₊ + y P₋)(x' P₊ + y' P₋) = x x' P₊ + y y' P₋`. -/
theorem parity_mul (x y x' y' : ℝ) :
    (x • parityPlus + y • parityMinus) * (x' • parityPlus + y' • parityMinus) =
      (x * x') • parityPlus + (y * y') • parityMinus := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [parityPlus, parityMinus, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The two projectors add to one. -/
theorem parity_one : (1 : ℝ) • parityPlus + (1 : ℝ) • parityMinus = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [parityPlus, parityMinus, Matrix.one_apply] <;> norm_num

theorem one_sub_parity (x y : ℝ) :
    1 - (x • parityPlus + y • parityMinus) = (1 - x) • parityPlus + (1 - y) • parityMinus := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [parityPlus, parityMinus, Matrix.one_apply] <;> ring

/-- Where both numbers are not zero, `x P₊ + y P₋` has the inverse `x⁻¹ P₊ + y⁻¹ P₋`. -/
theorem parity_inv (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (x • parityPlus + y • parityMinus)⁻¹ = x⁻¹ • parityPlus + y⁻¹ • parityMinus := by
  apply Matrix.inv_eq_right_inv
  rw [parity_mul, mul_inv_cancel₀ hx, mul_inv_cancel₀ hy, parity_one]

/-- Abel's theorem on the second sheet: `∑ b n (-z)^n` tends to `∑ b n (-1)^n` as `z` tends to one from
below. -/
theorem tendsto_tsum_neg_pow (b : ℕ → ℝ) (hb : Summable fun n => |b n|) :
    Filter.Tendsto (fun z : ℝ => ∑' n, b n * (-z) ^ n) (nhdsWithin 1 (Set.Iio 1))
      (nhds (∑' n, b n * (-1) ^ n)) := by
  have hs : Summable fun n => b n * (-1 : ℝ) ^ n := by
    refine Summable.of_norm ?_
    refine hb.congr fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
  have h := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hs.hasSum.tendsto_sum_nat
  refine h.congr fun z => ?_
  refine tsum_congr fun n => ?_
  rw [neg_pow]
  ring

/-- The weight of the returns at `z` in `(0, 1)` is below one when some return has a length. -/
theorem tsum_pow_lt_one (a : ℕ → ℝ) (m : ℝ) (ha0 : ∀ n, 0 ≤ a n) (ha : HasSum a 1) (hm : 0 < m)
    (ham : HasSum (fun n : ℕ => (n : ℝ) * a n) m) (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    ∑' n, a n * z ^ n < 1 := by
  obtain ⟨n₀, hn₀, han₀⟩ : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ 0 < a n₀ := by
    by_contra hcon
    push_neg at hcon
    have h0 : ∀ n : ℕ, (n : ℝ) * a n = 0 := by
      intro n
      rcases Nat.eq_zero_or_pos n with hn | hn
      · rw [hn, Nat.cast_zero, zero_mul]
      · rw [le_antisymm (hcon n hn) (ha0 n), mul_zero]
    have h1 : HasSum (fun n : ℕ => (n : ℝ) * a n) 0 := by
      simp only [h0]
      exact hasSum_zero
    have : m = 0 := ham.unique h1
    linarith
  have hs : Summable fun n => a n * z ^ n :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (ha0 n) (pow_nonneg hz0.le n))
      (fun n => mul_le_of_le_one_right (ha0 n) (pow_le_one₀ hz0.le hz1.le)) ha.summable
  have hd : Summable fun n => a n - a n * z ^ n := ha.summable.sub hs
  have e : 1 - ∑' n, a n * z ^ n = ∑' n, (a n - a n * z ^ n) := by
    rw [ha.summable.tsum_sub hs, ha.tsum_eq]
  have hnn : ∀ n, 0 ≤ a n - a n * z ^ n := fun n => by
    have h1 : a n * z ^ n ≤ a n := mul_le_of_le_one_right (ha0 n) (pow_le_one₀ hz0.le hz1.le)
    linarith
  have hpos : 0 < a n₀ - a n₀ * z ^ n₀ := by
    have h1 : z ^ n₀ < 1 := pow_lt_one₀ hz0.le hz1 (by omega)
    have h2 : 0 < a n₀ * (1 - z ^ n₀) := mul_pos han₀ (sub_pos.2 h1)
    linarith [h2, show a n₀ * (1 - z ^ n₀) = a n₀ - a n₀ * z ^ n₀ by ring]
  have hle : a n₀ - a n₀ * z ^ n₀ ≤ ∑' n, (a n - a n * z ^ n) :=
    hd.le_tsum n₀ fun j _ => hnn j
  linarith

/-- **The residue as a matrix**: when both parities of the length occur (`|∑ a n (-1)^n| < 1`), only the
sum of the two sheets has a pole at `z = 1`, with the residue `E A · E B / E T` times `P₊`. -/
theorem tendsto_renewal_residue_matrix (a b c : ℕ → ℝ) (m : ℝ) (ha0 : ∀ n, 0 ≤ a n)
    (ha : HasSum a 1) (hm : 0 < m) (ham : HasSum (fun n : ℕ => (n : ℝ) * a n) m)
    (hpar : |∑' n, a n * (-1) ^ n| < 1)
    (hb : Summable fun n => |b n|) (hc : Summable fun n => |c n|) :
    Filter.Tendsto (fun z : ℝ => (1 - z) • (kernelF b z * (1 - kernelF a z)⁻¹ * kernelF c z))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (((∑' n, b n) * (∑' n, c n) / m) • parityPlus)) := by
  have haabs : Summable fun n => |a n| :=
    ha.summable.congr fun n => (abs_of_nonneg (ha0 n)).symm
  -- the sum of the two sheets: the scalar residue
  have hP := Motion.tendsto_renewal_residue a b c m ha0 ha hm ham hb hc
  -- the difference of the two sheets: no pole
  have hB := tendsto_tsum_neg_pow b hb
  have hC := tendsto_tsum_neg_pow c hc
  have hA : Filter.Tendsto (fun z : ℝ => 1 - ∑' n, a n * (-z) ^ n) (nhdsWithin 1 (Set.Iio 1))
      (nhds (1 - ∑' n, a n * (-1) ^ n)) := tendsto_const_nhds.sub (tendsto_tsum_neg_pow a haabs)
  have hden : (1 : ℝ) - ∑' n, a n * (-1) ^ n ≠ 0 := by
    have := (abs_lt.1 hpar).2
    linarith
  have h1z : Filter.Tendsto (fun z : ℝ => 1 - z) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) :=
    ((continuous_const.sub continuous_id).tendsto' (1 : ℝ) 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  have hM : Filter.Tendsto
      (fun z : ℝ => (1 - z) * ((∑' n, b n * (-z) ^ n) * (∑' n, c n * (-z) ^ n) /
        (1 - ∑' n, a n * (-z) ^ n))) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have h2 := h1z.mul ((hB.mul hC).div hA hden)
    rw [zero_mul] at h2
    exact h2
  have hlim := (hP.smul_const parityPlus).add (hM.smul_const parityMinus)
  rw [zero_smul, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz
  have hlt := tsum_pow_lt_one a m ha0 ha hm ham z hz.1 hz.2
  have hplus : (1 : ℝ) - ∑' n, a n * z ^ n ≠ 0 := by linarith
  have hminus : (1 : ℝ) - ∑' n, a n * (-z) ^ n ≠ 0 := by
    have hs : Summable fun n => ‖a n * (-z) ^ n‖ := by
      refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) ha.summable
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_nonneg (ha0 n), abs_of_pos hz.1]
      exact mul_le_of_le_one_right (ha0 n) (pow_le_one₀ hz.1.le hz.2.le)
    have hle : ‖∑' n, a n * (-z) ^ n‖ ≤ ∑' n, a n * z ^ n := by
      refine (norm_tsum_le_tsum_norm hs).trans (le_of_eq (tsum_congr fun n => ?_))
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_nonneg (ha0 n), abs_of_pos hz.1]
    rw [Real.norm_eq_abs] at hle
    have := (abs_le.1 hle).2
    linarith
  simp only [kernelF]
  rw [one_sub_parity, parity_inv _ _ hplus hminus, parity_mul, parity_mul, smul_add, smul_smul,
    smul_smul]
  congr 2
  · rw [div_eq_mul_inv]
    ring
  · rw [div_eq_mul_inv]
    ring

/-! ## Both parities of the length occur -/

/-- The square `h, k, h, k` from the origin: it is back at the origin after four lines and not before. -/
theorem square_facts : ∀ h k : Fin 5, h ≠ k →
    endpoint vEmpty [h, k, h, k] = vEmpty ∧ endpoint vEmpty [h] ≠ vEmpty ∧
      endpoint vEmpty [h, k] ≠ vEmpty ∧ endpoint vEmpty [h, k, h] ≠ vEmpty := by
  decide +kernel

/-- A pentagon `h, c₁, c₂, c₃, k` from the origin through the three other lines: it is back at the origin
after five lines and not before. -/
theorem pentagon_facts : ∀ h k : Fin 5, h ≠ k → ∃ c ∈ (Finset.univ : Finset (Fin 5 × Fin 5 × Fin 5)),
    h ≠ c.1 ∧ c.1 ≠ c.2.1 ∧ c.2.1 ≠ c.2.2 ∧ c.2.2 ≠ k ∧
      endpoint vEmpty [h, c.1, c.2.1, c.2.2, k] = vEmpty ∧ endpoint vEmpty [h] ≠ vEmpty ∧
      endpoint vEmpty [h, c.1] ≠ vEmpty ∧ endpoint vEmpty [h, c.1, c.2.1] ≠ vEmpty ∧
      endpoint vEmpty [h, c.1, c.2.1, c.2.2] ≠ vEmpty := by
  decide +kernel

theorem square_return (h k : Fin 5) (hk : h ≠ k) : IsFirstReturn (h :: [k, h] ++ [k]) := by
  obtain ⟨e4, e1, e2, e3⟩ := square_facts h k hk
  refine ⟨by simp, ?_, e4, ?_⟩
  · exact ⟨hk, Ne.symm hk, hk, trivial⟩
  · intro j hj0 hj
    have hj4 : j < 4 := by simpa using hj
    interval_cases j
    · exact e1
    · exact e2
    · exact e3

/-- The first return `k, h, k, h` after the reference turn: one excursion of four lines. -/
def squareExc (h k : Fin 5) (hk : h ≠ k) : Exc :=
  ⟨h, k, 2, [k, h], mem_middles.2 ⟨rfl, square_return h k hk⟩⟩

theorem exists_pentagon (h k : Fin 5) (hk : h ≠ k) :
    ∃ mid : List (Fin 5), mid.length = 3 ∧ IsFirstReturn (h :: mid ++ [k]) := by
  obtain ⟨c, -, h1, h2, h3, h4, e5, e1, e2, e3, e4⟩ := pentagon_facts h k hk
  refine ⟨[c.1, c.2.1, c.2.2], rfl, by simp, ?_, e5, ?_⟩
  · exact ⟨h1, h2, h3, h4, trivial⟩
  · intro j hj0 hj
    have hj5 : j < 5 := by simpa using hj
    interval_cases j
    · exact e1
    · exact e2
    · exact e3
    · exact e4

/-- A first return of five turns after the reference turn: one excursion of five lines. -/
noncomputable def pentagonExc (h k : Fin 5) (hk : h ≠ k) : Exc :=
  ⟨h, k, 3, Classical.choose (exists_pentagon h k hk),
    mem_middles.2 (Classical.choose_spec (exists_pentagon h k hk))⟩

theorem isReturnWord_single (h k : Fin 5) (x : Exc) (h1 : x.first = h) (h2 : x.last = k) :
    IsReturnWord h k [x] :=
  ⟨h1, h2⟩

theorem wordSum_add (h k : Fin 5) (F G : List Exc → ℝ≥0∞) :
    wordSum h k (fun l => F l + G l) = wordSum h k F + wordSum h k G := by
  unfold wordSum
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun l => ?_
  split_ifs <;> ring

/-- A single first return weighs at most the word sum of a reading that is one on it. -/
theorem single_le_wordSum (h k : Fin 5) (F : List Exc → ℝ≥0∞) (l : List Exc)
    (hl : IsReturnWord h k l) : 4⁻¹ ^ turns l * F l ≤ wordSum h k F := by
  unfold wordSum
  calc 4⁻¹ ^ turns l * F l = (if IsReturnWord h k l then 4⁻¹ ^ turns l * F l else 0) := by
        rw [if_pos hl]
    _ ≤ _ := ENNReal.le_tsum
        (f := fun l => if IsReturnWord h k l then 4⁻¹ ^ turns l * F l else 0) l

/-- **Both parities of the length occur**: the only first return of four turns is `k, h, k, h` after
`e`, of probability `4⁻⁴`, and there is a first return of five turns; hence `|E (-1)^T| < 1`. -/
theorem abs_mean_parity_lt_one (h k : Fin 5) (hk : h ≠ k) :
    |∫ ω, (-1 : ℝ) ^ turns ω.1 ∂(returnPMF h k hk).toMeasure| < 1 := by
  have hf : ∀ l, (-1 : ℤ) ^ turns l = 1 ∨ (-1 : ℤ) ^ turns l = 0 ∨ (-1 : ℤ) ^ turns l = -1 := by
    intro l
    rcases neg_one_pow_eq_or ℤ (turns l) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inr h1)
  obtain ⟨-, he⟩ := integral_signed h k hk (fun l => (-1 : ℤ) ^ turns l) hf
  push_cast at he
  rw [he]
  set A := wordSum h k (fun l => if (-1 : ℤ) ^ turns l = 1 then 1 else 0) with hA
  set B := wordSum h k (fun l => if (-1 : ℤ) ^ turns l = -1 then 1 else 0) with hB
  have hsum : A + B = 1 := by
    rw [hA, hB, ← wordSum_add]
    calc _ = wordSum h k (fun _ => 1) := wordSum_congr h k _ _ fun l _ => by
            rcases neg_one_pow_eq_or ℤ (turns l) with h1 | h1 <;> simp [h1]
      _ = 1 := wordSum_one h k hk
  -- the square is even, the pentagon is odd
  have hA4 : (4⁻¹ : ℝ≥0∞) ^ 4 ≤ A := by
    have := single_le_wordSum h k (fun l => if (-1 : ℤ) ^ turns l = 1 then 1 else 0)
      [squareExc h k hk] (isReturnWord_single h k _ rfl rfl)
    have ht : turns [squareExc h k hk] = 4 := rfl
    rw [ht] at this
    simpa using this
  have hB5 : (4⁻¹ : ℝ≥0∞) ^ 5 ≤ B := by
    have := single_le_wordSum h k (fun l => if (-1 : ℤ) ^ turns l = -1 then 1 else 0)
      [pentagonExc h k hk] (isReturnWord_single h k _ rfl rfl)
    have ht : turns [pentagonExc h k hk] = 5 := rfl
    rw [ht] at this
    simpa using this
  have hAt : A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans_eq hsum)
  have hBt : B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans_eq hsum)
  have hr : A.toReal + B.toReal = 1 := by
    rw [← ENNReal.toReal_add hAt hBt, hsum, ENNReal.toReal_one]
  have h4 : (0 : ℝ≥0∞) < 4⁻¹ := ENNReal.inv_pos.2 (by norm_num)
  have hA0 : 0 < A.toReal :=
    ENNReal.toReal_pos (lt_of_lt_of_le (ENNReal.pow_pos h4 4) hA4).ne' hAt
  have hB0 : 0 < B.toReal :=
    ENNReal.toReal_pos (lt_of_lt_of_le (ENNReal.pow_pos h4 5) hB5).ne' hBt
  rw [abs_lt]
  constructor <;> linarith

/-! ## The length of a first return has an exponential moment -/

/-- The weight `ρ = 1 + 10⁻⁷` of a turn in the exponential moment of the length. -/
noncomputable def rho : ℝ := 1 + 1 / 10 ^ 7

theorem one_lt_rho : 1 < rho := by
  unfold rho
  norm_num

theorem rho_pos : 0 < rho := lt_trans one_pos one_lt_rho

/-- A positive vector that the walk of the first returns, lumped on eleven classes, stretches by at most
`15/4`. -/
def growthVec : Fin 11 → ℤ := ![22, 19, 22, 22, 19, 19, 23, 2, 2, 23, 23]

theorem growthVec_contracts : ∀ i : Fin 11,
    4 * ∑ j, ReturnTables.Lm i j * growthVec j ≤ 15 * growthVec i := by
  decide +kernel

theorem Kv_zero_le : ∀ i : Fin 11, 2 * ReturnTables.Kv 0 i ≤ growthVec i := by
  decide +kernel

theorem Rd_growth : ∀ p q : Fin 5, ∑ i, ReturnTables.Rd p q i * growthVec i = 92 := by
  decide +kernel

/-- The lumped walk grows at most like `(15/4)^n`: `2 Kv_n / 4^n ≤ (15/16)^n y`. -/
theorem Kv_div_le (n : ℕ) : ∀ i : Fin 11,
    2 * (ReturnTables.Kv n i : ℝ) / 4 ^ n ≤ (15 / 16 : ℝ) ^ n * (growthVec i : ℝ) := by
  induction n with
  | zero =>
    intro i
    have := Kv_zero_le i
    rw [pow_zero, pow_zero, div_one, one_mul]
    exact_mod_cast this
  | succ n ih =>
    intro i
    have e : ReturnTables.Kv (n + 1) i = ∑ j, ReturnTables.Lm i j * ReturnTables.Kv n j := rfl
    have hc : 4 * ∑ j, (ReturnTables.Lm i j : ℝ) * (growthVec j : ℝ) ≤ 15 * (growthVec i : ℝ) := by
      exact_mod_cast growthVec_contracts i
    have hL : ∀ j, (0 : ℝ) ≤ ReturnTables.Lm i j := fun j => by exact_mod_cast Lm_nonneg i j
    calc 2 * (ReturnTables.Kv (n + 1) i : ℝ) / 4 ^ (n + 1)
        = (∑ j, (ReturnTables.Lm i j : ℝ) * (2 * (ReturnTables.Kv n j : ℝ) / 4 ^ n)) / 4 := by
          rw [e, Int.cast_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Int.cast_mul, pow_succ]
          ring
      _ ≤ (∑ j, (ReturnTables.Lm i j : ℝ) * ((15 / 16 : ℝ) ^ n * (growthVec j : ℝ))) / 4 :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (ih j) (hL j)) (by norm_num)
      _ = (15 / 16 : ℝ) ^ n * (∑ j, (ReturnTables.Lm i j : ℝ) * (growthVec j : ℝ)) / 4 := by
          rw [Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ ≤ (15 / 16 : ℝ) ^ n * (15 / 4 * (growthVec i : ℝ)) / 4 := by
          have hp : (0 : ℝ) ≤ (15 / 16 : ℝ) ^ n := by positivity
          have hle : ∑ j, (ReturnTables.Lm i j : ℝ) * (growthVec j : ℝ) ≤ 15 / 4 * (growthVec i : ℝ) := by
            linarith
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hp) (by norm_num)
      _ = (15 / 16 : ℝ) ^ (n + 1) * (growthVec i : ℝ) := by
          rw [pow_succ]
          ring

/-- **The first returns grow at most like `(15/4)^n`**: `retLines p q n / 4^(n+1) ≤ (46/4) (15/16)^n`. -/
theorem retLines_div_le (p q : Fin 5) (n : ℕ) :
    (retLines p q n : ℝ) / 4 ^ (n + 1) ≤ 46 / 4 * (15 / 16 : ℝ) ^ n := by
  have h92 : ∑ i, (ReturnTables.Rd p q i : ℝ) * (growthVec i : ℝ) = 92 := by
    exact_mod_cast Rd_growth p q
  have hR : ∀ i, (0 : ℝ) ≤ ReturnTables.Rd p q i := fun i => by exact_mod_cast Rd_nonneg p q i
  calc (retLines p q n : ℝ) / 4 ^ (n + 1)
      = (∑ i, (ReturnTables.Rd p q i : ℝ) * (2 * (ReturnTables.Kv n i : ℝ) / 4 ^ n)) / 8 := by
        rw [retLines_eq_Rd, Int.cast_sum, Finset.sum_div, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Int.cast_mul, pow_succ]
        ring
    _ ≤ (∑ i, (ReturnTables.Rd p q i : ℝ) * ((15 / 16 : ℝ) ^ n * (growthVec i : ℝ))) / 8 :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (Kv_div_le n i) (hR i)) (by norm_num)
    _ = (15 / 16 : ℝ) ^ n * (∑ i, (ReturnTables.Rd p q i : ℝ) * (growthVec i : ℝ)) / 8 := by
        rw [Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = 46 / 4 * (15 / 16 : ℝ) ^ n := by
        rw [h92]
        ring

theorem retLines_div_nonneg (p q : Fin 5) (n : ℕ) : 0 ≤ (retLines p q n : ℝ) / 4 ^ (n + 1) := by
  have : (0 : ℝ) ≤ retLines p q n := by exact_mod_cast retLines_nonneg p q n
  positivity

/-- The extra weight of the excursions at `ρ`: `(46/4) (ρ/(1 - 15ρ/16) - 16)`. -/
noncomputable def excExtra : ℝ := 46 / 4 * (rho / (1 - 15 / 16 * rho) - 16)

theorem excExtra_le : excExtra ≤ 1 / 1000 := by
  unfold excExtra rho
  norm_num

theorem excExtra_nonneg : 0 ≤ excExtra := by
  unfold excExtra rho
  norm_num

theorem hasSum_excess :
    HasSum (fun n : ℕ => 46 / 4 * ((15 / 16 : ℝ) ^ n * (rho ^ (n + 1) - 1))) excExtra := by
  have hr0 : (0 : ℝ) ≤ 15 / 16 * rho := by
    unfold rho
    norm_num
  have hr1 : (15 / 16 : ℝ) * rho < 1 := by
    unfold rho
    norm_num
  have h1 := (hasSum_geometric_of_lt_one hr0 hr1).mul_left rho
  have h2 := hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 15 / 16 by norm_num)
    (show (15 / 16 : ℝ) < 1 by norm_num)
  have h3 := (h1.sub h2).mul_left (46 / 4)
  have e1 : (fun n : ℕ => 46 / 4 * ((15 / 16 : ℝ) ^ n * (rho ^ (n + 1) - 1))) =
      fun n : ℕ => 46 / 4 * (rho * (15 / 16 * rho) ^ n - (15 / 16 : ℝ) ^ n) := by
    funext n
    ring
  have e2 : excExtra = 46 / 4 * (rho * (1 - 15 / 16 * rho)⁻¹ - (1 - (15 / 16 : ℝ))⁻¹) := by
    unfold excExtra
    ring
  rw [e1, e2]
  exact h3

theorem retLines_rho_le (p q : Fin 5) (n : ℕ) :
    (retLines p q n : ℝ) / 4 ^ (n + 1) * rho ^ (n + 1) ≤
      (retLines p q n : ℝ) / 4 ^ (n + 1) + 46 / 4 * ((15 / 16 : ℝ) ^ n * (rho ^ (n + 1) - 1)) := by
  have hr : 0 ≤ rho ^ (n + 1) - 1 := by
    have := one_le_pow₀ (n := n + 1) one_lt_rho.le
    linarith
  have key := mul_le_mul_of_nonneg_right (retLines_div_le p q n) hr
  have e : (retLines p q n : ℝ) / 4 ^ (n + 1) * rho ^ (n + 1) =
      (retLines p q n : ℝ) / 4 ^ (n + 1) +
        (retLines p q n : ℝ) / 4 ^ (n + 1) * (rho ^ (n + 1) - 1) := by
    ring
  have e2 : 46 / 4 * (15 / 16 : ℝ) ^ n * (rho ^ (n + 1) - 1) =
      46 / 4 * ((15 / 16 : ℝ) ^ n * (rho ^ (n + 1) - 1)) := by
    ring
  rw [e]
  linarith

theorem summable_retLines_rho (p q : Fin 5) :
    Summable fun n : ℕ => (retLines p q n : ℝ) / 4 ^ (n + 1) * rho ^ (n + 1) :=
  Summable.of_nonneg_of_le
    (fun n => mul_nonneg (retLines_div_nonneg p q n) (pow_nonneg rho_pos.le _))
    (retLines_rho_le p q) ((summable_returnProb p q).add hasSum_excess.summable)

/-- The excursions from `p` to `q`, with the weight `ρ` on each turn after the first. -/
noncomputable def excRho (p q : Fin 5) : ℝ :=
  ∑' n : ℕ, (retLines p q n : ℝ) / 4 ^ (n + 1) * rho ^ (n + 1)

theorem excRho_nonneg (p q : Fin 5) : 0 ≤ excRho p q :=
  tsum_nonneg fun n => mul_nonneg (retLines_div_nonneg p q n) (pow_nonneg rho_pos.le _)

theorem excRho_le (p q : Fin 5) : excRho p q ≤ returnProb p q + excExtra := by
  unfold excRho returnProb
  exact hasSum_le (retLines_rho_le p q) (summable_retLines_rho p q).hasSum
    ((summable_returnProb p q).hasSum.add hasSum_excess)

/-- The weight `ρ` of a turn, as an extended number. -/
noncomputable def rhoE : ℝ≥0∞ := ENNReal.ofReal rho

theorem tsum_middles_rho (p q : Fin 5) :
    ∑' n : ℕ, ((middles p q n).card : ℝ≥0∞) * 4⁻¹ ^ (n + 1) * rhoE ^ (n + 2) =
      ENNReal.ofReal (rho * excRho p q) := by
  have hnn : ∀ n : ℕ, 0 ≤ rho * ((retLines p q n : ℝ) / 4 ^ (n + 1) * rho ^ (n + 1)) := fun n =>
    mul_nonneg rho_pos.le (mul_nonneg (retLines_div_nonneg p q n) (pow_nonneg rho_pos.le _))
  rw [excRho, ← tsum_mul_left,
    ENNReal.ofReal_tsum_of_nonneg hnn ((summable_retLines_rho p q).mul_left rho)]
  refine tsum_congr fun n => ?_
  have hc : ((middles p q n).card : ℝ≥0∞) = ENNReal.ofReal (retLines p q n : ℝ) := by
    rw [← card_middles p q n]
    simp
  have hR : (0 : ℝ) ≤ retLines p q n := by exact_mod_cast retLines_nonneg p q n
  have hd : (0 : ℝ) ≤ (retLines p q n : ℝ) / 4 ^ (n + 1) := retLines_div_nonneg p q n
  rw [hc, rhoE, ← ENNReal.ofReal_pow rho_pos.le,
    show rho * ((retLines p q n : ℝ) / 4 ^ (n + 1) * rho ^ (n + 1)) =
      (retLines p q n : ℝ) / 4 ^ (n + 1) * rho ^ (n + 2) by ring,
    ENNReal.ofReal_mul hd, ofReal_div_four_pow _ hR (n + 1)]

/-- The excursions by their lines, with the weight `ρ` on each of their turns. -/
theorem tsum_lines_wt_rho (g : Fin 5 → Fin 5 → ℝ≥0∞) :
    ∑' x : Exc, g x.first x.last * wt x * rhoE ^ (x.n + 2) =
      ∑ p, ∑ q, g p q * ENNReal.ofReal (rho * excRho p q) := by
  rw [tsum_exc]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [← tsum_middles_rho, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [wt, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  ring

/-- One excursion after an arrival along `q`, without the closing turn, with `ρ` on each turn. -/
theorem tsum_leaves_rho (h k q : Fin 5) (v : Fin 5 → ℝ≥0∞) :
    ∑' y : Exc, (if Leaves h k q y.first then 4⁻¹ * wt y * rhoE ^ (y.n + 2) * v y.last else 0) =
      ∑ p, ∑ q', (if Leaves h k q p then (4⁻¹ : ℝ≥0∞) else 0) * v q' *
        ENNReal.ofReal (rho * excRho p q') := by
  have e1 := tsum_lines_wt_rho (fun p q' => (if Leaves h k q p then (4⁻¹ : ℝ≥0∞) else 0) * v q')
  have e2 : ∑' y : Exc, (if Leaves h k q y.first then 4⁻¹ * wt y * rhoE ^ (y.n + 2) * v y.last else 0) =
      ∑' y : Exc, (if Leaves h k q y.first then (4⁻¹ : ℝ≥0∞) else 0) * v y.last * wt y *
        rhoE ^ (y.n + 2) := by
    refine tsum_congr fun y => ?_
    split_ifs <;> ring
  rw [e2, e1]

theorem contSumN_mul_left (h k q : Fin 5) (N : ℕ) (c : ℝ≥0∞) (F : List Exc → ℝ≥0∞) :
    contSumN h k q N (fun l => c * F l) = c * contSumN h k q N F := by
  unfold contSumN
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun l => ?_
  split_ifs <;> ring

theorem rhoE_pow_turns_cons (y : Exc) :
    (fun l => rhoE ^ turns (y :: l)) = fun l => rhoE ^ (y.n + 2) * rhoE ^ turns l := by
  funext l
  rw [turns_cons, pow_add]

theorem contSumN_rho_succ (h k q : Fin 5) (N : ℕ) :
    contSumN h k q (N + 1) (fun l => rhoE ^ turns l) = ∑' y : Exc, if Leaves h k q y.first then
      4⁻¹ * wt y * rhoE ^ (y.n + 2) * contSumN h k y.last N (fun l => rhoE ^ turns l) else 0 := by
  rw [contSumN_succ]
  refine tsum_congr fun y => ?_
  split_ifs
  · rw [rhoE_pow_turns_cons, contSumN_mul_left]
    ring
  · rfl

/-- Finite facts of the chain of the arrival lines: its contraction of `boundN` and the size of the
departures. -/
theorem chain_facts : ∀ h k q : Fin 5, h ≠ k →
    400 * (∑ p : Fin 5, ∑ q' : Fin 5, (if Leaves h k q p then boundN k q' * retN p q' else 0)) ≤
      484 * 393 * boundN k q ∧
    (∑ p : Fin 5, ∑ q' : Fin 5, (if Leaves h k q p then boundN k q' else 0)) ≤ 196 := by
  decide +kernel

/-- **The chain of the arrival lines with `ρ` on each turn contracts `boundN` by `99/100`.** -/
theorem chain_real_le (h k : Fin 5) (hk : h ≠ k) (q : Fin 5) :
    ∑ p, ∑ q', (if Leaves h k q p then (1 / 4 : ℝ) else 0) * (boundN k q' : ℝ) *
      (rho * (returnProb p q' + excExtra)) ≤ 99 / 100 * (boundN k q : ℝ) := by
  obtain ⟨f1, f2⟩ := chain_facts h k q hk
  set S1 : ℝ := ∑ p : Fin 5, ∑ q' : Fin 5,
    ((if Leaves h k q p then boundN k q' * retN p q' else 0 : ℕ) : ℝ) with hS1
  set S2 : ℝ := ∑ p : Fin 5, ∑ q' : Fin 5, ((if Leaves h k q p then boundN k q' else 0 : ℕ) : ℝ)
    with hS2
  have g1 : 400 * S1 ≤ 484 * 393 * (boundN k q : ℝ) := by
    rw [hS1]
    exact_mod_cast f1
  have g2 : S2 ≤ 196 := by
    rw [hS2]
    exact_mod_cast f2
  have g2' : 0 ≤ S2 := by
    rw [hS2]
    positivity
  have e : ∑ p, ∑ q', (if Leaves h k q p then (1 / 4 : ℝ) else 0) * (boundN k q' : ℝ) *
      (rho * (returnProb p q' + excExtra)) = rho / 4 * (S1 / 121 + excExtra * S2) := by
    rw [hS1, hS2, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [returnProb_eq_retN]
    split_ifs <;> push_cast <;> ring
  have hb : (9 : ℝ) ≤ boundN k q := by
    unfold boundN
    split_ifs <;> norm_num
  have hε := excExtra_le
  have hε0 := excExtra_nonneg
  rw [e]
  have h1 : S1 / 121 ≤ 393 / 100 * (boundN k q : ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have h2 : excExtra * S2 ≤ 196 / 1000 := by
    calc excExtra * S2 ≤ 1 / 1000 * 196 := mul_le_mul hε g2 g2' (by norm_num)
      _ = 196 / 1000 := by norm_num
  have hr : rho / 4 * (S1 / 121 + excExtra * S2) ≤ rho / 4 * (393 / 100 * (boundN k q : ℝ) + 196 / 1000) :=
    mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by unfold rho; norm_num)
  have hr2 : rho / 4 * (393 / 100 * (boundN k q : ℝ) + 196 / 1000) ≤ 99 / 100 * (boundN k q : ℝ) := by
    unfold rho
    nlinarith
  linarith

theorem sum_sum_ofReal (f : Fin 5 → Fin 5 → ℝ) (hf : ∀ p q, 0 ≤ f p q) :
    ∑ p, ∑ q, ENNReal.ofReal (f p q) = ENNReal.ofReal (∑ p, ∑ q, f p q) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun p _ => Finset.sum_nonneg fun q _ => hf p q]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun q _ => hf p q]

theorem chain_rho_le (h k : Fin 5) (hk : h ≠ k) (N : ℕ) (q : Fin 5) :
    ∑ p, ∑ q', (if Leaves h k q p then (4⁻¹ : ℝ≥0∞) else 0) *
        ENNReal.ofReal ((99 / 100 : ℝ) ^ N * (boundN k q' : ℝ)) * ENNReal.ofReal (rho * excRho p q') ≤
      ENNReal.ofReal ((99 / 100 : ℝ) ^ (N + 1) * (boundN k q : ℝ)) := by
  have hterm : ∀ p q', (if Leaves h k q p then (4⁻¹ : ℝ≥0∞) else 0) *
      ENNReal.ofReal ((99 / 100 : ℝ) ^ N * (boundN k q' : ℝ)) * ENNReal.ofReal (rho * excRho p q') ≤
      ENNReal.ofReal ((99 / 100 : ℝ) ^ N * ((if Leaves h k q p then (1 / 4 : ℝ) else 0) *
        (boundN k q' : ℝ) * (rho * (returnProb p q' + excExtra)))) := by
    intro p q'
    split_ifs
    · have h4 : ENNReal.ofReal (1 / 4 : ℝ) = 4⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num
      have hA : (0 : ℝ) ≤ 1 / 4 * ((99 / 100 : ℝ) ^ N * (boundN k q' : ℝ)) := by positivity
      have hq : (0 : ℝ) ≤ 1 / 4 := by norm_num
      rw [show (99 / 100 : ℝ) ^ N * (1 / 4 * (boundN k q' : ℝ) * (rho * (returnProb p q' + excExtra))) =
          1 / 4 * ((99 / 100 : ℝ) ^ N * (boundN k q' : ℝ)) * (rho * (returnProb p q' + excExtra)) by ring,
        ENNReal.ofReal_mul hA, ENNReal.ofReal_mul hq, h4]
      exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (excRho_le p q') rho_pos.le)) zero_le
    · simp
  have hnn : ∀ p q', 0 ≤ (99 / 100 : ℝ) ^ N * ((if Leaves h k q p then (1 / 4 : ℝ) else 0) *
      (boundN k q' : ℝ) * (rho * (returnProb p q' + excExtra))) := by
    intro p q'
    have hP := returnProb_nonneg' p q'
    have hE := excExtra_nonneg
    split_ifs
    · exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (mul_nonneg rho_pos.le (add_nonneg hP hE)))
    · simp
  calc _ ≤ ∑ p, ∑ q', ENNReal.ofReal ((99 / 100 : ℝ) ^ N * ((if Leaves h k q p then (1 / 4 : ℝ) else 0) *
          (boundN k q' : ℝ) * (rho * (returnProb p q' + excExtra)))) :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q' _ => hterm p q'
    _ = ENNReal.ofReal (∑ p, ∑ q', (99 / 100 : ℝ) ^ N * ((if Leaves h k q p then (1 / 4 : ℝ) else 0) *
          (boundN k q' : ℝ) * (rho * (returnProb p q' + excExtra)))) := sum_sum_ofReal _ hnn
    _ ≤ ENNReal.ofReal ((99 / 100 : ℝ) ^ (N + 1) * (boundN k q : ℝ)) := by
        apply ENNReal.ofReal_le_ofReal
        have e : ∑ p, ∑ q', (99 / 100 : ℝ) ^ N * ((if Leaves h k q p then (1 / 4 : ℝ) else 0) *
            (boundN k q' : ℝ) * (rho * (returnProb p q' + excExtra))) =
            (99 / 100 : ℝ) ^ N * ∑ p, ∑ q', (if Leaves h k q p then (1 / 4 : ℝ) else 0) *
              (boundN k q' : ℝ) * (rho * (returnProb p q' + excExtra)) := by
          simp only [Finset.mul_sum]
        rw [e, pow_succ]
        have := chain_real_le h k hk q
        have hp : (0 : ℝ) ≤ (99 / 100 : ℝ) ^ N := by positivity
        calc (99 / 100 : ℝ) ^ N * ∑ p, ∑ q', (if Leaves h k q p then (1 / 4 : ℝ) else 0) *
              (boundN k q' : ℝ) * (rho * (returnProb p q' + excExtra))
            ≤ (99 / 100 : ℝ) ^ N * (99 / 100 * (boundN k q : ℝ)) := mul_le_mul_of_nonneg_left this hp
          _ = (99 / 100 : ℝ) ^ N * (99 / 100) * (boundN k q : ℝ) := by ring

/-- The continuations of `N` excursions, with `ρ` on each turn, weigh at most `(99/100)^N boundN`. -/
theorem contSumN_rho_le (h k : Fin 5) (hk : h ≠ k) (N : ℕ) : ∀ q : Fin 5,
    contSumN h k q N (fun l => rhoE ^ turns l) ≤
      ENNReal.ofReal ((99 / 100 : ℝ) ^ N * (boundN k q : ℝ)) := by
  induction N with
  | zero =>
    intro q
    simp only [contSumN_zero, turns_nil, pow_zero, mul_one, one_mul]
    have hb : (9 : ℝ) ≤ boundN k q := by
      unfold boundN
      split_ifs <;> norm_num
    split_ifs
    · calc (4⁻¹ : ℝ≥0∞) ≤ 1 := ENNReal.inv_le_one.2 (by norm_num)
        _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal (boundN k q : ℝ) := ENNReal.ofReal_le_ofReal (by linarith)
    · exact zero_le
  | succ N ih =>
    intro q
    rw [contSumN_rho_succ]
    calc _ ≤ ∑' y : Exc, (if Leaves h k q y.first then 4⁻¹ * wt y * rhoE ^ (y.n + 2) *
            ENNReal.ofReal ((99 / 100 : ℝ) ^ N * (boundN k y.last : ℝ)) else 0) := by
          refine ENNReal.tsum_le_tsum fun y => ?_
          split_ifs
          · exact mul_le_mul_of_nonneg_left (ih y.last) zero_le
          · exact le_refl _
      _ = ∑ p, ∑ q', (if Leaves h k q p then (4⁻¹ : ℝ≥0∞) else 0) *
            ENNReal.ofReal ((99 / 100 : ℝ) ^ N * (boundN k q' : ℝ)) *
              ENNReal.ofReal (rho * excRho p q') :=
          tsum_leaves_rho h k q (fun q' => ENNReal.ofReal ((99 / 100 : ℝ) ^ N * (boundN k q' : ℝ)))
      _ ≤ ENNReal.ofReal ((99 / 100 : ℝ) ^ (N + 1) * (boundN k q : ℝ)) := chain_rho_le h k hk N q

/-- The continuations after an arrival along `q`, with `ρ` on each turn, weigh at most `100 boundN`. -/
theorem contSum_rho_le (h k : Fin 5) (hk : h ≠ k) (q : Fin 5) :
    contSum h k q (fun l => rhoE ^ turns l) ≤ ENNReal.ofReal (100 * (boundN k q : ℝ)) := by
  rw [contSum_eq_tsum]
  have hg := hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 99 / 100 by norm_num)
    (show (99 / 100 : ℝ) < 1 by norm_num)
  have hs : HasSum (fun N : ℕ => (99 / 100 : ℝ) ^ N * (boundN k q : ℝ)) (100 * (boundN k q : ℝ)) := by
    have := hg.mul_right (boundN k q : ℝ)
    convert this using 1
    norm_num
  calc ∑' N, contSumN h k q N (fun l => rhoE ^ turns l)
      ≤ ∑' N : ℕ, ENNReal.ofReal ((99 / 100 : ℝ) ^ N * (boundN k q : ℝ)) :=
        ENNReal.tsum_le_tsum fun N => contSumN_rho_le h k hk N q
    _ = ENNReal.ofReal (100 * (boundN k q : ℝ)) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun N => by positivity) hs.summable, hs.tsum_eq]

theorem excRho_le_two (p q : Fin 5) : rho * excRho p q ≤ 2 := by
  have h1 := excRho_le p q
  have h2 : returnProb p q ≤ 25 / 121 := by
    rw [returnProb_eq_retN]
    unfold retN
    split_ifs <;> norm_num
  have h3 := excExtra_le
  have h4 := excRho_nonneg p q
  have h5 : rho ≤ 2 := by
    unfold rho
    norm_num
  have h6 : excRho p q ≤ 1 := by linarith
  nlinarith

/-- **The length of a first return has an exponential moment**: `E ρ^T ≤ 10000` for `ρ = 1 + 10⁻⁷`. -/
theorem wordSum_rho_le (h k : Fin 5) (hk : h ≠ k) :
    wordSum h k (fun l => rhoE ^ turns l) ≤ ENNReal.ofReal 10000 := by
  rw [wordSum_eq]
  have e : ∀ x : Exc, (if x.first = h then
      wt x * contSum h k x.last (fun l => rhoE ^ turns (x :: l)) else 0) ≤
      (if x.first = h then ENNReal.ofReal 1000 else 0) * wt x * rhoE ^ (x.n + 2) := by
    intro x
    split_ifs with hx
    · rw [rhoE_pow_turns_cons, contSum_mul_left]
      have hb : contSum h k x.last (fun l => rhoE ^ turns l) ≤ ENNReal.ofReal 1000 :=
        (contSum_rho_le h k hk x.last).trans (ENNReal.ofReal_le_ofReal (by
          unfold boundN
          split_ifs <;> norm_num))
      calc wt x * (rhoE ^ (x.n + 2) * contSum h k x.last (fun l => rhoE ^ turns l))
          ≤ wt x * (rhoE ^ (x.n + 2) * ENNReal.ofReal 1000) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb zero_le) zero_le
        _ = ENNReal.ofReal 1000 * wt x * rhoE ^ (x.n + 2) := by ring
    · exact zero_le
  have h1 := tsum_lines_wt_rho (fun p _ => if p = h then ENNReal.ofReal 1000 else 0)
  refine (ENNReal.tsum_le_tsum e).trans ((le_of_eq h1).trans ?_)
  have hterm : ∀ p q : Fin 5, (if p = h then ENNReal.ofReal 1000 else 0) *
      ENNReal.ofReal (rho * excRho p q) ≤
      ENNReal.ofReal ((if p = h then (1000 : ℝ) else 0) * 2) := by
    intro p q
    split_ifs
    · rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1000 by norm_num)]
      exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (excRho_le_two p q)) zero_le
    · simp
  calc ∑ p, ∑ q, (if p = h then ENNReal.ofReal 1000 else 0) * ENNReal.ofReal (rho * excRho p q)
      ≤ ∑ p : Fin 5, ∑ q : Fin 5, ENNReal.ofReal ((if p = h then (1000 : ℝ) else 0) * 2) :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hterm p q
    _ = ENNReal.ofReal (∑ p : Fin 5, ∑ q : Fin 5, (if p = h then (1000 : ℝ) else 0) * 2) :=
        sum_sum_ofReal _ fun p q => by split_ifs <;> norm_num
    _ ≤ ENNReal.ofReal 10000 := by
        apply ENNReal.ofReal_le_ofReal
        norm_num

theorem wordSum_rho_ne_top (h k : Fin 5) (hk : h ≠ k) :
    wordSum h k (fun l => rhoE ^ turns l) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (wordSum_rho_le h k hk)

/-- **The exponential moment of the length**, as an integrable function on the first returns. -/
theorem integrable_rho_pow (h k : Fin 5) (hk : h ≠ k) :
    MeasureTheory.Integrable (fun ω : Word h k => rho ^ turns ω.1) (returnPMF h k hk).toMeasure := by
  have hm : MeasureTheory.AEStronglyMeasurable (fun ω : Word h k => rho ^ turns ω.1)
      (returnPMF h k hk).toMeasure := (Measurable.of_discrete).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[(returnPMF h k hk).toMeasure] (fun ω : Word h k => rho ^ turns ω.1) :=
    Filter.Eventually.of_forall fun ω => pow_nonneg rho_pos.le _
  refine ⟨hm, ?_⟩
  rw [MeasureTheory.hasFiniteIntegral_iff_ofReal hnn,
    lintegral_return_word h k hk (fun l => ENNReal.ofReal (rho ^ turns l))]
  have e : (fun l => ENNReal.ofReal (rho ^ turns l)) = fun l => rhoE ^ turns l := by
    funext l
    rw [rhoE, ENNReal.ofReal_pow rho_pos.le]
  rw [e]
  exact lt_top_iff_ne_top.2 (wordSum_rho_ne_top h k hk)

/-! ## The tail of the length of a first return -/

theorem one_le_rhoE : 1 ≤ rhoE := ENNReal.one_le_ofReal.2 one_lt_rho.le

/-- The first return `k, h, k, h` of four turns, as a point of the probability space. -/
def squareWord (h k : Fin 5) (hk : h ≠ k) : Word h k :=
  ⟨[squareExc h k hk], isReturnWord_single h k _ rfl rfl⟩

theorem turns_squareWord (h k : Fin 5) (hk : h ≠ k) : turns (squareWord h k hk).1 = 4 := rfl

theorem measure_squareWord (h k : Fin 5) (hk : h ≠ k) :
    (returnPMF h k hk).toMeasure {squareWord h k hk} = 4⁻¹ ^ 4 := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), returnPMF_apply,
    turns_squareWord]

/-- **Markov's inequality with the exponential moment**: `Pr(T > n) ≤ 10000 ρ^-(n+1)`. -/
theorem measure_turns_gt_le (h k : Fin 5) (hk : h ≠ k) (n : ℕ) :
    (returnPMF h k hk).toMeasure {ω | n < turns ω.1} ≤ ENNReal.ofReal (10000 / rho ^ (n + 1)) := by
  have hsub : {ω : Word h k | n < turns ω.1} ⊆ {ω | rhoE ^ (n + 1) ≤ rhoE ^ turns ω.1} := by
    intro ω hω
    exact pow_le_pow_right₀ one_le_rhoE hω
  have hpos : rhoE ^ (n + 1) ≠ 0 :=
    pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one one_le_rhoE))
  have hfin : rhoE ^ (n + 1) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  calc (returnPMF h k hk).toMeasure {ω | n < turns ω.1}
      ≤ (returnPMF h k hk).toMeasure {ω | rhoE ^ (n + 1) ≤ rhoE ^ turns ω.1} :=
        MeasureTheory.measure_mono hsub
    _ ≤ (∫⁻ ω, rhoE ^ turns ω.1 ∂(returnPMF h k hk).toMeasure) / rhoE ^ (n + 1) :=
        MeasureTheory.meas_ge_le_lintegral_div (Measurable.of_discrete).aemeasurable hpos hfin
    _ = wordSum h k (fun l => rhoE ^ turns l) / rhoE ^ (n + 1) := by
        rw [lintegral_return_word h k hk (fun l => rhoE ^ turns l)]
    _ ≤ ENNReal.ofReal 10000 / rhoE ^ (n + 1) :=
        ENNReal.div_le_div_right (wordSum_rho_le h k hk) _
    _ = ENNReal.ofReal (10000 / rho ^ (n + 1)) := by
        rw [rhoE, ← ENNReal.ofReal_pow rho_pos.le, ← ENNReal.ofReal_div_of_pos (pow_pos rho_pos _)]

/-- **The tail of the length of a first return**: `Pr(T > 80 m) ≤ (1 - 4^(-80))^m`. -/
theorem tail_turns (h k : Fin 5) (hk : h ≠ k) (m : ℕ) :
    (returnPMF h k hk).toMeasure {ω | 80 * m < turns ω.1} ≤
      ENNReal.ofReal ((1 - (4 : ℝ)⁻¹ ^ 80) ^ m) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp only [pow_zero, ENNReal.ofReal_one]
    exact MeasureTheory.prob_le_one
  by_cases hbig : 4 ^ 76 ≤ m
  · -- far out: Markov's inequality with the exponential moment
    refine (measure_turns_gt_le h k hk (80 * m)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hr : (0 : ℝ) < rho ^ (80 * m + 1) := pow_pos rho_pos _
    rw [div_le_iff₀ hr]
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 10 ^ 7 by norm_num) 80
    have h80 : (1 : ℝ) + 8 / 10 ^ 6 ≤ rho ^ 80 := by
      unfold rho
      push_cast at hb
      linarith
    have h80' : rho ^ 80 ≤ 2 := by
      calc rho ^ 80 ≤ (1001 / 1000 : ℝ) ^ 80 :=
            pow_le_pow_left₀ rho_pos.le (by unfold rho; norm_num) 80
        _ ≤ 2 := by norm_num
    have hε : (4 : ℝ)⁻¹ ^ 80 ≤ 1 / 10 ^ 7 := by norm_num
    have hε0 : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ 80 := by positivity
    have hPe : rho ^ 80 * (4 : ℝ)⁻¹ ^ 80 ≤ 2 * (1 / 10 ^ 7) :=
      mul_le_mul h80' hε hε0 (by norm_num)
    set A : ℝ := rho ^ 80 * (1 - (4 : ℝ)⁻¹ ^ 80) with hA
    have hA1 : (1 : ℝ) + 1 / 10 ^ 6 ≤ A := by
      have e : A = rho ^ 80 - rho ^ 80 * (4 : ℝ)⁻¹ ^ 80 := by
        rw [hA]
        ring
      rw [e]
      linarith
    have hpow : (1 : ℝ) + (m : ℝ) * (1 / 10 ^ 6) ≤ A ^ m := by
      have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ A - 1 by linarith) m
      have e : (1 : ℝ) + (A - 1) = A := by ring
      rw [e] at h1
      have h2 : (m : ℝ) * (1 / 10 ^ 6) ≤ (m : ℝ) * (A - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m)
      linarith
    have hm76 : (4 : ℝ) ^ 76 ≤ m := by exact_mod_cast hbig
    have h76 : (10000 : ℝ) ≤ 1 + (4 : ℝ) ^ 76 * (1 / 10 ^ 6) := by norm_num
    have hmono : (1 - (4 : ℝ)⁻¹ ^ 80) ^ m * rho ^ (80 * m) ≤
        (1 - (4 : ℝ)⁻¹ ^ 80) ^ m * rho ^ (80 * m + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_lt_rho.le (by omega))
        (pow_nonneg (by norm_num) m)
    have hAm : A ^ m = (1 - (4 : ℝ)⁻¹ ^ 80) ^ m * rho ^ (80 * m) := by
      rw [hA, mul_pow, ← pow_mul]
      ring
    calc (10000 : ℝ) ≤ 1 + (m : ℝ) * (1 / 10 ^ 6) := by nlinarith
      _ ≤ A ^ m := hpow
      _ = (1 - (4 : ℝ)⁻¹ ^ 80) ^ m * rho ^ (80 * m) := hAm
      _ ≤ (1 - (4 : ℝ)⁻¹ ^ 80) ^ m * rho ^ (80 * m + 1) := hmono
  · -- near: the square of four turns is not in the tail
    have hsq : squareWord h k hk ∉ {ω : Word h k | 80 * m < turns ω.1} := by
      simp only [Set.mem_setOf_eq, turns_squareWord]
      omega
    have hdisj : Disjoint {ω : Word h k | 80 * m < turns ω.1} {squareWord h k hk} :=
      Set.disjoint_singleton_right.2 hsq
    have hadd : (returnPMF h k hk).toMeasure {ω | 80 * m < turns ω.1} +
        (returnPMF h k hk).toMeasure {squareWord h k hk} ≤ 1 := by
      rw [← MeasureTheory.measure_union hdisj (measurableSet_singleton _)]
      exact MeasureTheory.prob_le_one
    rw [measure_squareWord] at hadd
    have hle : (returnPMF h k hk).toMeasure {ω | 80 * m < turns ω.1} ≤ 1 - 4⁻¹ ^ 4 :=
      ENNReal.le_sub_of_add_le_right (ENNReal.pow_ne_top (by simp)) hadd
    refine hle.trans ?_
    have hconv : ENNReal.ofReal (1 - (4 : ℝ)⁻¹ ^ 4) = 1 - 4⁻¹ ^ 4 := by
      rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    rw [← hconv]
    refine ENNReal.ofReal_le_ofReal ?_
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(4 : ℝ)⁻¹ ^ 80 by norm_num) m
    have e : (1 : ℝ) + -(4 : ℝ)⁻¹ ^ 80 = 1 - (4 : ℝ)⁻¹ ^ 80 := by ring
    rw [e] at hb
    have hm' : (m : ℝ) ≤ 4 ^ 76 := by
      have : m ≤ 4 ^ 76 := le_of_lt (not_le.1 hbig)
      exact_mod_cast this
    have h1 : (m : ℝ) * (4 : ℝ)⁻¹ ^ 80 ≤ 4 ^ 76 * (4 : ℝ)⁻¹ ^ 80 :=
      mul_le_mul_of_nonneg_right hm' (by positivity)
    have h2 : (4 : ℝ) ^ 76 * (4 : ℝ)⁻¹ ^ 80 = (4 : ℝ)⁻¹ ^ 4 := by norm_num
    linarith

/-! ## The root of the series of returns -/

section Root

open Filter Topology

/-- The phase of a return with the reading `y` at the phases `p = (v, u)`: `-i (v y + u)`, real-linear in
`p`. -/
noncomputable def phaseCLM (y : ℝ) : ℝ × ℝ →L[ℝ] ℂ :=
  (-Complex.I) • (Complex.ofRealCLM.comp
    (y • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem phaseCLM_apply (y : ℝ) (p : ℝ × ℝ) :
    phaseCLM y p = -(Complex.I * ((p.1 * y + p.2 : ℝ) : ℂ)) := by
  simp only [phaseCLM, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Complex.ofRealCLM_apply, smul_eq_mul]
  push_cast
  ring

theorem norm_exp_phaseCLM (y : ℝ) (p : ℝ × ℝ) : ‖Complex.exp (phaseCLM y p)‖ = 1 := by
  rw [phaseCLM_apply, Complex.norm_exp]
  simp

theorem norm_phaseCLM_le (y : ℝ) : ‖phaseCLM y‖ ≤ |y| + 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  rw [phaseCLM_apply, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
  calc ‖(p.1 * y + p.2 : ℝ)‖ ≤ ‖p.1 * y‖ + ‖p.2‖ := norm_add_le _ _
    _ = ‖p.1‖ * |y| + ‖p.2‖ := by rw [norm_mul, Real.norm_eq_abs y]
    _ ≤ ‖p‖ * |y| + ‖p‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (norm_fst_le p) (abs_nonneg y)) (norm_snd_le p)
    _ = (|y| + 1) * ‖p‖ := by ring

/-- The term of one return in the series of returns, `z^T e^{-i(vY + u)}`. -/
noncomputable def retTermC (n : ℕ) (y : ℝ) (p : ℝ × ℝ) (z : ℂ) : ℂ :=
  z ^ n * Complex.exp (phaseCLM y p)

/-- Its derivative in the phases. -/
noncomputable def retTermD1 (n : ℕ) (y : ℝ) (p : ℝ × ℝ) (z : ℂ) : ℝ × ℝ →L[ℝ] ℂ :=
  (z ^ n * Complex.exp (phaseCLM y p)) • phaseCLM y

/-- Its derivative in `z`. -/
noncomputable def retTermD2 (n : ℕ) (y : ℝ) (p : ℝ × ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  ((n : ℂ) * z ^ (n - 1) * Complex.exp (phaseCLM y p)) • ContinuousLinearMap.id ℝ ℂ

theorem hasFDerivAt_retTerm1 (n : ℕ) (y : ℝ) (p : ℝ × ℝ) (z : ℂ) :
    HasFDerivAt (fun p => retTermC n y p z) (retTermD1 n y p z) p := by
  have h := ((phaseCLM y).hasFDerivAt (x := p)).cexp.const_mul (z ^ n)
  unfold retTermC retTermD1
  convert h using 1
  rw [smul_smul]

theorem hasFDerivAt_retTerm2 (n : ℕ) (y : ℝ) (p : ℝ × ℝ) (z : ℂ) :
    HasFDerivAt (fun z => retTermC n y p z) (retTermD2 n y p z) z := by
  have h1 : HasDerivAt (fun w : ℂ => w ^ n * Complex.exp (phaseCLM y p))
      ((n : ℂ) * z ^ (n - 1) * Complex.exp (phaseCLM y p)) z :=
    (hasDerivAt_pow n z).mul_const _
  have h2 := h1.hasFDerivAt.restrictScalars ℝ
  unfold retTermC retTermD2
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  simp [mul_comm]

theorem norm_retTermC (n : ℕ) (y : ℝ) (p : ℝ × ℝ) (z : ℂ) : ‖retTermC n y p z‖ = ‖z‖ ^ n := by
  rw [retTermC, norm_mul, norm_pow, norm_exp_phaseCLM, mul_one]

theorem norm_retTermD1_le (n : ℕ) (y : ℝ) (p : ℝ × ℝ) (z : ℂ) :
    ‖retTermD1 n y p z‖ ≤ ‖z‖ ^ n * (|y| + 1) := by
  rw [retTermD1]
  refine (norm_smul_le (z ^ n * Complex.exp (phaseCLM y p)) (phaseCLM y)).trans ?_
  rw [norm_mul, norm_pow, norm_exp_phaseCLM, mul_one]
  exact mul_le_mul_of_nonneg_left (norm_phaseCLM_le y) (by positivity)

theorem norm_retTermD2_le (n : ℕ) (y : ℝ) (p : ℝ × ℝ) (z : ℂ) :
    ‖retTermD2 n y p z‖ ≤ n * ‖z‖ ^ (n - 1) := by
  rw [retTermD2]
  refine (norm_smul_le ((n : ℂ) * z ^ (n - 1) * Complex.exp (phaseCLM y p))
    (ContinuousLinearMap.id ℝ ℂ)).trans ?_
  rw [norm_mul, norm_mul, norm_pow, norm_exp_phaseCLM, mul_one, Complex.norm_natCast]
  calc (n : ℝ) * ‖z‖ ^ (n - 1) * ‖ContinuousLinearMap.id ℝ ℂ‖ ≤ n * ‖z‖ ^ (n - 1) * 1 :=
        mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by positivity)
    _ = n * ‖z‖ ^ (n - 1) := mul_one _

/-- A radius between one and `ρ` for the variable `z`. -/
noncomputable def rIn : ℝ := 1 + 1 / (2 * 10 ^ 7)

theorem one_lt_rIn : 1 < rIn := by
  unfold rIn
  norm_num

theorem rIn_le_rho : rIn ≤ rho := by
  unfold rIn rho
  norm_num

theorem natCast_mul_pow_le (n : ℕ) : (n : ℝ) * rIn ^ n ≤ 20000001 * rho ^ n := by
  have hq : (1 : ℝ) < 20000002 / 20000001 := by norm_num
  have h1 := CommonPhase.natCast_le_pow_div hq n
  have hq1 : (20000002 / 20000001 : ℝ) - 1 = 1 / 20000001 := by norm_num
  rw [hq1, div_div_eq_mul_div, div_one] at h1
  have e : (20000002 / 20000001 : ℝ) * rIn = rho := by
    unfold rIn rho
    norm_num
  have hrIn : 0 ≤ rIn ^ n := pow_nonneg (le_of_lt (lt_trans one_pos one_lt_rIn)) n
  calc (n : ℝ) * rIn ^ n ≤ (20000002 / 20000001 : ℝ) ^ n * 20000001 * rIn ^ n :=
        mul_le_mul_of_nonneg_right h1 hrIn
    _ = 20000001 * ((20000002 / 20000001 : ℝ) * rIn) ^ n := by
        rw [mul_pow]
        ring
    _ = 20000001 * rho ^ n := by rw [e]

/-- The constant of the domination of the terms and their derivatives. -/
noncomputable def domK : ℝ := 200000000

theorem rIn_pow_le (n : ℕ) : rIn ^ n ≤ rho ^ n :=
  pow_le_pow_left₀ (le_of_lt (lt_trans one_pos one_lt_rIn)) rIn_le_rho n

theorem bound_retTermC (e : ZMod 2) (h k : Fin 5) (ω : Word h k) (p : ℝ × ℝ) (z : ℂ)
    (hz : ‖z‖ ≤ rIn) : ‖retTermC (turns ω.1) (readY e h k ω.1) p z‖ ≤ domK * rho ^ turns ω.1 := by
  rw [norm_retTermC]
  have h1 : ‖z‖ ^ turns ω.1 ≤ rIn ^ turns ω.1 := pow_le_pow_left₀ (norm_nonneg _) hz _
  have h2 := rIn_pow_le (turns ω.1)
  have h3 : (0 : ℝ) ≤ rho ^ turns ω.1 := pow_nonneg rho_pos.le _
  unfold domK
  linarith

theorem bound_retTermD1 (e : ZMod 2) (h k : Fin 5) (hk : h ≠ k) (ω : Word h k) (p : ℝ × ℝ) (z : ℂ)
    (hz : ‖z‖ ≤ rIn) : ‖retTermD1 (turns ω.1) (readY e h k ω.1) p z‖ ≤ domK * rho ^ turns ω.1 := by
  have h1 := norm_retTermD1_le (turns ω.1) (readY e h k ω.1) p z
  have h2 := abs_readY_le e h k hk ω.1 ω.2
  have h3 : ‖z‖ ^ turns ω.1 ≤ rIn ^ turns ω.1 := pow_le_pow_left₀ (norm_nonneg _) hz _
  have h4 := natCast_mul_pow_le (turns ω.1)
  have h5 := rIn_pow_le (turns ω.1)
  have h6 : (0 : ℝ) ≤ rIn ^ turns ω.1 := pow_nonneg (le_of_lt (lt_trans one_pos one_lt_rIn)) _
  have h7 : (0 : ℝ) ≤ rho ^ turns ω.1 := pow_nonneg rho_pos.le _
  have h8 : ‖z‖ ^ turns ω.1 * (|readY e h k ω.1| + 1) ≤ rIn ^ turns ω.1 * (7 * (turns ω.1 : ℝ) + 100001) :=
    mul_le_mul h3 (by linarith) (by positivity) h6
  have h9 : rIn ^ turns ω.1 * (7 * (turns ω.1 : ℝ) + 100001) =
      7 * ((turns ω.1 : ℝ) * rIn ^ turns ω.1) + 100001 * rIn ^ turns ω.1 := by ring
  unfold domK
  linarith

theorem bound_retTermD2 (e : ZMod 2) (h k : Fin 5) (ω : Word h k) (p : ℝ × ℝ) (z : ℂ)
    (hz : ‖z‖ ≤ rIn) : ‖retTermD2 (turns ω.1) (readY e h k ω.1) p z‖ ≤ domK * rho ^ turns ω.1 := by
  have h1 := norm_retTermD2_le (turns ω.1) (readY e h k ω.1) p z
  have h2 : ‖z‖ ^ (turns ω.1 - 1) ≤ rIn ^ (turns ω.1 - 1) := pow_le_pow_left₀ (norm_nonneg _) hz _
  have h3 : rIn ^ (turns ω.1 - 1) ≤ rIn ^ turns ω.1 := pow_le_pow_right₀ one_lt_rIn.le (Nat.sub_le _ _)
  have h4 := natCast_mul_pow_le (turns ω.1)
  have h7 : (0 : ℝ) ≤ rho ^ turns ω.1 := pow_nonneg rho_pos.le _
  have h8 : (turns ω.1 : ℝ) * ‖z‖ ^ (turns ω.1 - 1) ≤ (turns ω.1 : ℝ) * rIn ^ turns ω.1 :=
    mul_le_mul_of_nonneg_left (h2.trans h3) (Nat.cast_nonneg _)
  unfold domK
  linarith

theorem aesm_word {X : Type*} [TopologicalSpace X] (h k : Fin 5) (hk : h ≠ k) (f : Word h k → X) :
    MeasureTheory.AEStronglyMeasurable f (returnPMF h k hk).toMeasure :=
  MeasureTheory.StronglyMeasurable.of_discrete.aestronglyMeasurable

theorem integrable_domK (h k : Fin 5) (hk : h ≠ k) :
    MeasureTheory.Integrable (fun ω : Word h k => domK * rho ^ turns ω.1)
      (returnPMF h k hk).toMeasure :=
  (integrable_rho_pow h k hk).const_mul domK

theorem integrable_retTermC (e : ZMod 2) (h k : Fin 5) (hk : h ≠ k) (p : ℝ × ℝ) (z : ℂ)
    (hz : ‖z‖ ≤ rIn) : MeasureTheory.Integrable
      (fun ω : Word h k => retTermC (turns ω.1) (readY e h k ω.1) p z) (returnPMF h k hk).toMeasure :=
  (integrable_domK h k hk).mono' (aesm_word h k hk _)
    (Filter.Eventually.of_forall fun ω => bound_retTermC e h k ω p z hz)

theorem integrable_retTermD1 (e : ZMod 2) (h k : Fin 5) (hk : h ≠ k) (p : ℝ × ℝ) (z : ℂ)
    (hz : ‖z‖ ≤ rIn) : MeasureTheory.Integrable
      (fun ω : Word h k => retTermD1 (turns ω.1) (readY e h k ω.1) p z) (returnPMF h k hk).toMeasure :=
  (integrable_domK h k hk).mono' (aesm_word h k hk _)
    (Filter.Eventually.of_forall fun ω => bound_retTermD1 e h k hk ω p z hz)

/-- **The series of returns** `E[z^T e^{-i(vY + u)}]` at the phases `p = (v, u)`. -/
noncomputable def retSeries (e : ZMod 2) (h k : Fin 5) (hk : h ≠ k) (p : ℝ × ℝ) (z : ℂ) : ℂ :=
  ∫ ω, retTermC (turns ω.1) (readY e h k ω.1) p z ∂(returnPMF h k hk).toMeasure

/-- Its derivative in the phases. -/
noncomputable def retSeriesD1 (e : ZMod 2) (h k : Fin 5) (hk : h ≠ k) (p : ℝ × ℝ) (z : ℂ) :
    ℝ × ℝ →L[ℝ] ℂ :=
  ∫ ω, retTermD1 (turns ω.1) (readY e h k ω.1) p z ∂(returnPMF h k hk).toMeasure

/-- Its derivative in `z`. -/
noncomputable def retSeriesD2 (e : ZMod 2) (h k : Fin 5) (hk : h ≠ k) (p : ℝ × ℝ) (z : ℂ) :
    ℂ →L[ℝ] ℂ :=
  ∫ ω, retTermD2 (turns ω.1) (readY e h k ω.1) p z ∂(returnPMF h k hk).toMeasure

theorem hasFDerivAt_retSeries1 (e : ZMod 2) (h k : Fin 5) (hk : h ≠ k) (p₀ : ℝ × ℝ) (z : ℂ)
    (hz : ‖z‖ ≤ rIn) :
    HasFDerivAt (fun p => retSeries e h k hk p z) (retSeriesD1 e h k hk p₀ z) p₀ := by
  unfold retSeries retSeriesD1
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := (returnPMF h k hk).toMeasure)
    (F := fun p ω => retTermC (turns ω.1) (readY e h k ω.1) p z)
    (F' := fun p ω => retTermD1 (turns ω.1) (readY e h k ω.1) p z)
    (bound := fun ω => domK * rho ^ turns ω.1) (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun p => aesm_word h k hk _)
    (integrable_retTermC e h k hk p₀ z hz) (aesm_word h k hk _)
    (Filter.Eventually.of_forall fun ω p _ => bound_retTermD1 e h k hk ω p z hz)
    (integrable_domK h k hk)
    (Filter.Eventually.of_forall fun ω p _ => hasFDerivAt_retTerm1 _ _ p z)

theorem hasFDerivAt_retSeries2 (e : ZMod 2) (h k : Fin 5) (hk : h ≠ k) (p : ℝ × ℝ) (z₀ : ℂ)
    (hz : ‖z₀‖ < rIn) :
    HasFDerivAt (fun z => retSeries e h k hk p z) (retSeriesD2 e h k hk p z₀) z₀ := by
  have hball : Metric.ball (0 : ℂ) rIn ∈ 𝓝 z₀ :=
    Metric.isOpen_ball.mem_nhds (by simpa using hz)
  unfold retSeries retSeriesD2
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := (returnPMF h k hk).toMeasure)
    (F := fun z ω => retTermC (turns ω.1) (readY e h k ω.1) p z)
    (F' := fun z ω => retTermD2 (turns ω.1) (readY e h k ω.1) p z)
    (bound := fun ω => domK * rho ^ turns ω.1) (s := Metric.ball (0 : ℂ) rIn) hball
    (Filter.Eventually.of_forall fun z => aesm_word h k hk _)
    (integrable_retTermC e h k hk p z₀ hz.le) (aesm_word h k hk _)
    (Filter.Eventually.of_forall fun ω z hz' =>
      bound_retTermD2 e h k ω p z (le_of_lt (by simpa using hz')))
    (integrable_domK h k hk)
    (Filter.Eventually.of_forall fun ω z _ => hasFDerivAt_retTerm2 _ _ p z)

theorem nhds_rIn : {q : (ℝ × ℝ) × ℂ | ‖q.2‖ < rIn} ∈ 𝓝 ((((0 : ℝ), (0 : ℝ)), (1 : ℂ))) :=
  (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds (by
    show ‖(1 : ℂ)‖ < rIn
    rw [norm_one]
    exact one_lt_rIn)

theorem continuousAt_retSeriesD1 (e : ZMod 2) (h k : Fin 5) (hk : h ≠ k) :
    ContinuousAt (fun q : (ℝ × ℝ) × ℂ => retSeriesD1 e h k hk q.1 q.2)
      (((0 : ℝ), (0 : ℝ)), (1 : ℂ)) := by
  unfold retSeriesD1
  refine MeasureTheory.continuousAt_of_dominated (bound := fun ω => domK * rho ^ turns ω.1)
    (Filter.Eventually.of_forall fun q => aesm_word h k hk _) ?_ (integrable_domK h k hk) ?_
  · filter_upwards [nhds_rIn] with q hq
    exact Filter.Eventually.of_forall fun ω => bound_retTermD1 e h k hk ω q.1 q.2 (le_of_lt hq)
  · refine Filter.Eventually.of_forall fun ω => ?_
    unfold retTermD1
    exact (((continuous_snd.pow _).mul (Complex.continuous_exp.comp
      ((phaseCLM _).continuous.comp continuous_fst))).smul continuous_const).continuousAt

theorem continuousAt_retSeriesD2 (e : ZMod 2) (h k : Fin 5) (hk : h ≠ k) :
    ContinuousAt (fun q : (ℝ × ℝ) × ℂ => retSeriesD2 e h k hk q.1 q.2)
      (((0 : ℝ), (0 : ℝ)), (1 : ℂ)) := by
  unfold retSeriesD2
  refine MeasureTheory.continuousAt_of_dominated (bound := fun ω => domK * rho ^ turns ω.1)
    (Filter.Eventually.of_forall fun q => aesm_word h k hk _) ?_ (integrable_domK h k hk) ?_
  · filter_upwards [nhds_rIn] with q hq
    exact Filter.Eventually.of_forall fun ω => bound_retTermD2 e h k ω q.1 q.2 (le_of_lt hq)
  · refine Filter.Eventually.of_forall fun ω => ?_
    unfold retTermD2
    exact (((continuous_const.mul (continuous_snd.pow _)).mul (Complex.continuous_exp.comp
      ((phaseCLM _).continuous.comp continuous_fst))).smul continuous_const).continuousAt

theorem retSeries_zero (e : ZMod 2) (h k : Fin 5) (hk : h ≠ k) :
    retSeries e h k hk ((0 : ℝ), (0 : ℝ)) 1 = 1 := by
  unfold retSeries retTermC
  simp [phaseCLM_apply]

theorem retSeriesD2_zero (e : ZMod 2) (h k : Fin 5) (hk : h ≠ k) :
    retSeriesD2 e h k hk ((0 : ℝ), (0 : ℝ)) 1 = (320 : ℝ) • ContinuousLinearMap.id ℝ ℂ := by
  unfold retSeriesD2 retTermD2
  have e1 : (fun ω : Word h k => ((turns ω.1 : ℂ) * (1 : ℂ) ^ (turns ω.1 - 1) *
      Complex.exp (phaseCLM (readY e h k ω.1) ((0 : ℝ), (0 : ℝ)))) • ContinuousLinearMap.id ℝ ℂ) =
      fun ω => (((turns ω.1 : ℝ) : ℂ)) • ContinuousLinearMap.id ℝ ℂ := by
    funext ω
    simp [phaseCLM_apply]
  rw [e1, integral_smul_const, integral_complex_ofReal, mean_turns h k hk]
  refine ContinuousLinearMap.ext fun w => ?_
  simp

theorem retSeriesD1_zero_apply (e : ZMod 2) (h k : Fin 5) (hk : h ≠ k) (x : ℝ × ℝ) :
    retSeriesD1 e h k hk ((0 : ℝ), (0 : ℝ)) 1 x =
      -(Complex.I * ((x.1 * restEnergyRatio + x.2 : ℝ) : ℂ)) := by
  unfold retSeriesD1
  rw [ContinuousLinearMap.integral_apply (integrable_retTermD1 e h k hk _ _ (by
    rw [norm_one]
    exact one_lt_rIn.le))]
  have e1 : (fun ω : Word h k => retTermD1 (turns ω.1) (readY e h k ω.1) ((0 : ℝ), (0 : ℝ)) 1 x) =
      fun ω => -(Complex.I * ((x.1 * readY e h k ω.1 + x.2 : ℝ) : ℂ)) := by
    funext ω
    simp [retTermD1, phaseCLM_apply]
  rw [e1]
  obtain ⟨iY, eY⟩ := mean_readY e h k hk
  have iA : MeasureTheory.Integrable (fun ω : Word h k => x.1 * readY e h k ω.1 + x.2)
      (returnPMF h k hk).toMeasure := (iY.const_mul x.1).add (MeasureTheory.integrable_const _)
  have eA : ∫ ω, (x.1 * readY e h k ω.1 + x.2) ∂(returnPMF h k hk).toMeasure =
      x.1 * restEnergyRatio + x.2 := by
    rw [MeasureTheory.integral_add (iY.const_mul x.1) (MeasureTheory.integrable_const _),
      MeasureTheory.integral_const_mul, eY]
    simp
  rw [MeasureTheory.integral_neg, MeasureTheory.integral_const_mul, integral_complex_ofReal, eA]

/-- **The root of the series of returns exists and moves smoothly**: near `(v, u) = (0, 0)` there is a
root `z(v, u)` of `E[z^T e^{-ivY} e^{-iu}] = 1` with `z(0, 0) = 1`; it is differentiable at `(0, 0)`, with
`E T · ∂_v z = i E Y = i R` and `E T · ∂_u z = i`, `E T = 320`. -/
theorem exists_root_of_returns (e : ZMod 2) (h k : Fin 5) (hk : h ≠ k) :
    ∃ z : ℝ × ℝ → ℂ, z (0, 0) = 1 ∧
      (∀ᶠ p in nhds ((0 : ℝ), (0 : ℝ)), ∫ ω, z p ^ turns ω.1 *
          Complex.exp (-(Complex.I * (p.1 : ℂ) * (readY e h k ω.1 : ℂ))) *
          Complex.exp (-(Complex.I * (p.2 : ℂ))) ∂(returnPMF h k hk).toMeasure = 1) ∧
      ∃ z' : ℝ × ℝ →L[ℝ] ℂ, HasFDerivAt z z' ((0 : ℝ), (0 : ℝ)) ∧
        z' (1, 0) * 320 = Complex.I * restEnergyRatio ∧ z' (0, 1) * 320 = Complex.I := by
  have df₁ : ∀ᶠ v in 𝓝 ((((0 : ℝ), (0 : ℝ)), (1 : ℂ))),
      HasFDerivAt (retSeries e h k hk · v.2) (retSeriesD1 e h k hk v.1 v.2) v.1 := by
    filter_upwards [nhds_rIn] with v hv
    exact hasFDerivAt_retSeries1 e h k hk v.1 v.2 (le_of_lt hv)
  have df₂ : ∀ᶠ v in 𝓝 ((((0 : ℝ), (0 : ℝ)), (1 : ℂ))),
      HasFDerivAt (retSeries e h k hk v.1 ·) (retSeriesD2 e h k hk v.1 v.2) v.2 := by
    filter_upwards [nhds_rIn] with v hv
    exact hasFDerivAt_retSeries2 e h k hk v.1 v.2 hv
  have cf₁ := continuousAt_retSeriesD1 e h k hk
  have cf₂ := continuousAt_retSeriesD2 e h k hk
  let E : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.smulOfNeZero ℝ ℂ (320 : ℝ) (by norm_num)).toContinuousLinearEquiv
  have hEapp : ∀ w, E w = 320 * w := by
    intro w
    show (320 : ℝ) • w = 320 * w
    rw [Complex.real_smul]
    norm_num
  have hE : (E : ℂ →L[ℝ] ℂ) = retSeriesD2 e h k hk ((0 : ℝ), (0 : ℝ)) 1 := by
    rw [retSeriesD2_zero]
    refine ContinuousLinearMap.ext fun w => ?_
    rw [ContinuousLinearEquiv.coe_coe, hEapp]
    simp [Complex.real_smul]
  have if₂u : (retSeriesD2 e h k hk ((0 : ℝ), (0 : ℝ)) 1).IsInvertible := ⟨E, hE⟩
  have hroot := eventually_apply_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u
  have hiff := (eventually_apply_eq_iff_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u).self_of_nhds
  have hderiv := (hasStrictFDerivAt_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u).hasFDerivAt
  have hinv : (retSeriesD2 e h k hk ((0 : ℝ), (0 : ℝ)) 1).inverse = E.symm := by
    rw [← hE, ContinuousLinearMap.inverse_equiv]
  have hsymm : ∀ w, E.symm w * 320 = w := by
    intro w
    have := hEapp (E.symm w)
    rw [ContinuousLinearEquiv.apply_symm_apply] at this
    rw [mul_comm]
    exact this.symm
  have hz' : ∀ x : ℝ × ℝ, (-(retSeriesD2 e h k hk ((0 : ℝ), (0 : ℝ)) 1).inverse ∘L
      retSeriesD1 e h k hk ((0 : ℝ), (0 : ℝ)) 1) x * 320 =
      -(retSeriesD1 e h k hk ((0 : ℝ), (0 : ℝ)) 1 x) := by
    intro x
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.neg_comp, hinv, ContinuousLinearEquiv.coe_coe]
    rw [neg_mul, hsymm]
  refine ⟨implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u, hiff.1 rfl, ?_, _, hderiv, ?_, ?_⟩
  · filter_upwards [hroot] with p hp
    have h1 : retSeries e h k hk ((0 : ℝ), (0 : ℝ)) 1 = 1 := retSeries_zero e h k hk
    refine Eq.trans ?_ (hp.trans h1)
    unfold retSeries retTermC
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [mul_assoc, ← Complex.exp_add, phaseCLM_apply]
    congr 2
    push_cast
    ring
  · calc _ = -(retSeriesD1 e h k hk ((0 : ℝ), (0 : ℝ)) 1 ((1 : ℝ), (0 : ℝ))) := hz' ((1 : ℝ), (0 : ℝ))
      _ = Complex.I * restEnergyRatio := by
          rw [retSeriesD1_zero_apply]
          push_cast
          ring
  · calc _ = -(retSeriesD1 e h k hk ((0 : ℝ), (0 : ℝ)) 1 ((0 : ℝ), (1 : ℝ))) := hz' ((0 : ℝ), (1 : ℝ))
      _ = Complex.I := by
          rw [retSeriesD1_zero_apply]
          push_cast
          ring

end Root

/-! ## The slope of the root on the walk, with nothing assumed -/

theorem one_le_turns (h k : Fin 5) (ω : Word h k) : 1 ≤ turns ω.1 := by
  obtain ⟨l, hl⟩ := ω
  cases l with
  | nil => exact absurd hl id
  | cons x l =>
    show 1 ≤ turns (x :: l)
    rw [turns_cons]
    omega

theorem abs_readY_le_turns (e : ZMod 2) (h k : Fin 5) (hk : h ≠ k) (ω : Word h k) :
    |readY e h k ω.1| ≤ 100007 * (turns ω.1 : ℝ) := by
  have h1 := abs_readY_le e h k hk ω.1 ω.2
  have h2 : (1 : ℝ) ≤ turns ω.1 := by exact_mod_cast one_le_turns h k ω
  linarith

/-- **The returns of the walk satisfy the hypotheses of the common phase, with nothing assumed**: the
root `z(v)` of the series of returns `E[z^T e^{-ivY}] = 1` exists near `v = 0`, `z(0) = 1`, it is
differentiable at `0`, and by `CommonPhase.root_slope_of_returns` (with the exponential moment of the length
and `|Y| ≤ 100007 T`, both derived on the walk) its slope times the mean length is `i` times the mean
reading: `z' · 320 = i R`. -/
theorem root_slope_walk (e : ZMod 2) (h k : Fin 5) (hk : h ≠ k) :
    ∃ z : ℝ → ℂ, ∃ z' : ℂ, z 0 = 1 ∧ HasDerivAt z z' 0 ∧
      (∀ᶠ v in nhds (0 : ℝ), ∫ ω, z v ^ turns ω.1 *
        Complex.exp (-(Complex.I * (v : ℂ) * (readY e h k ω.1 : ℂ))) ∂(returnPMF h k hk).toMeasure = 1) ∧
      z' * ((∫ ω, (turns ω.1 : ℝ) ∂(returnPMF h k hk).toMeasure : ℝ) : ℂ) =
        Complex.I * ((∫ ω, readY e h k ω.1 ∂(returnPMF h k hk).toMeasure : ℝ) : ℂ) ∧
      z' * 320 = Complex.I * restEnergyRatio := by
  obtain ⟨z2, hz20, hroot2, z2', hz2, -, -⟩ := exists_root_of_returns e h k hk
  have hz : HasDerivAt (fun v : ℝ => z2 (v, 0)) (z2' ((1 : ℝ), (0 : ℝ))) 0 := by
    have hinl : HasFDerivAt (fun v : ℝ => ((v, (0 : ℝ)) : ℝ × ℝ)) (ContinuousLinearMap.inl ℝ ℝ ℝ)
        (0 : ℝ) := (ContinuousLinearMap.inl ℝ ℝ ℝ).hasFDerivAt
    have h1 := (HasFDerivAt.comp (f := fun v : ℝ => ((v, (0 : ℝ)) : ℝ × ℝ)) (0 : ℝ) hz2 hinl).hasDerivAt
    exact h1
  have htend : Filter.Tendsto (ContinuousLinearMap.inl ℝ ℝ ℝ) (nhds 0) (nhds ((0 : ℝ), (0 : ℝ))) :=
    (ContinuousLinearMap.inl ℝ ℝ ℝ).continuous.tendsto' 0 ((0 : ℝ), (0 : ℝ)) (by simp)
  have hroot : ∀ᶠ v in nhds (0 : ℝ), ∫ ω, z2 (v, 0) ^ turns ω.1 *
      Complex.exp (-(Complex.I * (v : ℂ) * (readY e h k ω.1 : ℂ))) ∂(returnPMF h k hk).toMeasure = 1 := by
    filter_upwards [htend.eventually hroot2] with v hv
    simpa using hv
  have hslope := CommonPhase.root_slope_of_returns (returnPMF h k hk).toMeasure
    (fun ω => turns ω.1) (fun ω => readY e h k ω.1) Measurable.of_discrete Measurable.of_discrete
    rho one_lt_rho (integrable_rho_pow h k hk) 100007 (abs_readY_le_turns e h k hk)
    (fun v => z2 (v, 0)) _ hz20 hz hroot
  refine ⟨fun v => z2 (v, 0), z2' ((1 : ℝ), (0 : ℝ)), hz20, hz, hroot, hslope, ?_⟩
  rw [mean_turns h k hk, (mean_readY e h k hk).2] at hslope
  exact_mod_cast hslope

/-! ## The weak contact: chirality and helicity in a frame -/

section Weak

open Motion

variable {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-- The product `ω_C = γ_a γ_b γ_c` of the matrices of the three lines of space. -/
def omegaC (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (a b c : Fin 5) : Matrix (Fin 4) (Fin 4) ℂ :=
  γ a * γ b * γ c

/-- **The chirality** `Γ* = i β⁰ β^a β^b β^c`, with `β⁰ = γ_h` and `β^j = γ_h γ_j`. -/
noncomputable def chirality (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (h a b c : Fin 5) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Complex.I • (γ h * (γ h * γ a) * (γ h * γ b) * (γ h * γ c))

/-- A direction of space, `Γ(v) = ∑_{j ∈ C} v_j γ_j`, `C = {a, b, c}`. -/
noncomputable def spaceDir (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (a b c : Fin 5) (v : Fin 5 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ j ∈ ({a, b, c} : Finset (Fin 5)), (v j : ℂ) • γ j

/-- The projector on the chirality `σ`, `P_σ = (1 + σ Γ*)/2`. -/
noncomputable def chiralProj (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (h a b c : Fin 5) (σ : ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℂ) • (1 + (σ : ℂ) • chirality γ h a b c)

/-- `Γ* = -i ω_C`. -/
theorem chirality_eq (hγ : Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) :
    chirality γ h a b c = -(Complex.I • omegaC γ a b c) := by
  unfold chirality omegaC
  have e : γ h * (γ h * γ a) * (γ h * γ b) * (γ h * γ c) =
      (γ h * γ h) * γ a * (γ h * γ b * γ h) * γ c := by
    simp only [mul_assoc]
  rw [e, hγ.sq h, hγ.conj_ne hhb, one_mul, mul_neg, neg_mul, smul_neg]

/-- `ω_C² = -1`. -/
theorem omegaC_sq (hγ : Frame γ) {a b c : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    omegaC γ a b c * omegaC γ a b c = -1 := by
  unfold omegaC
  calc γ a * γ b * γ c * (γ a * γ b * γ c)
      = γ a * γ b * (γ c * γ a) * γ b * γ c := by simp only [mul_assoc]
    _ = -(γ a * (γ b * γ a) * γ c * γ b * γ c) := by
        rw [hγ.anti (Ne.symm hac)]
        simp only [mul_neg, neg_mul, mul_assoc]
    _ = γ a * γ a * γ b * γ c * γ b * γ c := by
        rw [hγ.anti (Ne.symm hab)]
        simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
    _ = γ b * (γ c * γ b) * γ c := by
        rw [hγ.sq a, one_mul]
        simp only [mul_assoc]
    _ = -(γ b * γ b * (γ c * γ c)) := by
        rw [hγ.anti (Ne.symm hbc)]
        simp only [mul_neg, neg_mul, mul_assoc]
    _ = -1 := by rw [hγ.sq b, hγ.sq c, one_mul]

/-- `ω_C` commutes with the matrices of the lines of space. -/
theorem omegaC_comm (hγ : Frame γ) {a b c : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {j : Fin 5} (hj : j ∈ ({a, b, c} : Finset (Fin 5))) :
    omegaC γ a b c * γ j = γ j * omegaC γ a b c := by
  unfold omegaC
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl
  · calc γ j * γ b * γ c * γ j = γ j * γ b * (γ c * γ j) := by simp only [mul_assoc]
      _ = -(γ j * (γ b * γ j) * γ c) := by
          rw [hγ.anti (Ne.symm hac)]
          simp only [mul_neg, neg_mul, mul_assoc]
      _ = γ j * (γ j * γ b * γ c) := by
          rw [hγ.anti (Ne.symm hab)]
          simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
  · have l : γ a * γ j * γ c * γ j = -(γ a * γ c) := by
      rw [show γ a * γ j * γ c * γ j = γ a * (γ j * γ c * γ j) by simp only [mul_assoc],
        hγ.conj_ne hbc, mul_neg]
    have r : γ j * (γ a * γ j * γ c) = -(γ a * γ c) := by
      rw [show γ j * (γ a * γ j * γ c) = γ j * γ a * γ j * γ c by simp only [mul_assoc],
        hγ.conj_ne (Ne.symm hab), neg_mul]
    rw [l, r]
  · have l : γ a * γ b * γ j * γ j = γ a * γ b := by
      rw [mul_assoc (γ a * γ b), hγ.sq, mul_one]
    have r : γ j * (γ a * γ b * γ j) = γ a * γ b := by
      calc γ j * (γ a * γ b * γ j) = γ j * γ a * γ b * γ j := by simp only [mul_assoc]
        _ = -(γ a * (γ j * γ b) * γ j) := by
            rw [hγ.anti (Ne.symm hac)]
            simp only [mul_neg, neg_mul, mul_assoc]
        _ = γ a * γ b * (γ j * γ j) := by
            rw [hγ.anti (Ne.symm hbc)]
            simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
        _ = γ a * γ b := by rw [hγ.sq, mul_one]
    rw [l, r]

/-- `ω_C` anticommutes with the matrix of a line outside space. -/
theorem omegaC_anti (hγ : Frame γ) {a b c t : Fin 5} (hta : t ≠ a) (htb : t ≠ b) (htc : t ≠ c) :
    omegaC γ a b c * γ t = -(γ t * omegaC γ a b c) := by
  unfold omegaC
  calc γ a * γ b * γ c * γ t = γ a * γ b * (γ c * γ t) := by simp only [mul_assoc]
    _ = -(γ a * (γ b * γ t) * γ c) := by
        rw [hγ.anti (Ne.symm htc)]
        simp only [mul_neg, neg_mul, mul_assoc]
    _ = γ a * γ t * γ b * γ c := by
        rw [hγ.anti (Ne.symm htb)]
        simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
    _ = -(γ t * (γ a * γ b * γ c)) := by
        rw [hγ.anti (Ne.symm hta)]
        simp only [mul_neg, neg_mul, mul_assoc]

/-- **`Γ*² = 1`.** -/
theorem chirality_sq (hγ : Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : chirality γ h a b c * chirality γ h a b c = 1 := by
  rw [chirality_eq hγ hhb, neg_mul_neg, smul_mul_smul_comm, omegaC_sq hγ hab hac hbc,
    Complex.I_mul_I]
  simp

/-- **`Γ*` commutes with every direction of space.** -/
theorem chirality_comm_spaceDir (hγ : Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (v : Fin 5 → ℝ) :
    chirality γ h a b c * spaceDir γ a b c v = spaceDir γ a b c v * chirality γ h a b c := by
  rw [chirality_eq hγ hhb]
  unfold spaceDir
  rw [neg_mul, mul_neg, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [smul_mul_smul_comm, smul_mul_smul_comm, omegaC_comm hγ hab hac hbc hj, mul_comm Complex.I]

/-- **Conjugation by the matrix of a line outside space reverses `Γ*`** (by `γ_h` or by `γ_k`). -/
theorem chirality_conj (hγ : Frame γ) {h a b c t : Fin 5} (hhb : h ≠ b) (hta : t ≠ a) (htb : t ≠ b)
    (htc : t ≠ c) : γ t * chirality γ h a b c * γ t = -chirality γ h a b c := by
  rw [chirality_eq hγ hhb, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_assoc,
    omegaC_anti hγ hta htb htc, mul_neg, ← mul_assoc, hγ.sq, one_mul, smul_neg, neg_neg]

/-- `Γ* P_σ = σ P_σ` for `σ = ±1`. -/
theorem chirality_mul_chiralProj (hγ : Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    chirality γ h a b c * chiralProj γ h a b c σ = (σ : ℂ) • chiralProj γ h a b c σ := by
  unfold chiralProj
  have hG := chirality_sq hγ hhb hab hac hbc
  rcases hσ with rfl | rfl
  · rw [Complex.ofReal_one, one_smul, one_smul, mul_smul_comm, mul_add, mul_one, hG, add_comm]
  · rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, neg_one_smul, mul_smul_comm, mul_add,
      mul_one, mul_neg, hG, ← smul_neg, neg_add, neg_neg, add_comm]

/-- `P_σ P_τ = 0` for `σ = -τ = ±1`, and `P_σ² = P_σ`. -/
theorem chiralProj_mul (hγ : Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (σ τ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) :
    chiralProj γ h a b c σ * chiralProj γ h a b c τ =
      if σ = τ then chiralProj γ h a b c σ else 0 := by
  have hG := chirality_sq hγ hhb hab hac hbc
  unfold chiralProj
  have e : ((1 / 2 : ℂ) • (1 + (σ : ℂ) • chirality γ h a b c)) *
      ((1 / 2 : ℂ) • (1 + (τ : ℂ) • chirality γ h a b c)) =
      ((1 / 4 : ℂ) * (1 + (σ : ℂ) * τ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
        ((1 / 4 : ℂ) * (σ + τ)) • chirality γ h a b c := by
    rw [smul_mul_smul_comm, mul_add, add_mul, add_mul, one_mul, one_mul, mul_one,
      smul_mul_smul_comm, hG]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [e]
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> norm_num <;>
    (ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring)

/-- The square of a direction of space is the square of its length. -/
theorem spaceDir_sq (hγ : Frame γ) (a b c : Fin 5) (v : Fin 5 → ℝ)
    (hv : ∑ j ∈ ({a, b, c} : Finset (Fin 5)), v j ^ 2 = 1) :
    spaceDir γ a b c v * spaceDir γ a b c v = 1 := by
  unfold spaceDir
  rw [hγ.sq_sum, hv]
  simp

/-- **The helicity of a massless direction**: on `D_σ(n) = P_σ (1 + Γ(n))/2`, `Γ* Γ(n) D_σ(n) = σ D_σ(n)`
for a unit direction `n` of space. -/
theorem helicity (hγ : Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (v : Fin 5 → ℝ)
    (hv : ∑ j ∈ ({a, b, c} : Finset (Fin 5)), v j ^ 2 = 1) :
    chirality γ h a b c * spaceDir γ a b c v *
        (chiralProj γ h a b c σ * ((1 / 2 : ℂ) • (1 + spaceDir γ a b c v))) =
      (σ : ℂ) • (chiralProj γ h a b c σ * ((1 / 2 : ℂ) • (1 + spaceDir γ a b c v))) := by
  set G := chirality γ h a b c with hGdef
  set N := spaceDir γ a b c v with hNdef
  set P := chiralProj γ h a b c σ with hPdef
  have hN2 : N * N = 1 := spaceDir_sq hγ a b c v hv
  have hGN : G * N = N * G := chirality_comm_spaceDir hγ hhb hab hac hbc v
  have hNP : N * P = P * N := by
    rw [hPdef]
    unfold chiralProj
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, mul_smul_comm,
      smul_mul_assoc, ← hGN]
  have hGP : G * P = (σ : ℂ) • P := chirality_mul_chiralProj hγ hhb hab hac hbc σ hσ
  calc G * N * (P * ((1 / 2 : ℂ) • (1 + N)))
      = G * (N * P) * ((1 / 2 : ℂ) • (1 + N)) := by simp only [mul_assoc]
    _ = G * (P * N) * ((1 / 2 : ℂ) • (1 + N)) := by rw [hNP]
    _ = (G * P) * ((1 / 2 : ℂ) • (N * (1 + N))) := by simp only [mul_assoc, mul_smul_comm]
    _ = ((σ : ℂ) • P) * ((1 / 2 : ℂ) • (1 + N)) := by rw [hGP, mul_add, mul_one, hN2, add_comm]
    _ = (σ : ℂ) • (P * ((1 / 2 : ℂ) • (1 + N))) := by rw [smul_mul_assoc]

end Weak

/-! ## The weak contact: traces in a frame, and the contact of the turn plane on two systems -/

section WeakContact

open Motion
open scoped Kronecker

variable {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-- A matrix that a matrix of the frame reverses by conjugation has trace zero. -/
theorem trace_eq_zero_of_conj (hγ : Frame γ) {t : Fin 5} {X : Matrix (Fin 4) (Fin 4) ℂ}
    (hX : γ t * X * γ t = -X) : X.trace = 0 := by
  have h2 : (γ t * X * γ t).trace = X.trace := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, hγ.sq, one_mul]
  rw [hX, Matrix.trace_neg] at h2
  linear_combination (-1 / 2 : ℂ) * h2

/-- `Γ*` commutes with the matrices of the lines of space. -/
theorem chirality_comm (hγ : Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {j : Fin 5} (hj : j ∈ ({a, b, c} : Finset (Fin 5))) :
    chirality γ h a b c * γ j = γ j * chirality γ h a b c := by
  rw [chirality_eq hγ hhb, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
    omegaC_comm hγ hab hac hbc hj]

/-- A matrix of a line outside space anticommutes with `Γ*`. -/
theorem gamma_mul_chirality (hγ : Frame γ) {h a b c t : Fin 5} (hhb : h ≠ b) (hta : t ≠ a)
    (htb : t ≠ b) (htc : t ≠ c) :
    γ t * chirality γ h a b c = -(chirality γ h a b c * γ t) := by
  have e := chirality_conj hγ hhb hta htb htc
  calc γ t * chirality γ h a b c = γ t * chirality γ h a b c * γ t * γ t := by
        rw [mul_assoc (γ t * chirality γ h a b c), hγ.sq, mul_one]
    _ = -(chirality γ h a b c * γ t) := by rw [e, neg_mul]

/-- Conjugation by the matrix of a line outside space reverses every direction of space. -/
theorem conj_spaceDir (hγ : Frame γ) {a b c t : Fin 5} (hta : t ≠ a) (htb : t ≠ b) (htc : t ≠ c)
    (v : Fin 5 → ℝ) : γ t * spaceDir γ a b c v * γ t = -spaceDir γ a b c v := by
  unfold spaceDir
  rw [hγ.conj_sum t ({a, b, c} : Finset (Fin 5)) (by simp [hta, htb, htc]) v,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_neg, neg_smul]

theorem trace_chirality (hγ : Frame γ) {h a b c : Fin 5} (hha : h ≠ a) (hhb : h ≠ b) (hhc : h ≠ c) :
    (chirality γ h a b c).trace = 0 :=
  trace_eq_zero_of_conj hγ (chirality_conj hγ hhb hha hhb hhc)

theorem trace_omegaC (hγ : Frame γ) {a b c t : Fin 5} (hta : t ≠ a) (htb : t ≠ b) (htc : t ≠ c) :
    (omegaC γ a b c).trace = 0 :=
  trace_eq_zero_of_conj hγ (t := t) (by
    rw [mul_assoc, omegaC_anti hγ hta htb htc, mul_neg, ← mul_assoc, hγ.sq, one_mul])

theorem trace_chirality_mul (hγ : Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {j : Fin 5} (hj : j ∈ ({a, b, c} : Finset (Fin 5))) :
    (chirality γ h a b c * γ j).trace = 0 := by
  obtain ⟨t, ht, htj⟩ : ∃ t ∈ ({a, b, c} : Finset (Fin 5)), t ≠ j := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact ⟨b, by simp, Ne.symm hab⟩
    · exact ⟨a, by simp, hab⟩
    · exact ⟨a, by simp, hac⟩
  refine trace_eq_zero_of_conj hγ (t := t) ?_
  calc γ t * (chirality γ h a b c * γ j) * γ t
      = (γ t * chirality γ h a b c) * (γ j * γ t) := by simp only [mul_assoc]
    _ = (chirality γ h a b c * γ t) * (γ j * γ t) := by rw [chirality_comm hγ hhb hab hac hbc ht]
    _ = chirality γ h a b c * (γ t * γ j * γ t) := by simp only [mul_assoc]
    _ = -(chirality γ h a b c * γ j) := by rw [hγ.conj_ne htj, mul_neg]

theorem trace_chirality_mul_mul (hγ : Frame γ) {h a b c : Fin 5} (hha : h ≠ a) (hhb : h ≠ b)
    (hhc : h ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {i j : Fin 5}
    (hi : i ∈ ({a, b, c} : Finset (Fin 5))) :
    (chirality γ h a b c * (γ i * γ j)).trace = 0 := by
  by_cases hij : i = j
  · subst hij
    rw [hγ.sq, mul_one]
    exact trace_chirality hγ hha hhb hhc
  · refine trace_eq_zero_of_conj hγ (t := i) ?_
    calc γ i * (chirality γ h a b c * (γ i * γ j)) * γ i
        = (γ i * chirality γ h a b c) * (γ i * (γ j * γ i)) := by simp only [mul_assoc]
      _ = (chirality γ h a b c * γ i) * (γ i * (γ j * γ i)) := by
          rw [chirality_comm hγ hhb hab hac hbc hi]
      _ = chirality γ h a b c * ((γ i * γ i) * (γ j * γ i)) := by simp only [mul_assoc]
      _ = chirality γ h a b c * (γ j * γ i) := by rw [hγ.sq, one_mul]
      _ = -(chirality γ h a b c * (γ i * γ j)) := by rw [hγ.anti (Ne.symm hij), mul_neg]

theorem trace_spaceDir (hγ : Frame γ) (a b c : Fin 5) (v : Fin 5 → ℝ) :
    (spaceDir γ a b c v).trace = 0 := by
  unfold spaceDir
  rw [Matrix.trace_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [Matrix.trace_smul, hγ.trace_eq_zero, smul_zero]

theorem trace_chirality_mul_spaceDir (hγ : Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (v : Fin 5 → ℝ) :
    (chirality γ h a b c * spaceDir γ a b c v).trace = 0 := by
  unfold spaceDir
  rw [Finset.mul_sum, Matrix.trace_sum]
  exact Finset.sum_eq_zero fun j hj => by
    rw [mul_smul_comm, Matrix.trace_smul, trace_chirality_mul hγ hhb hab hac hbc hj, smul_zero]

theorem trace_chirality_mul_spaceDir_mul (hγ : Frame γ) {h a b c : Fin 5} (hha : h ≠ a) (hhb : h ≠ b)
    (hhc : h ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (n m : Fin 5 → ℝ) :
    (chirality γ h a b c * (spaceDir γ a b c n * spaceDir γ a b c m)).trace = 0 := by
  unfold spaceDir
  rw [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [smul_mul_assoc, mul_smul_comm, Matrix.trace_smul,
    trace_chirality_mul_mul hγ hha hhb hhc hab hac hbc (j := j) hi, smul_zero]

/-- **The weight of a common helicity.** For two directions `n`, `m` of space and chiralities
`σ, τ = ±1`: `(1/16) Tr[P_{-σ} P_{-τ} (1 - Γ(n)) (1 + Γ(m))] = (1/8) δ_{στ} (1 - n·m)`. -/
theorem trace_helicity_weight (hγ : Frame γ) {h a b c : Fin 5} (hha : h ≠ a) (hhb : h ≠ b)
    (hhc : h ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (σ τ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hτ : τ = 1 ∨ τ = -1) (n m : Fin 5 → ℝ) :
    (1 / 16 : ℂ) * (chiralProj γ h a b c (-σ) * chiralProj γ h a b c (-τ) *
        ((1 - spaceDir γ a b c n) * (1 + spaceDir γ a b c m))).trace =
      if σ = τ then (1 / 8 : ℂ) * ((1 - ∑ j ∈ ({a, b, c} : Finset (Fin 5)), n j * m j : ℝ) : ℂ)
      else 0 := by
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> norm_num
  have hτ' : -τ = 1 ∨ -τ = -1 := by rcases hτ with rfl | rfl <;> norm_num
  rw [chiralProj_mul hγ hhb hab hac hbc (-σ) (-τ) hσ' hτ']
  by_cases hst : σ = τ
  · rw [if_pos (show -σ = -τ by rw [hst]), if_pos hst]
    have hY : (1 - spaceDir γ a b c n) * (1 + spaceDir γ a b c m) =
        1 + spaceDir γ a b c m - spaceDir γ a b c n - spaceDir γ a b c n * spaceDir γ a b c m := by
      noncomm_ring
    have e : (spaceDir γ a b c n * spaceDir γ a b c m).trace =
        ∑ i ∈ ({a, b, c} : Finset (Fin 5)), 4 * ((n i : ℂ) * (m i : ℂ)) :=
      hγ.trace_sum_mul_sum _ n m
    have hTY : ((1 - spaceDir γ a b c n) * (1 + spaceDir γ a b c m)).trace =
        4 - 4 * ((∑ j ∈ ({a, b, c} : Finset (Fin 5)), n j * m j : ℝ) : ℂ) := by
      rw [hY, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_one,
        trace_spaceDir hγ a b c m, trace_spaceDir hγ a b c n, e, Fintype.card_fin]
      push_cast
      rw [Finset.mul_sum]
      ring
    have hTGY : (chirality γ h a b c *
        ((1 - spaceDir γ a b c n) * (1 + spaceDir γ a b c m))).trace = 0 := by
      rw [hY, mul_sub, mul_sub, mul_add, mul_one, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add,
        trace_chirality hγ hha hhb hhc, trace_chirality_mul_spaceDir hγ hhb hab hac hbc m,
        trace_chirality_mul_spaceDir hγ hhb hab hac hbc n,
        trace_chirality_mul_spaceDir_mul hγ hha hhb hhc hab hac hbc n m]
      ring
    unfold chiralProj
    rw [smul_mul_assoc, add_mul, one_mul, smul_mul_assoc, Matrix.trace_smul, Matrix.trace_add,
      Matrix.trace_smul, hTY, hTGY]
    simp only [smul_eq_mul, mul_zero, add_zero]
    push_cast
    ring
  · rw [if_neg (show ¬(-σ = -τ) from fun e => hst (by linarith)), if_neg hst, zero_mul,
      Matrix.trace_zero, mul_zero]

/-! ### Two systems -/

theorem kron_mul_kron (A B C D : Matrix (Fin 4) (Fin 4) ℂ) :
    (A ⊗ₖ B) * (C ⊗ₖ D) = (A * C) ⊗ₖ (B * D) :=
  (Matrix.mul_kronecker_mul A C B D).symm

theorem kron_smul_smul (s : ℂ) (X Y : Matrix (Fin 4) (Fin 4) ℂ) :
    (s • X) ⊗ₖ (s • Y) = (s * s) • (X ⊗ₖ Y) := by
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]

theorem kron_neg_neg (X Y : Matrix (Fin 4) (Fin 4) ℂ) : (-X) ⊗ₖ (-Y) = X ⊗ₖ Y := by
  rw [← neg_one_smul ℂ X, ← neg_one_smul ℂ Y, kron_smul_smul]
  norm_num

/-- The directions of space read by both systems, `S = ∑_{j ∈ C} γ_j ⊗ γ_j`. -/
noncomputable def pairS (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (a b c : Fin 5) :
    Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  γ a ⊗ₖ γ a + γ b ⊗ₖ γ b + γ c ⊗ₖ γ c

/-- The planes of space read by both systems, `Π = ∑_{\{j, l\} ⊂ C} γ_j γ_l ⊗ γ_j γ_l`. -/
noncomputable def pairPi (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (a b c : Fin 5) :
    Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  (γ a * γ b) ⊗ₖ (γ a * γ b) + (γ a * γ c) ⊗ₖ (γ a * γ c) + (γ b * γ c) ⊗ₖ (γ b * γ c)

/-- The vector contact `𝒱 = 1 - ∑_{j ∈ C} γ_j ⊗ γ_j`. -/
noncomputable def contactV (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (a b c : Fin 5) :
    Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  1 - pairS γ a b c

/-- **The contact of the turn plane** in its expansion by the three lines of space,
`K = 𝒱 + Π - ω_C ⊗ ω_C` (eight times the projector on the plane of the turn). -/
noncomputable def contactK (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (a b c : Fin 5) :
    Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  contactV γ a b c + pairPi γ a b c - omegaC γ a b c ⊗ₖ omegaC γ a b c

/-- The axial contact `𝒜 = Γ* ⊗ Γ* - ∑_{j ∈ C} Σ_j ⊗ Σ_j`, `Σ_j = Γ* γ_j`. -/
noncomputable def contactA (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (h a b c : Fin 5) :
    Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  chirality γ h a b c ⊗ₖ chirality γ h a b c -
    ((chirality γ h a b c * γ a) ⊗ₖ (chirality γ h a b c * γ a) +
      (chirality γ h a b c * γ b) ⊗ₖ (chirality γ h a b c * γ b) +
      (chirality γ h a b c * γ c) ⊗ₖ (chirality γ h a b c * γ c))

/-- The left-chiral contact `K_L = [(1 - Γ*) ⊗ (1 - Γ*)] 𝒱`. -/
noncomputable def contactKL (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (h a b c : Fin 5) :
    Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  ((1 - chirality γ h a b c) ⊗ₖ (1 - chirality γ h a b c)) * contactV γ a b c

/-- The chiral parts of the contact, `R_σ = (P_σ ⊗ P_σ) K / 8`. -/
noncomputable def contactR (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (h a b c : Fin 5) (σ : ℝ) :
    Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  (1 / 8 : ℂ) • ((chiralProj γ h a b c σ ⊗ₖ chiralProj γ h a b c σ) * contactK γ a b c)

theorem omegaC_mul_a (hγ : Frame γ) {a b c : Fin 5} (hab : a ≠ b) (hac : a ≠ c) :
    omegaC γ a b c * γ a = γ b * γ c := by
  unfold omegaC
  calc γ a * γ b * γ c * γ a = γ a * γ b * (γ c * γ a) := by simp only [mul_assoc]
    _ = -(γ a * (γ b * γ a) * γ c) := by
        rw [hγ.anti (Ne.symm hac)]
        simp only [mul_neg, neg_mul, mul_assoc]
    _ = γ a * γ a * (γ b * γ c) := by
        rw [hγ.anti (Ne.symm hab)]
        simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
    _ = γ b * γ c := by rw [hγ.sq, one_mul]

theorem omegaC_mul_b (hγ : Frame γ) {a b c : Fin 5} (hbc : b ≠ c) :
    omegaC γ a b c * γ b = -(γ a * γ c) := by
  unfold omegaC
  calc γ a * γ b * γ c * γ b = γ a * (γ b * (γ c * γ b)) := by simp only [mul_assoc]
    _ = -(γ a * ((γ b * γ b) * γ c)) := by
        rw [hγ.anti (Ne.symm hbc)]
        simp only [mul_neg, neg_mul, mul_assoc]
    _ = -(γ a * γ c) := by rw [hγ.sq, one_mul]

theorem omegaC_mul_c (hγ : Frame γ) (a b c : Fin 5) : omegaC γ a b c * γ c = γ a * γ b := by
  unfold omegaC
  rw [mul_assoc, hγ.sq, mul_one]

theorem chirality_mul_a (hγ : Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b) (hac : a ≠ c) :
    chirality γ h a b c * γ a = -(Complex.I • (γ b * γ c)) := by
  rw [chirality_eq hγ hhb, neg_mul, smul_mul_assoc, omegaC_mul_a hγ hab hac]

theorem chirality_mul_b (hγ : Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hbc : b ≠ c) :
    chirality γ h a b c * γ b = Complex.I • (γ a * γ c) := by
  rw [chirality_eq hγ hhb, neg_mul, smul_mul_assoc, omegaC_mul_b hγ hbc, smul_neg, neg_neg]

theorem chirality_mul_c (hγ : Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) :
    chirality γ h a b c * γ c = -(Complex.I • (γ a * γ b)) := by
  rw [chirality_eq hγ hhb, neg_mul, smul_mul_assoc, omegaC_mul_c hγ]

/-- `Γ* ⊗ Γ* = -ω_C ⊗ ω_C`. -/
theorem chirality_kron (hγ : Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) :
    chirality γ h a b c ⊗ₖ chirality γ h a b c = -(omegaC γ a b c ⊗ₖ omegaC γ a b c) := by
  rw [chirality_eq hγ hhb, kron_neg_neg, kron_smul_smul, Complex.I_mul_I, neg_one_smul]

theorem chirality_kron_sq (hγ : Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    (chirality γ h a b c ⊗ₖ chirality γ h a b c) * (chirality γ h a b c ⊗ₖ chirality γ h a b c) = 1 := by
  rw [kron_mul_kron, chirality_sq hγ hhb hab hac hbc, Matrix.one_kronecker_one]

/-- `(Γ* ⊗ Γ*) S = -Π`. -/
theorem chirality_kron_mul_pairS (hγ : Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    (chirality γ h a b c ⊗ₖ chirality γ h a b c) * pairS γ a b c = -pairPi γ a b c := by
  unfold pairS pairPi
  simp only [mul_add, kron_mul_kron, chirality_mul_a hγ hhb hab hac, chirality_mul_b hγ hhb hbc,
    chirality_mul_c hγ hhb, kron_neg_neg, kron_smul_smul, Complex.I_mul_I, neg_one_smul]
  abel

theorem chirality_kron_comm_pairS (hγ : Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    (chirality γ h a b c ⊗ₖ chirality γ h a b c) * pairS γ a b c =
      pairS γ a b c * (chirality γ h a b c ⊗ₖ chirality γ h a b c) := by
  unfold pairS
  simp only [mul_add, add_mul, kron_mul_kron,
    chirality_comm hγ hhb hab hac hbc (j := a) (by simp),
    chirality_comm hγ hhb hab hac hbc (j := b) (by simp),
    chirality_comm hγ hhb hab hac hbc (j := c) (by simp)]

/-- `S² = 3 + 2 Π`. -/
theorem pairS_sq (hγ : Frame γ) {a b c : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    pairS γ a b c * pairS γ a b c = 3 • (1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) +
      2 • pairPi γ a b c := by
  unfold pairS pairPi
  simp only [add_mul, mul_add, kron_mul_kron, hγ.sq, Matrix.one_kronecker_one,
    hγ.anti (Ne.symm hab), hγ.anti (Ne.symm hac), hγ.anti (Ne.symm hbc), kron_neg_neg]
  abel

/-- In a ring: if `G² = 1`, `G` commutes with `S`, `G S = -P` and `S² = 3 + 2P`, then
`((1 + G)(1 - S))² = 8 (1 + G)(1 - S)`. -/
theorem ring_square_aux {R : Type*} [Ring R] (G S P : R) (hG : G * G = 1) (hGS : G * S = S * G)
    (hP : G * S = -P) (hS : S * S = 3 • (1 : R) + 2 • P) :
    ((1 + G) * (1 - S)) * ((1 + G) * (1 - S)) = 8 • ((1 + G) * (1 - S)) := by
  have hGP : G * P = -S := by
    have e : P = -(G * S) := by rw [hP, neg_neg]
    rw [e, mul_neg, ← mul_assoc, hG, one_mul]
  have hcomm : (1 - S) * (1 + G) = (1 + G) * (1 - S) := by
    have e1 : (1 - S) * (1 + G) = 1 + G - S - S * G := by noncomm_ring
    have e2 : (1 + G) * (1 - S) = 1 + G - S - G * S := by noncomm_ring
    rw [e1, e2, hGS]
  have hGG : (1 + G) * (1 + G) = 2 • (1 + G) := by
    have e : (1 + G) * (1 + G) = 1 + 2 • G + G * G := by noncomm_ring
    rw [e, hG]
    abel
  have hSS : (1 - S) * (1 - S) = 4 • (1 : R) - 2 • S + 2 • P := by
    have e : (1 - S) * (1 - S) = 1 - 2 • S + S * S := by noncomm_ring
    rw [e, hS]
    abel
  have hX : (1 + G) * (1 - S) = 1 + G - S + P := by
    have e : (1 + G) * (1 - S) = 1 + G - S - G * S := by noncomm_ring
    rw [e, hP, sub_neg_eq_add]
  have hprod : (2 • (1 + G)) * (4 • (1 : R) - 2 • S + 2 • P) =
      8 • (1 : R) + 8 • G - 4 • S - 4 • (G * S) + 4 • P + 4 • (G * P) := by
    noncomm_ring
  calc ((1 + G) * (1 - S)) * ((1 + G) * (1 - S))
      = (1 + G) * ((1 - S) * (1 + G)) * (1 - S) := by simp only [mul_assoc]
    _ = ((1 + G) * (1 + G)) * ((1 - S) * (1 - S)) := by rw [hcomm]; simp only [mul_assoc]
    _ = (2 • (1 + G)) * (4 • (1 : R) - 2 • S + 2 • P) := by rw [hGG, hSS]
    _ = 8 • (1 : R) + 8 • G - 4 • S - 4 • (G * S) + 4 • P + 4 • (G * P) := hprod
    _ = 8 • ((1 + G) * (1 - S)) := by
        rw [hP, hGP, hX]
        abel

/-- **`K = (1 + Γ* ⊗ Γ*) 𝒱`.** -/
theorem contactK_eq_mul (hγ : Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    contactK γ a b c = (1 + chirality γ h a b c ⊗ₖ chirality γ h a b c) * contactV γ a b c := by
  unfold contactK contactV
  rw [add_mul, one_mul, mul_sub, mul_one, chirality_kron_mul_pairS hγ hhb hab hac hbc,
    chirality_kron hγ hhb]
  abel

/-- **`𝒜 = (Γ* ⊗ Γ*) 𝒱`.** -/
theorem contactA_eq_mul (h a b c : Fin 5) :
    contactA γ h a b c = (chirality γ h a b c ⊗ₖ chirality γ h a b c) * contactV γ a b c := by
  unfold contactA contactV pairS
  simp only [mul_sub, mul_one, mul_add, kron_mul_kron]

/-- **`K = 𝒱 + 𝒜`.** -/
theorem contactK_eq_add (hγ : Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : contactK γ a b c = contactV γ a b c + contactA γ h a b c := by
  rw [contactA_eq_mul h a b c, contactK_eq_mul hγ hhb hab hac hbc, add_mul, one_mul]

/-- **`K² = 8 K`**: `K / 8` is a projector. -/
theorem contactK_sq (hγ : Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : contactK γ a b c * contactK γ a b c = (8 : ℂ) • contactK γ a b c := by
  rw [contactK_eq_mul hγ hhb hab hac hbc]
  unfold contactV
  rw [ring_square_aux _ _ _ (chirality_kron_sq hγ hhb hab hac hbc)
      (chirality_kron_comm_pairS hγ hhb hab hac hbc) (chirality_kron_mul_pairS hγ hhb hab hac hbc)
      (pairS_sq hγ hab hac hbc),
    show (8 : ℂ) = ((8 : ℕ) : ℂ) by norm_num, Nat.cast_smul_eq_nsmul]

/-- **`Tr K = 16`**: the projector `K / 8` has rank two. -/
theorem trace_contactK (hγ : Frame γ) {h a b c : Fin 5} (hha : h ≠ a) (hhb : h ≠ b) (hhc : h ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : (contactK γ a b c).trace = 16 := by
  unfold contactK contactV pairS pairPi
  simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_kronecker, Matrix.trace_one,
    hγ.trace_eq_zero, hγ.trace_mul, hab, hac, hbc, ↓reduceIte, trace_omegaC hγ hha hhb hhc,
    Fintype.card_prod, Fintype.card_fin]
  norm_num

/-- **`Tr K² = 128`.** -/
theorem trace_contactK_sq (hγ : Frame γ) {h a b c : Fin 5} (hha : h ≠ a) (hhb : h ≠ b) (hhc : h ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (contactK γ a b c * contactK γ a b c).trace = 128 := by
  rw [contactK_sq hγ hhb hab hac hbc, Matrix.trace_smul, trace_contactK hγ hha hhb hhc hab hac hbc,
    smul_eq_mul]
  norm_num

theorem chiralProj_comm_chirality {h a b c : Fin 5} (σ : ℝ) :
    chiralProj γ h a b c σ * chirality γ h a b c = chirality γ h a b c * chiralProj γ h a b c σ := by
  unfold chiralProj
  rw [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
    mul_smul_comm]

theorem chiralProj_mul_chirality (hγ : Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    chiralProj γ h a b c σ * chirality γ h a b c = (σ : ℂ) • chiralProj γ h a b c σ := by
  rw [chiralProj_comm_chirality, chirality_mul_chiralProj hγ hhb hab hac hbc σ hσ]

theorem chiralProj_comm_gamma (hγ : Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (σ : ℝ) {j : Fin 5} (hj : j ∈ ({a, b, c} : Finset (Fin 5))) :
    chiralProj γ h a b c σ * γ j = γ j * chiralProj γ h a b c σ := by
  unfold chiralProj
  rw [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
    mul_smul_comm, chirality_comm hγ hhb hab hac hbc hj]

/-- Conjugation by `γ_h` or `γ_k` exchanges the two chiralities. -/
theorem conj_chiralProj (hγ : Frame γ) {h a b c t : Fin 5} (hhb : h ≠ b) (hta : t ≠ a) (htb : t ≠ b)
    (htc : t ≠ c) (σ : ℝ) : γ t * chiralProj γ h a b c σ * γ t = chiralProj γ h a b c (-σ) := by
  unfold chiralProj
  rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, hγ.sq, mul_smul_comm, smul_mul_assoc,
    chirality_conj hγ hhb hta htb htc, smul_neg, Complex.ofReal_neg, neg_smul]

theorem trace_chiralProj (hγ : Frame γ) {h a b c : Fin 5} (hha : h ≠ a) (hhb : h ≠ b) (hhc : h ≠ c)
    (σ : ℝ) : (chiralProj γ h a b c σ).trace = 2 := by
  unfold chiralProj
  rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul,
    trace_chirality hγ hha hhb hhc, Fintype.card_fin]
  simp only [smul_eq_mul, mul_zero, add_zero]
  norm_num

theorem trace_chiralProj_mul_gamma (hγ : Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (σ : ℝ) {j : Fin 5} (hj : j ∈ ({a, b, c} : Finset (Fin 5))) :
    (chiralProj γ h a b c σ * γ j).trace = 0 := by
  unfold chiralProj
  rw [smul_mul_assoc, add_mul, one_mul, smul_mul_assoc, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_smul, hγ.trace_eq_zero, trace_chirality_mul hγ hhb hab hac hbc hj]
  simp

/-- The two chiral pairs add to `(1 + Γ* ⊗ Γ*)/2`. -/
theorem chiralPair_sum (h a b c : Fin 5) :
    chiralProj γ h a b c 1 ⊗ₖ chiralProj γ h a b c 1 +
        chiralProj γ h a b c (-1) ⊗ₖ chiralProj γ h a b c (-1) =
      (1 / 2 : ℂ) • (1 + chirality γ h a b c ⊗ₖ chirality γ h a b c) := by
  rw [← Matrix.one_kronecker_one]
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [chiralProj, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul,
    Complex.ofReal_one, Complex.ofReal_neg]
  ring

theorem chiralPair_mul_G (hγ : Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    (chiralProj γ h a b c σ ⊗ₖ chiralProj γ h a b c σ) *
        (chirality γ h a b c ⊗ₖ chirality γ h a b c) =
      chiralProj γ h a b c σ ⊗ₖ chiralProj γ h a b c σ := by
  rw [kron_mul_kron, chiralProj_mul_chirality hγ hhb hab hac hbc σ hσ, kron_smul_smul]
  have e : (σ : ℂ) * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [e, one_smul]

theorem chiralPair_sq (hγ : Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    (chiralProj γ h a b c σ ⊗ₖ chiralProj γ h a b c σ) *
        (chiralProj γ h a b c σ ⊗ₖ chiralProj γ h a b c σ) =
      chiralProj γ h a b c σ ⊗ₖ chiralProj γ h a b c σ := by
  rw [kron_mul_kron, chiralProj_mul hγ hhb hab hac hbc σ σ hσ hσ, if_pos rfl]

theorem chiralPair_comm_K (hγ : Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (σ : ℝ) :
    (chiralProj γ h a b c σ ⊗ₖ chiralProj γ h a b c σ) * contactK γ a b c =
      contactK γ a b c * (chiralProj γ h a b c σ ⊗ₖ chiralProj γ h a b c σ) := by
  have hG : Commute (chiralProj γ h a b c σ ⊗ₖ chiralProj γ h a b c σ)
      (chirality γ h a b c ⊗ₖ chirality γ h a b c) := by
    show _ * _ = _ * _
    rw [kron_mul_kron, kron_mul_kron, chiralProj_comm_chirality]
  have hS : Commute (chiralProj γ h a b c σ ⊗ₖ chiralProj γ h a b c σ) (pairS γ a b c) := by
    show _ * _ = _ * _
    unfold pairS
    simp only [mul_add, add_mul, kron_mul_kron,
      chiralProj_comm_gamma hγ hhb hab hac hbc σ (j := a) (by simp),
      chiralProj_comm_gamma hγ hhb hab hac hbc σ (j := b) (by simp),
      chiralProj_comm_gamma hγ hhb hab hac hbc σ (j := c) (by simp)]
  rw [contactK_eq_mul hγ hhb hab hac hbc]
  unfold contactV
  exact ((Commute.one_right _).add_right hG).mul_right ((Commute.one_right _).sub_right hS)

/-- **`K = 8 (R_+ + R_-)`.** -/
theorem contactK_eq_R (hγ : Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    contactK γ a b c = (8 : ℂ) • (contactR γ h a b c 1 + contactR γ h a b c (-1)) := by
  have hGG : (1 + chirality γ h a b c ⊗ₖ chirality γ h a b c) *
      (1 + chirality γ h a b c ⊗ₖ chirality γ h a b c) =
      (2 : ℂ) • (1 + chirality γ h a b c ⊗ₖ chirality γ h a b c) := by
    rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, chirality_kron_sq hγ hhb hab hac hbc,
      two_smul]
    abel
  unfold contactR
  rw [← smul_add, smul_smul, ← add_mul, chiralPair_sum, contactK_eq_mul hγ hhb hab hac hbc,
    smul_mul_assoc, ← mul_assoc, hGG, smul_mul_assoc, smul_smul, smul_smul]
  norm_num

/-- **`K_L = 16 R_-`.** -/
theorem contactKL_eq (hγ : Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : contactKL γ h a b c = (16 : ℂ) • contactR γ h a b c (-1) := by
  have h1 : 1 - chirality γ h a b c = (2 : ℂ) • chiralProj γ h a b c (-1) := by
    unfold chiralProj
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.ofReal_neg,
      Complex.ofReal_one]
    ring
  unfold contactKL contactR
  rw [h1, kron_smul_smul, contactK_eq_mul hγ hhb hab hac hbc, ← mul_assoc, mul_add, mul_one,
    chiralPair_mul_G hγ hhb hab hac hbc (-1) (Or.inr rfl), ← two_smul ℂ, smul_mul_assoc,
    smul_mul_assoc, smul_smul, smul_smul]
  norm_num

/-- The product of two chiral parts. -/
theorem contactR_mul (hγ : Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (σ τ : ℝ) :
    contactR γ h a b c σ * contactR γ h a b c τ =
      (1 / 64 : ℂ) • ((chiralProj γ h a b c σ ⊗ₖ chiralProj γ h a b c σ) *
        (chiralProj γ h a b c τ ⊗ₖ chiralProj γ h a b c τ) * (contactK γ a b c * contactK γ a b c)) := by
  unfold contactR
  rw [smul_mul_smul_comm]
  have e : ((chiralProj γ h a b c σ ⊗ₖ chiralProj γ h a b c σ) * contactK γ a b c) *
      ((chiralProj γ h a b c τ ⊗ₖ chiralProj γ h a b c τ) * contactK γ a b c) =
      (chiralProj γ h a b c σ ⊗ₖ chiralProj γ h a b c σ) *
        (chiralProj γ h a b c τ ⊗ₖ chiralProj γ h a b c τ) * (contactK γ a b c * contactK γ a b c) := by
    calc ((chiralProj γ h a b c σ ⊗ₖ chiralProj γ h a b c σ) * contactK γ a b c) *
          ((chiralProj γ h a b c τ ⊗ₖ chiralProj γ h a b c τ) * contactK γ a b c)
        = (chiralProj γ h a b c σ ⊗ₖ chiralProj γ h a b c σ) *
            ((contactK γ a b c * (chiralProj γ h a b c τ ⊗ₖ chiralProj γ h a b c τ)) *
              contactK γ a b c) := by simp only [mul_assoc]
      _ = (chiralProj γ h a b c σ ⊗ₖ chiralProj γ h a b c σ) *
            (((chiralProj γ h a b c τ ⊗ₖ chiralProj γ h a b c τ) * contactK γ a b c) *
              contactK γ a b c) := by rw [← chiralPair_comm_K hγ hhb hab hac hbc τ]
      _ = _ := by simp only [mul_assoc]
  rw [e]
  norm_num

/-- **`R_σ² = R_σ`** for `σ = ±1`. -/
theorem contactR_sq (hγ : Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    contactR γ h a b c σ * contactR γ h a b c σ = contactR γ h a b c σ := by
  rw [contactR_mul hγ hhb hab hac hbc, chiralPair_sq hγ hhb hab hac hbc σ hσ,
    contactK_sq hγ hhb hab hac hbc, mul_smul_comm, smul_smul]
  unfold contactR
  norm_num

/-- **`R_- R_+ = 0`.** -/
theorem contactR_mul_minus_plus (hγ : Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : contactR γ h a b c (-1) * contactR γ h a b c 1 = 0 := by
  rw [contactR_mul hγ hhb hab hac hbc, kron_mul_kron,
    chiralProj_mul hγ hhb hab hac hbc (-1) 1 (Or.inr rfl) (Or.inl rfl),
    if_neg (show ¬((-1 : ℝ) = 1) by norm_num),
    Matrix.zero_kronecker, zero_mul, smul_zero]

/-- **`Tr R_σ = 1`**: with `R_σ² = R_σ`, each chiral part has rank one. -/
theorem trace_contactR (hγ : Frame γ) {h a b c : Fin 5} (hha : h ≠ a) (hhb : h ≠ b) (hhc : h ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    (contactR γ h a b c σ).trace = 1 := by
  unfold contactR
  rw [contactK_eq_mul hγ hhb hab hac hbc, ← mul_assoc, mul_add, mul_one,
    chiralPair_mul_G hγ hhb hab hac hbc σ hσ, ← two_smul ℂ, smul_mul_assoc, smul_smul,
    Matrix.trace_smul]
  unfold contactV pairS
  rw [mul_sub, mul_one, mul_add, mul_add, kron_mul_kron, kron_mul_kron, kron_mul_kron, Matrix.trace_sub,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_kronecker, Matrix.trace_kronecker,
    Matrix.trace_kronecker, Matrix.trace_kronecker, trace_chiralProj hγ hha hhb hhc,
    trace_chiralProj_mul_gamma hγ hhb hab hac hbc σ (j := a) (by simp),
    trace_chiralProj_mul_gamma hγ hhb hab hac hbc σ (j := b) (by simp),
    trace_chiralProj_mul_gamma hγ hhb hab hac hbc σ (j := c) (by simp), smul_eq_mul]
  norm_num

/-- **`K R_σ = 8 R_σ`**: the contact reads each chiral part with the weight eight. -/
theorem contactK_mul_R (hγ : Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (σ : ℝ) :
    contactK γ a b c * contactR γ h a b c σ = (8 : ℂ) • contactR γ h a b c σ := by
  unfold contactR
  rw [mul_smul_comm, ← mul_assoc, ← chiralPair_comm_K hγ hhb hab hac hbc σ, mul_assoc,
    contactK_sq hγ hhb hab hac hbc, mul_smul_comm, smul_comm]

/-- **`K_L R_+ = 0`**: the left-chiral contact does not read the right-chiral part. -/
theorem contactKL_mul_R_plus (hγ : Frame γ) {h a b c : Fin 5} (hhb : h ≠ b) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : contactKL γ h a b c * contactR γ h a b c 1 = 0 := by
  rw [contactKL_eq hγ hhb hab hac hbc, smul_mul_assoc, contactR_mul_minus_plus hγ hhb hab hac hbc,
    smul_zero]

/-- **`Tr K_L² = 256`.** -/
theorem trace_contactKL_sq (hγ : Frame γ) {h a b c : Fin 5} (hha : h ≠ a) (hhb : h ≠ b) (hhc : h ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (contactKL γ h a b c * contactKL γ h a b c).trace = 256 := by
  rw [contactKL_eq hγ hhb hab hac hbc, smul_mul_smul_comm,
    contactR_sq hγ hhb hab hac hbc (-1) (Or.inr rfl), Matrix.trace_smul,
    trace_contactR hγ hha hhb hhc hab hac hbc (-1) (Or.inr rfl), smul_eq_mul]
  norm_num

/-- `γ_h ⊗ γ_h` commutes with the contact. -/
theorem pairH_comm_K (hγ : Frame γ) {h a b c : Fin 5} (hha : h ≠ a) (hhb : h ≠ b) (hhc : h ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (γ h ⊗ₖ γ h) * contactK γ a b c = contactK γ a b c * (γ h ⊗ₖ γ h) := by
  have hG : Commute (γ h ⊗ₖ γ h) (chirality γ h a b c ⊗ₖ chirality γ h a b c) := by
    show _ * _ = _ * _
    rw [kron_mul_kron, kron_mul_kron, gamma_mul_chirality hγ hhb hha hhb hhc, kron_neg_neg]
  have hS : Commute (γ h ⊗ₖ γ h) (pairS γ a b c) := by
    show _ * _ = _ * _
    unfold pairS
    simp only [mul_add, add_mul, kron_mul_kron, hγ.anti hha, hγ.anti hhb, hγ.anti hhc, kron_neg_neg]
  rw [contactK_eq_mul hγ hhb hab hac hbc]
  unfold contactV
  exact ((Commute.one_right _).add_right hG).mul_right ((Commute.one_right _).sub_right hS)

/-- **`H R_± H = R_∓`** with `H = γ_h ⊗ γ_h`: `H` exchanges the two chiral parts. -/
theorem conj_contactR (hγ : Frame γ) {h a b c : Fin 5} (hha : h ≠ a) (hhb : h ≠ b) (hhc : h ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (σ : ℝ) :
    (γ h ⊗ₖ γ h) * contactR γ h a b c σ * (γ h ⊗ₖ γ h) = contactR γ h a b c (-σ) := by
  unfold contactR
  rw [mul_smul_comm, smul_mul_assoc]
  congr 1
  calc (γ h ⊗ₖ γ h) * ((chiralProj γ h a b c σ ⊗ₖ chiralProj γ h a b c σ) * contactK γ a b c) *
        (γ h ⊗ₖ γ h)
      = (γ h ⊗ₖ γ h) * (chiralProj γ h a b c σ ⊗ₖ chiralProj γ h a b c σ) *
          (contactK γ a b c * (γ h ⊗ₖ γ h)) := by simp only [mul_assoc]
    _ = (γ h ⊗ₖ γ h) * (chiralProj γ h a b c σ ⊗ₖ chiralProj γ h a b c σ) *
          ((γ h ⊗ₖ γ h) * contactK γ a b c) := by
        rw [pairH_comm_K hγ hha hhb hhc hab hac hbc]
    _ = ((γ h ⊗ₖ γ h) * (chiralProj γ h a b c σ ⊗ₖ chiralProj γ h a b c σ) * (γ h ⊗ₖ γ h)) *
          contactK γ a b c := by simp only [mul_assoc]
    _ = (chiralProj γ h a b c (-σ) ⊗ₖ chiralProj γ h a b c (-σ)) * contactK γ a b c := by
        rw [kron_mul_kron, kron_mul_kron, conj_chiralProj hγ hhb hha hhb hhc σ]

end WeakContact

/-! ## Charge transfer: the step phases change no probability -/

section Transfer

/-- The step matrix `V_θ = diag(e^{iθ q_s})` of step charges `q`. -/
noncomputable def stepPhase (q : Fin 5 → ℝ) (θ : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.diagonal fun s => Complex.exp (Complex.I * θ * q s)

/-- `V_θ V_{-θ} = 1`. -/
theorem stepPhase_mul_neg (q : Fin 5 → ℝ) (θ : ℝ) : stepPhase q θ * stepPhase q (-θ) = 1 := by
  unfold stepPhase
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext s
  rw [← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  push_cast
  ring

/-- **`(V_θ Ξ V_θ⁻¹)_{ji} = e^{iθ(q_j - q_i)} Ξ_{ji}`.** -/
theorem transfer_entry (q : Fin 5 → ℝ) (θ : ℝ) (Ξ : Matrix (Fin 5) (Fin 5) ℂ) (j i : Fin 5) :
    (stepPhase q θ * Ξ * stepPhase q (-θ)) j i =
      Complex.exp (Complex.I * θ * (q j - q i)) * Ξ j i := by
  unfold stepPhase
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have e : Complex.exp (Complex.I * θ * ((q j : ℂ) - q i)) =
      Complex.exp (Complex.I * θ * q j) * Complex.exp (Complex.I * ((-θ : ℝ) : ℂ) * q i) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e]
  ring

/-- **The transfer phases leave every junction probability unchanged**: `|e^{iθ(q_j - q_i)} Ξ_{ji}| = |Ξ_{ji}|`. -/
theorem norm_transfer_entry (q : Fin 5 → ℝ) (θ : ℝ) (Ξ : Matrix (Fin 5) (Fin 5) ℂ) (j i : Fin 5) :
    ‖(stepPhase q θ * Ξ * stepPhase q (-θ)) j i‖ = ‖Ξ j i‖ := by
  rw [transfer_entry, norm_mul, Complex.norm_exp]
  simp

/-- With the charges of the lines (`Motion.charge`): the step from `i` to `j` carries the phase of the charge
transferred, `q_j - q_i`. -/
theorem transfer_entry_charge (h k : Fin 5) (θ : ℝ) (Ξ : Matrix (Fin 5) (Fin 5) ℂ) (j i : Fin 5) :
    (stepPhase (fun s => (Motion.charge h k s : ℝ)) θ * Ξ *
        stepPhase (fun s => (Motion.charge h k s : ℝ)) (-θ)) j i =
      Complex.exp (Complex.I * θ * ((Motion.charge h k j - Motion.charge h k i : ℚ) : ℝ)) * Ξ j i := by
  simp only [transfer_entry, Rat.cast_sub, Complex.ofReal_sub]

end Transfer

/-! ## The contact of the turn plane as three tests of the lines of space -/

section LineTests

open scoped Kronecker

variable {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-- The test of the line `j` on two systems, `n̂_j = (1 - γ_j ⊗ γ_j)/2`. -/
noncomputable def lineTest (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (j : Fin 5) :
    Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  (1 / 2 : ℂ) • (1 - γ j ⊗ₖ γ j)

/-- Each test is a projector. -/
theorem lineTest_sq (hγ : Motion.Frame γ) (j : Fin 5) : lineTest γ j * lineTest γ j = lineTest γ j := by
  have hA : (γ j ⊗ₖ γ j) * (γ j ⊗ₖ γ j) = 1 := by
    rw [kron_mul_kron, hγ.sq, Matrix.one_kronecker_one]
  have e : (1 - γ j ⊗ₖ γ j) * (1 - γ j ⊗ₖ γ j) =
      1 - γ j ⊗ₖ γ j - γ j ⊗ₖ γ j + (γ j ⊗ₖ γ j) * (γ j ⊗ₖ γ j) := by
    noncomm_ring
  unfold lineTest
  rw [smul_mul_smul_comm, e, hA]
  ext x y
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- **`8 n̂_a n̂_b n̂_c = 𝒱 + Π - ω_C ⊗ ω_C = K`**: the expansion of the product of the three tests. -/
theorem eight_lineTests (a b c : Fin 5) :
    (8 : ℂ) • (lineTest γ a * lineTest γ b * lineTest γ c) = contactK γ a b c := by
  have e : (1 - γ a ⊗ₖ γ a) * (1 - γ b ⊗ₖ γ b) * (1 - γ c ⊗ₖ γ c) =
      1 - (γ a ⊗ₖ γ a + γ b ⊗ₖ γ b + γ c ⊗ₖ γ c) +
        ((γ a ⊗ₖ γ a) * (γ b ⊗ₖ γ b) + (γ a ⊗ₖ γ a) * (γ c ⊗ₖ γ c) +
          (γ b ⊗ₖ γ b) * (γ c ⊗ₖ γ c)) -
        (γ a ⊗ₖ γ a) * (γ b ⊗ₖ γ b) * (γ c ⊗ₖ γ c) := by
    noncomm_ring
  unfold lineTest contactK contactV pairS pairPi omegaC
  rw [smul_mul_smul_comm, smul_mul_smul_comm, e]
  simp only [kron_mul_kron]
  rw [smul_smul, show (8 : ℂ) * (1 / 2 * (1 / 2) * (1 / 2)) = 1 by norm_num, one_smul]

end LineTests

/-! ## The three pairings of the static potential -/

/-- With `ℰ = R ℰ_e`: `ℰ_1 ℰ_2 / ℰ² = R⁻², R⁻¹, 1` for turn and turn, turn and source, source and source. -/
theorem pairing_ratios (R E : ℝ) (hR : R ≠ 0) (hE : E ≠ 0) :
    E * E / (R * E) ^ 2 = 1 / R ^ 2 ∧ E * (R * E) / (R * E) ^ 2 = 1 / R ∧
      (R * E) * (R * E) / (R * E) ^ 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> (field_simp; try ring)

/-! ## The displacement of a return word -/

section Displacement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The displacement of a word of lines `w = (t_1, …, t_T)` with the step `ε`:
`x(w) = ε ∑_{r=1}^T (-1)^{r-1} v_{t_r}`. -/
noncomputable def displacement (v : Fin 5 → E) (ε : ℝ) (w : List (Fin 5)) : E :=
  ε • ∑ r : Fin w.length, ((-1 : ℝ) ^ (r : ℕ)) • v (w.get r)

/-- Five directions with `v_s · v_t = δ_{st} - 1/5` have the length `2/√5`. -/
theorem norm_of_gram (v : Fin 5 → E)
    (hv : ∀ s t, @inner ℝ E _ (v s) (v t) = (if s = t then (1 : ℝ) else 0) - 1 / 5) (s : Fin 5) :
    ‖v s‖ = 2 / Real.sqrt 5 := by
  have h1 : ‖v s‖ ^ 2 = (2 / Real.sqrt 5) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hv, if_pos rfl, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  rw [← Real.sqrt_sq (norm_nonneg (v s)), h1, Real.sqrt_sq (by positivity)]

/-- **`|x(w)| ≤ 2 ε T/√5`** for a word of `T` lines. -/
theorem norm_displacement_le (v : Fin 5 → E)
    (hv : ∀ s t, @inner ℝ E _ (v s) (v t) = (if s = t then (1 : ℝ) else 0) - 1 / 5) (ε : ℝ)
    (hε : 0 ≤ ε) (w : List (Fin 5)) :
    ‖displacement v ε w‖ ≤ 2 * ε * w.length / Real.sqrt 5 := by
  unfold displacement
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]
  have hterm : ∀ r : Fin w.length, ‖((-1 : ℝ) ^ (r : ℕ)) • v (w.get r)‖ = 2 / Real.sqrt 5 := by
    intro r
    rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_of_gram v hv]
  have hsum : ‖∑ r : Fin w.length, ((-1 : ℝ) ^ (r : ℕ)) • v (w.get r)‖ ≤
      w.length * (2 / Real.sqrt 5) := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl (fun r _ => hterm r), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  calc ε * ‖∑ r : Fin w.length, ((-1 : ℝ) ^ (r : ℕ)) • v (w.get r)‖
      ≤ ε * (w.length * (2 / Real.sqrt 5)) := mul_le_mul_of_nonneg_left hsum hε
    _ = 2 * ε * w.length / Real.sqrt 5 := by ring

end Displacement

end

end ClosedDescription.Reading
