import Mathlib
import Problem.Graph
import Problem.Fixed
import ClosedDescription.Return.RestEnergy

/-!
# The count is the phase

No time is given: a history of the walk has a number of steps, and the law carries one factor on every
step. This module proves that a count along a history is a phase of the law, in three forms.

* **The response of the law to a weight is a count** (`hasDerivAt_root`, `root_slope`). Put a weight on
  every turn. The root of the step, which is `4` with the constant pattern, moves by the sum of the
  weights over the eighty arrivals; its logarithm by the sum over `320`. With the phase
  `exp(-i j n τ)` on the turn `τ` the phase of the root advances at the rate `∑ n / 320`: for the
  detections `1836/320` (`sum_detections_real`), for one turn alone `1/320` (`sum_indicator_turn`).
  The ratio is the count `1836`.
* **One common phase** (`common_phase`, `common_phase_root`). If every turn carries a phase and the
  step still has a root of full size, then the pattern has one size at every arrival and the phases are
  one common phase up to a change of frame at each arrival: every step carries the same phase.
* **On the returns** (`root_slope_of_returns`, `root_slope_ratio`). A return has a length and a reading.
  The root `z` of the series of returns, `E[z^length exp(-i v reading)] = 1`, moves by the mean reading
  over the mean length. In the ratio of two such slopes the length cancels, and no independence between
  the length of a return and its reading is used: against the reference turn itself (reading one on
  every return) the slope is the mean reading.

Thing: a change of line and the next; all changes together.
Unknown: the weight of a step and the pattern that is itself again after every step.
Uses: `B`, `RestEnergy.Turn`.
Gives: `hasDerivAt_root`, `root_slope` (the count is the response of the law); `common_phase`; `root_slope_of_returns`, `root_slope_ratio`.
-/

namespace ClosedDescription.CommonPhase

open Matrix Finset Problem.Graph ClosedDescription.RestEnergy

/-- The arrival at which a turn starts. -/
def source (τ : Turn) : Flag := τ.1.1

/-- The step with a weight on every turn: the entry from the arrival `y` to the arrival `x` is the
weight of the turn that leads from `y` onto the line of `x`. -/
def weightedStep (w : Turn → ℂ) : Matrix Flag Flag ℂ :=
  Matrix.of fun x y =>
    if h : x.2 ≠ y.2 ∧ x.1.1 = symmDiff y.1.1 (g x.2) then w ⟨(y, x.2), h.1⟩ else 0

/-! ## Entries of the weighted step -/

/-- An entry of a matrix applied to a vector. -/
theorem mulVec_apply_sum (M : Matrix Flag Flag ℂ) (v : Flag → ℂ) (x : Flag) :
    M.mulVec v x = ∑ y, M x y * v y := rfl

/-- Every entry of the step is `0` or `1`. -/
theorem B_zero_or_one (x y : Flag) : B x y = 0 ∨ B x y = 1 := by
  simp only [B, Matrix.of_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The entry of a turn: from the arrival where it starts to the arrival where it leads. -/
theorem B_target_source (τ : Turn) : B τ.target (source τ) = 1 := by
  have h : τ.target.2 ≠ (source τ).2 ∧ τ.target.1.1 = symmDiff (source τ).1.1 (g τ.target.2) :=
    ⟨τ.2, rfl⟩
  simp only [B, Matrix.of_apply, ite_eq_left h]

/-- The weighted step carries the weight of a turn on the entry of that turn. -/
theorem weightedStep_target_source (w : Turn → ℂ) (τ : Turn) :
    weightedStep w τ.target (source τ) = w τ := by
  have h : τ.target.2 ≠ (source τ).2 ∧ τ.target.1.1 = symmDiff (source τ).1.1 (g τ.target.2) :=
    ⟨τ.2, rfl⟩
  simp only [weightedStep, Matrix.of_apply, dite_eq_left h]
  rfl

/-- With phases on the turns, every entry of the weighted step has the size of the entry of the
step. -/
theorem norm_weightedStep (w : Turn → ℂ) (hw : ∀ τ, ‖w τ‖ = 1) (x y : Flag) :
    ‖weightedStep w x y‖ = (B x y : ℝ) := by
  simp only [weightedStep, Matrix.of_apply, B]
  split_ifs
  · rw [hw, Nat.cast_one]
  · simp

/-- With the weight one on every turn it is the step itself. -/
theorem weightedStep_one : weightedStep (fun _ => 1) = B.map fun n : ℕ => (n : ℂ) := by
  ext x y
  simp only [weightedStep, Matrix.of_apply, Matrix.map_apply, B]
  split_ifs <;> simp

/-- Each turn is one entry of the step. -/
theorem sum_weightedStep (w : Turn → ℂ) : ∑ x, ∑ y, weightedStep w x y = ∑ τ, w τ := by
  -- the column of the arrival `y`: one entry for each departure along another line
  have hcol : ∀ y : Flag, ∑ x, weightedStep w x y =
      ∑ s : Fin 5, if s ≠ y.2 then (if h : s ≠ y.2 then w ⟨(y, s), h⟩ else 0) else 0 := by
    intro y
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Fintype.sum_eq_single (step y.1 s)]
    · simp only [weightedStep, Matrix.of_apply]
      split_ifs with h1 h2 h3
      · rfl
      · exact absurd h1.1 h2
      · exact absurd ⟨h3, rfl⟩ h1
      · rfl
    · intro S hS
      simp only [weightedStep, Matrix.of_apply]
      exact dite_eq_right fun h => hS (Subtype.ext h.2)
  calc ∑ x, ∑ y, weightedStep w x y = ∑ y, ∑ x, weightedStep w x y := Finset.sum_comm
    _ = ∑ y : Flag, ∑ s : Fin 5,
          if s ≠ y.2 then (if h : s ≠ y.2 then w ⟨(y, s), h⟩ else 0) else 0 :=
        Finset.sum_congr rfl fun y _ => hcol y
    _ = ∑ τ : Turn, (if h : τ.1.2 ≠ τ.1.1.2 then w ⟨(τ.1.1, τ.1.2), h⟩ else 0) :=
        (sum_turn (fun y s => if h : s ≠ y.2 then w ⟨(y, s), h⟩ else 0)).symm
    _ = ∑ τ, w τ := Finset.sum_congr rfl fun τ _ => dite_eq_left τ.2

/-! ## The response of the law to a weight is a count -/

/-- **The count is the response of the law.** Let the weights of the turns depend on a parameter `j`
and be one at `j = 0`, and let `lam j` be a root of the weighted step with the pattern `r j`, constant at
`j = 0`. Then the root starts at `4` and moves by the sum of the derivatives of the weights over the
eighty arrivals. -/
theorem hasDerivAt_root (w : ℝ → Turn → ℂ) (w' : Turn → ℂ) (hw0 : ∀ τ, w 0 τ = 1)
    (hw : ∀ τ, HasDerivAt (fun j => w j τ) (w' τ) 0)
    (lam : ℝ → ℂ) (lam' : ℂ) (r : ℝ → Flag → ℂ) (r' : Flag → ℂ)
    (hr0 : ∀ x, r 0 x = 1) (hlam : HasDerivAt lam lam' 0)
    (hr : ∀ x, HasDerivAt (fun j => r j x) (r' x) 0)
    (heig : ∀ j, (weightedStep (w j)).mulVec (r j) = lam j • r j) :
    lam 0 = 4 ∧ lam' = (∑ τ, w' τ) / 80 := by
  -- the equation of the root, component by component
  have hcomp : ∀ j x, ∑ y, weightedStep (w j) x y * r j y = lam j * r j x := by
    intro j x
    have h := congrFun (heig j) x
    rwa [mulVec_apply_sum, Pi.smul_apply, smul_eq_mul] at h
  -- at `j = 0` the weighted step is the step
  have hW0 : ∀ x y, weightedStep (w 0) x y = (B x y : ℂ) := by
    intro x y
    rw [show w 0 = fun _ => 1 from funext hw0, weightedStep_one, Matrix.map_apply]
  have hrowC : ∀ x, ∑ y, (B x y : ℂ) = 4 := fun x => by
    rw [← Nat.cast_sum, row_sums x]
    norm_num
  have hcolC : ∀ y, ∑ x, (B x y : ℂ) = 4 := fun y => by
    rw [← Nat.cast_sum, column_sums y]
    norm_num
  have hlam0 : lam 0 = 4 := by
    have h := hcomp 0 (vEmpty, 0)
    simp only [hW0, hr0, mul_one] at h
    rw [hrowC] at h
    exact h.symm
  refine ⟨hlam0, ?_⟩
  -- the entries of the weighted step are differentiable
  have hentry : ∀ x y, HasDerivAt (fun j => weightedStep (w j) x y) (weightedStep w' x y) 0 := by
    intro x y
    by_cases h : x.2 ≠ y.2 ∧ x.1.1 = symmDiff y.1.1 (g x.2)
    · have e1 : (fun j => weightedStep (w j) x y) = fun j => w j ⟨(y, x.2), h.1⟩ := by
        funext j
        simp only [weightedStep, Matrix.of_apply, dite_eq_left h]
      have e2 : weightedStep w' x y = w' ⟨(y, x.2), h.1⟩ := by
        simp only [weightedStep, Matrix.of_apply, dite_eq_left h]
      rw [e1, e2]
      exact hw _
    · have e1 : (fun j => weightedStep (w j) x y) = fun _ => 0 := by
        funext j
        simp only [weightedStep, Matrix.of_apply, dite_eq_right h]
      have e2 : weightedStep w' x y = 0 := by
        simp only [weightedStep, Matrix.of_apply, dite_eq_right h]
      rw [e1, e2]
      exact hasDerivAt_const _ _
  -- the equation summed over the eighty components, differentiated at `0`
  have hL : HasDerivAt (fun j => ∑ x, ∑ y, weightedStep (w j) x y * r j y)
      (∑ x, ∑ y, (weightedStep w' x y * r 0 y + weightedStep (w 0) x y * r' y)) 0 :=
    HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ => (hentry x y).fun_mul (hr y)
  have hR : HasDerivAt (fun j => ∑ x, lam j * r j x) (∑ x, (lam' * r 0 x + lam 0 * r' x)) 0 :=
    HasDerivAt.fun_sum fun x _ => hlam.fun_mul (hr x)
  have heq : (fun j => ∑ x, ∑ y, weightedStep (w j) x y * r j y) = fun j => ∑ x, lam j * r j x := by
    funext j
    exact Finset.sum_congr rfl fun x _ => hcomp j x
  rw [heq] at hL
  have hu := hL.unique hR
  -- the columns of the step add up to four: the derivative of the pattern cancels
  have h2 : ∑ x, ∑ y, (B x y : ℂ) * r' y = 4 * ∑ y, r' y := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul, hcolC y]
  have h80 : ∑ _x : Flag, lam' = lam' * 80 := by
    rw [Finset.sum_const, Finset.card_univ, card_flag, nsmul_eq_mul]
    push_cast
    ring
  simp only [hr0, mul_one, hW0, Finset.sum_add_distrib, sum_weightedStep, h2, hlam0,
    ← Finset.mul_sum, h80] at hu
  rw [eq_div_iff (by norm_num : (80 : ℂ) ≠ 0)]
  linear_combination -hu

/-- With the phase `exp(-i j n τ)` on the turn `τ`, the phase of the root advances at the rate
`∑ n / 320`. -/
theorem root_slope (n : Turn → ℝ) (lam : ℝ → ℂ) (lam' : ℂ) (r : ℝ → Flag → ℂ) (r' : Flag → ℂ)
    (hr0 : ∀ x, r 0 x = 1) (hlam : HasDerivAt lam lam' 0)
    (hr : ∀ x, HasDerivAt (fun j => r j x) (r' x) 0)
    (heig : ∀ j : ℝ,
      (weightedStep fun τ => Complex.exp (-(Complex.I * (j : ℂ) * (n τ : ℂ)))).mulVec (r j) =
        lam j • r j) :
    lam' / lam 0 = -(Complex.I * ((∑ τ, n τ : ℝ) : ℂ) / 320) := by
  have hw : ∀ τ : Turn, HasDerivAt (fun j : ℝ => Complex.exp (-(Complex.I * (j : ℂ) * (n τ : ℂ))))
      (-(Complex.I * (n τ : ℂ))) 0 := by
    intro τ
    have h := ((((hasDerivAt_id' (0 : ℝ)).ofReal_comp).const_mul
      Complex.I).mul_const (n τ : ℂ)).neg.cexp
    refine h.congr_deriv ?_
    simp
  obtain ⟨h0, h1⟩ := hasDerivAt_root
    (fun j τ => Complex.exp (-(Complex.I * (j : ℂ) * (n τ : ℂ))))
    (fun τ => -(Complex.I * (n τ : ℂ))) (fun τ => by simp) hw lam lam' r r' hr0 hlam hr heig
  rw [h0, h1, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum]
  ring

/-- The detections add up to `1836`. -/
theorem sum_detections_real (h : Fin 5) : ∑ τ : Turn, (detections h τ : ℝ) = 1836 := by
  exact_mod_cast sum_detections h

/-- One turn alone counts one. -/
theorem sum_indicator_turn (e : Turn) : ∑ τ : Turn, (if τ = e then (1 : ℝ) else 0) = 1 := by
  simp

/-! ## One common phase -/

/-- **Equality in the triangle inequality.** Complex numbers `a i`, each either zero (weight `0`) or
of the size `c` (weight `1`), four of them of weight one, whose sum has the size `4 c`: every one of
weight one is a quarter of the sum. -/
theorem eq_quarter_of_norm_sum {ι : Type*} [Fintype ι] (a : ι → ℂ) (m : ι → ℝ) (c : ℝ)
    (h : ∀ i, (m i = 0 ∧ a i = 0) ∨ (m i = 1 ∧ ‖a i‖ = c)) (hm : ∑ i, m i = 4)
    (hs : ‖∑ i, a i‖ = 4 * c) : ∀ i, m i = 1 → a i = (∑ i, a i) / 4 := by
  intro i0 hi0
  set S := ∑ i, a i with hS
  have hP : ∑ i, (a i).re = S.re := by rw [hS, Complex.re_sum]
  have hQ : ∑ i, (a i).im = S.im := by rw [hS, Complex.im_sum]
  have hSS : S.re ^ 2 + S.im ^ 2 = 16 * c ^ 2 := by
    have h2 : ‖S‖ ^ 2 = (4 * c) ^ 2 := by rw [hs]
    rw [Complex.sq_norm, Complex.normSq_apply] at h2
    linear_combination h2
  -- the weighted spread of the four numbers around a quarter of their sum
  have hterm : ∀ i, m i * (((a i).re - S.re / 4) ^ 2 + ((a i).im - S.im / 4) ^ 2) =
      c ^ 2 * m i - S.re / 2 * (a i).re - S.im / 2 * (a i).im +
        m i * ((S.re ^ 2 + S.im ^ 2) / 16) := by
    intro i
    rcases h i with ⟨hm0, ha0⟩ | ⟨hm1, hac⟩
    · rw [hm0, ha0]
      simp
    · have hn : (a i).re ^ 2 + (a i).im ^ 2 = c ^ 2 := by
        rw [← hac, Complex.sq_norm, Complex.normSq_apply]
        ring
      rw [hm1]
      linear_combination hn
  have hV : ∑ i, m i * (((a i).re - S.re / 4) ^ 2 + ((a i).im - S.im / 4) ^ 2) = 0 := by
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      hm, hP, hQ]
    linear_combination (-1 / 4 : ℝ) * hSS
  have hnn : ∀ i ∈ (Finset.univ : Finset ι),
      0 ≤ m i * (((a i).re - S.re / 4) ^ 2 + ((a i).im - S.im / 4) ^ 2) := by
    intro i _
    rcases h i with ⟨hm0, _⟩ | ⟨hm1, _⟩
    · rw [hm0, zero_mul]
    · rw [hm1, one_mul]
      positivity
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hV i0 (Finset.mem_univ _)
  rw [hi0, one_mul] at h0
  have h1 : (a i0).re = S.re / 4 := by
    nlinarith [sq_nonneg ((a i0).re - S.re / 4), sq_nonneg ((a i0).im - S.im / 4)]
  have h2 : (a i0).im = S.im / 4 := by
    nlinarith [sq_nonneg ((a i0).re - S.re / 4), sq_nonneg ((a i0).im - S.im / 4)]
  rw [eq_div_iff (by norm_num : (4 : ℂ) ≠ 0)]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, h1]
    ring
  · simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, h2]
    ring

/-- A common phase `c` with a change of frame `f` at each arrival: the pattern `f` with the root `4 c`. -/
theorem common_phase_root (c : ℂ) (f : Flag → ℂ) (hf : ∀ x, f x ≠ 0) :
    (weightedStep fun τ => c * f τ.target / f (source τ)).mulVec f = (4 * c) • f := by
  funext x
  have hterm : ∀ y, weightedStep (fun τ => c * f τ.target / f (source τ)) x y * f y =
      (B x y : ℂ) * (c * f x) := by
    intro y
    simp only [weightedStep, Matrix.of_apply, B]
    split_ifs with h
    · have hx : Turn.target ⟨(y, x.2), h.1⟩ = x := Prod.ext (Subtype.ext h.2.symm) rfl
      rw [hx, Nat.cast_one, one_mul]
      exact div_mul_cancel₀ _ (hf y)
    · simp
  have hrowC : ∑ y, (B x y : ℂ) = 4 := by
    rw [← Nat.cast_sum, row_sums x]
    norm_num
  rw [mulVec_apply_sum, Pi.smul_apply, smul_eq_mul, Finset.sum_congr rfl fun y _ => hterm y,
    ← Finset.sum_mul, hrowC]
  ring

/-- **One common phase.** If every turn carries a phase and the step still has a root of full size, the
pattern vanishes nowhere, has one size at every arrival, and the phase of every turn is the common phase
`lam / 4` times the change of frame between its two arrivals. -/
theorem common_phase (w : Turn → ℂ) (hw : ∀ τ, ‖w τ‖ = 1) (lam : ℂ) (hlam : ‖lam‖ = 4)
    (r : Flag → ℂ) (hr : r ≠ 0) (heig : (weightedStep w).mulVec r = lam • r) :
    (∀ x, r x ≠ 0) ∧ (∀ x y, ‖r x‖ = ‖r y‖) ∧
      ∀ τ : Turn, w τ = lam / 4 * r τ.target / r (source τ) := by
  have hrow_eq : ∀ x, ∑ y, weightedStep w x y * r y = lam * r x := by
    intro x
    have h := congrFun heig x
    rwa [mulVec_apply_sum, Pi.smul_apply, smul_eq_mul] at h
  have hrowR : ∀ x : Flag, ∑ y, (B x y : ℝ) = 4 := fun x => by
    rw [← Nat.cast_sum, row_sums x]
    norm_num
  have hcolR : ∀ y : Flag, ∑ x, (B x y : ℝ) = 4 := fun y => by
    rw [← Nat.cast_sum, column_sums y]
    norm_num
  -- the size of the pattern is at most its average over the four arrivals before
  have hle : ∀ x, 4 * ‖r x‖ ≤ ∑ y, (B x y : ℝ) * ‖r y‖ := by
    intro x
    calc 4 * ‖r x‖ = ‖∑ y, weightedStep w x y * r y‖ := by rw [hrow_eq x, norm_mul, hlam]
      _ ≤ ∑ y, ‖weightedStep w x y * r y‖ := norm_sum_le _ _
      _ = ∑ y, (B x y : ℝ) * ‖r y‖ := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [norm_mul, norm_weightedStep w hw x y]
  -- summed over the arrivals both sides agree, the columns adding up to four: equality everywhere
  have hsum : ∑ x, ∑ y, (B x y : ℝ) * ‖r y‖ = 4 * ∑ y, ‖r y‖ := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul, hcolR y]
  have hfix : ∀ x, ‖r x‖ = 1 / 4 * ∑ y, (B x y : ℝ) * ‖r y‖ := by
    have hnn : ∀ x ∈ (Finset.univ : Finset Flag), 0 ≤ ∑ y, (B x y : ℝ) * ‖r y‖ - 4 * ‖r x‖ :=
      fun x _ => sub_nonneg.2 (hle x)
    have hz : ∑ x, (∑ y, (B x y : ℝ) * ‖r y‖ - 4 * ‖r x‖) = 0 := by
      rw [Finset.sum_sub_distrib, hsum, ← Finset.mul_sum, sub_self]
    intro x
    have h := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hz x (Finset.mem_univ _)
    linarith
  -- the size is a fixed vector of `B/4`: it is constant (Problem 7 (d))
  have hne : (fun x => ‖r x‖) ≠ 0 := by
    intro h0
    apply hr
    funext x
    exact norm_eq_zero.1 (congrFun h0 x)
  obtain ⟨-, c, hc⟩ := Problem.Fixed.P7d_fixed_vectors (fun x => ‖r x‖)
    (fun x => norm_nonneg _) hne (1 / 4) (by norm_num) hfix
  have hc' : ∀ x, ‖r x‖ = c := hc
  have hcpos : 0 < c := by
    obtain ⟨x0, hx0⟩ : ∃ x, r x ≠ 0 := Function.ne_iff.1 hr
    rw [← hc' x0]
    exact norm_pos_iff.2 hx0
  have hrne : ∀ x, r x ≠ 0 := by
    intro x h0
    have h := hc' x
    rw [h0, norm_zero] at h
    linarith
  refine ⟨hrne, fun x y => (hc' x).trans (hc' y).symm, fun τ => ?_⟩
  -- at the arrival where `τ` leads: four numbers of size `c` with a sum of size `4 c`
  have hcases : ∀ y, ((B τ.target y : ℝ) = 0 ∧ weightedStep w τ.target y * r y = 0) ∨
      ((B τ.target y : ℝ) = 1 ∧ ‖weightedStep w τ.target y * r y‖ = c) := by
    intro y
    have hn := norm_weightedStep w hw τ.target y
    rcases B_zero_or_one τ.target y with h0 | h1
    · left
      rw [h0, Nat.cast_zero] at hn
      exact ⟨by rw [h0, Nat.cast_zero], by rw [norm_eq_zero.1 hn, zero_mul]⟩
    · right
      rw [h1, Nat.cast_one] at hn
      exact ⟨by rw [h1, Nat.cast_one], by rw [norm_mul, hn, one_mul, hc' y]⟩
  have hs4 : ‖∑ y, weightedStep w τ.target y * r y‖ = 4 * c := by
    rw [hrow_eq, norm_mul, hlam, hc']
  have hB1 : (B τ.target (source τ) : ℝ) = 1 := by
    rw [B_target_source, Nat.cast_one]
  have key := eq_quarter_of_norm_sum (fun y => weightedStep w τ.target y * r y)
    (fun y => (B τ.target y : ℝ)) c hcases (hrowR τ.target) hs4 (source τ) hB1
  rw [hrow_eq, weightedStep_target_source] at key
  rw [eq_div_iff (hrne _)]
  linear_combination key

/-! ## On the returns -/

section Returns

open MeasureTheory Filter Topology

/-- `n ≤ ρⁿ / (ρ - 1)` for `ρ > 1` (Bernoulli's inequality). -/
theorem natCast_le_pow_div {ρ : ℝ} (hρ : 1 < ρ) (n : ℕ) : (n : ℝ) ≤ ρ ^ n / (ρ - 1) := by
  have hρ1 : 0 < ρ - 1 := by linarith
  have h1 := one_add_mul_le_pow (a := ρ - 1) (by linarith) n
  have h2 : (1 + (ρ - 1)) ^ n = ρ ^ n := by ring
  rw [h2] at h1
  calc (n : ℝ) = n * (ρ - 1) / (ρ - 1) := by rw [mul_div_assoc, div_self hρ1.ne', mul_one]
    _ ≤ ρ ^ n / (ρ - 1) := div_le_div_of_nonneg_right (by linarith) hρ1.le

/-- `‖zⁿ - 1‖ ≤ ρⁿ / (ρ - 1) · ‖z - 1‖` for `‖z‖ ≤ ρ`, `ρ > 1` (the geometric sum). -/
theorem norm_pow_sub_one_le {z : ℂ} {ρ : ℝ} (hρ : 1 < ρ) (hz : ‖z‖ ≤ ρ) (n : ℕ) :
    ‖z ^ n - 1‖ ≤ ρ ^ n / (ρ - 1) * ‖z - 1‖ := by
  have hρ1 : 0 < ρ - 1 := by linarith
  rw [← geom_sum_mul z n, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖∑ i ∈ Finset.range n, z ^ i‖ ≤ ∑ i ∈ Finset.range n, ‖z ^ i‖ := norm_sum_le _ _
    _ = ∑ i ∈ Finset.range n, ‖z‖ ^ i := by simp only [norm_pow]
    _ ≤ ∑ i ∈ Finset.range n, ρ ^ i :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) hz i
    _ = (ρ ^ n - 1) / (ρ - 1) := geom_sum_eq hρ.ne' n
    _ ≤ ρ ^ n / (ρ - 1) := div_le_div_of_nonneg_right (by linarith) hρ1.le

/-- **Differentiation under the integral sign at one point.** It needs a bound of Lipschitz type at
that point only, `‖F x a - F x₀ a‖ ≤ bound a ‖x - x₀‖` near `x₀`, with an integrable `bound`, and
the derivative of `F · a` at `x₀` alone. -/
theorem hasDerivAt_integral_of_lip_at {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℝ → α → ℂ} {F' : α → ℂ} {x₀ : ℝ} {bound : α → ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 x₀)
    (hF_meas : ∀ x ∈ s, AEStronglyMeasurable (F x) μ) (hF_int : Integrable (F x₀) μ)
    (hF'_int : Integrable F' μ)
    (h_lipsch : ∀ᵐ a ∂μ, ∀ x ∈ s, ‖F x a - F x₀ a‖ ≤ bound a * ‖x - x₀‖)
    (bound_integrable : Integrable bound μ)
    (h_diff : ∀ᵐ a ∂μ, HasDerivAt (fun x => F x a) (F' a) x₀) :
    HasDerivAt (fun x => ∫ a, F x a ∂μ) (∫ a, F' a ∂μ) x₀ := by
  let L : ℂ →L[ℝ] ℝ →L[ℝ] ℂ := ContinuousLinearMap.smulRightL ℝ ℝ ℂ 1
  have h_diff' : ∀ᵐ a ∂μ, HasFDerivAt (fun x => F x a) (L (F' a)) x₀ :=
    h_diff.mono fun a ha => ha.hasFDerivAt
  have hm : AEStronglyMeasurable (fun a => L (F' a)) μ :=
    L.continuous.comp_aestronglyMeasurable hF'_int.aestronglyMeasurable
  have key := (hasFDerivAt_integral_of_dominated_loc_of_lip' hs hF_meas hF_int hm h_lipsch
    bound_integrable h_diff').2
  have e : ∫ a, L (F' a) ∂μ = L (∫ a, F' a ∂μ) :=
    ContinuousLinearMap.integral_comp_comm L hF'_int
  rw [e] at key
  exact hasDerivAt_iff_hasFDerivAt.2 key

/-- **On the returns, the slope of the root is the mean reading over the mean length.** A return `ω` has
the length `τ ω` and the reading `Y ω`; `z v` is the root of the series of returns at the phase `v`.
Then `z' E τ = i E Y`. Nothing is assumed on the joint law of the length and the reading. -/
theorem root_slope_of_returns {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (τ : Ω → ℕ) (Y : Ω → ℝ) (hτm : Measurable τ) (hYm : Measurable Y) (ρ : ℝ) (hρ : 1 < ρ)
    (hτ : Integrable (fun ω => ρ ^ τ ω) μ) (C : ℝ) (hY : ∀ ω, |Y ω| ≤ C * (τ ω : ℝ))
    (z : ℝ → ℂ) (z' : ℂ) (hz0 : z 0 = 1) (hz : HasDerivAt z z' 0)
    (hroot : ∀ᶠ v in 𝓝 (0 : ℝ),
      ∫ ω, z v ^ τ ω * Complex.exp (-(Complex.I * (v : ℂ) * (Y ω : ℂ))) ∂μ = 1) :
    z' * ((∫ ω, (τ ω : ℝ) ∂μ : ℝ) : ℂ) = Complex.I * ((∫ ω, Y ω ∂μ : ℝ) : ℂ) := by
  have hρ1 : 0 < ρ - 1 := by linarith
  have hρ0 : 0 ≤ ρ := by linarith
  -- the length and the reading are integrable, both dominated by a multiple of `ρ ^ τ`
  have hτint : Integrable (fun ω => (τ ω : ℝ)) μ := by
    refine (hτ.div_const (ρ - 1)).mono'
      ((measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp hτm).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact natCast_le_pow_div hρ (τ ω)
  have hYbd : ∀ ω, |Y ω| ≤ |C| * (ρ ^ τ ω / (ρ - 1)) := fun ω =>
    calc |Y ω| ≤ C * (τ ω : ℝ) := hY ω
      _ ≤ |C| * (τ ω : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self C) (Nat.cast_nonneg _)
      _ ≤ |C| * (ρ ^ τ ω / (ρ - 1)) :=
          mul_le_mul_of_nonneg_left (natCast_le_pow_div hρ (τ ω)) (abs_nonneg C)
  have hYint : Integrable Y μ :=
    ((hτ.div_const (ρ - 1)).const_mul |C|).mono' hYm.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hYbd ω)
  -- the derivative at `0` of the term of one return: `τ z' - i Y`
  have hdiff : ∀ ω, HasDerivAt
      (fun v : ℝ => z v ^ τ ω * Complex.exp (-(Complex.I * (v : ℂ) * (Y ω : ℂ))))
      (((τ ω : ℝ) : ℂ) * z' - Complex.I * ((Y ω : ℝ) : ℂ)) 0 := by
    intro ω
    have h1 := hz.fun_pow (τ ω)
    have h2 := ((((hasDerivAt_id' (0 : ℝ)).ofReal_comp).const_mul
      Complex.I).mul_const (Y ω : ℂ)).neg.cexp
    refine (h1.fun_mul h2).congr_deriv ?_
    rw [hz0]
    simp only [one_pow, mul_one, one_mul, Pi.neg_apply, Complex.ofReal_zero, Complex.ofReal_one,
      mul_zero, zero_mul, neg_zero, Complex.exp_zero, Complex.ofReal_natCast]
    ring
  -- the terms are measurable
  have hFmeas : ∀ v : ℝ,
      Measurable (fun ω => z v ^ τ ω * Complex.exp (-(Complex.I * (v : ℂ) * (Y ω : ℂ)))) := by
    intro v
    have hc : Continuous fun t : ℝ => Complex.exp (-(Complex.I * (v : ℂ) * (t : ℂ))) :=
      Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)
    exact ((measurable_from_nat (f := fun n : ℕ => z v ^ n)).comp hτm).mul
      (hc.measurable.comp hYm)
  -- at `0` every term is one
  have hF0 : ∀ ω, z 0 ^ τ ω * Complex.exp (-(Complex.I * ((0 : ℝ) : ℂ) * (Y ω : ℂ))) = 1 := by
    intro ω
    simp [hz0]
  have hF0int : Integrable
      (fun ω => z 0 ^ τ ω * Complex.exp (-(Complex.I * ((0 : ℝ) : ℂ) * (Y ω : ℂ)))) μ := by
    simp only [hF0]
    exact integrable_const _
  -- near `0`: `‖z v - 1‖ ≤ L |v|` (differentiability at `0`) and `‖z v‖ < ρ` (continuity at `0`)
  obtain ⟨L, hL⟩ := hz.isBigO_sub.bound
  have hzL : ∀ᶠ v in 𝓝 (0 : ℝ), ‖z v - 1‖ ≤ |L| * ‖v‖ := by
    filter_upwards [hL] with v hv
    simp only [hz0, sub_zero] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _))
  have hzρ : ∀ᶠ v in 𝓝 (0 : ℝ), ‖z v‖ < ρ :=
    hz.continuousAt.norm.eventually_lt continuousAt_const (by rw [hz0, norm_one]; exact hρ)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hzL.and hzρ)
  -- the bound of Lipschitz type at `0`, dominated by a multiple of `ρ ^ τ`
  set K : ℝ := (|L| + |C|) / (ρ - 1) with hK
  have hlip : ∀ ω, ∀ v ∈ Metric.ball (0 : ℝ) ε,
      ‖z v ^ τ ω * Complex.exp (-(Complex.I * (v : ℂ) * (Y ω : ℂ))) -
        z 0 ^ τ ω * Complex.exp (-(Complex.I * ((0 : ℝ) : ℂ) * (Y ω : ℂ)))‖ ≤
        K * ρ ^ τ ω * ‖v - 0‖ := by
    intro ω v hv
    obtain ⟨h1, h2⟩ := hball (Metric.mem_ball.1 hv)
    rw [hF0 ω, sub_zero, Real.norm_eq_abs]
    set e := Complex.exp (-(Complex.I * (v : ℂ) * (Y ω : ℂ))) with he
    have he1 : ‖e‖ = 1 := by
      rw [he, show -(Complex.I * (v : ℂ) * (Y ω : ℂ)) = ((-(v * Y ω) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have he2 : ‖e - 1‖ ≤ |v| * |Y ω| := by
      rw [he, show -(Complex.I * (v : ℂ) * (Y ω : ℂ)) = Complex.I * ((-(v * Y ω) : ℝ) : ℂ) by
        push_cast; ring]
      calc _ ≤ ‖(-(v * Y ω) : ℝ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
        _ = |v| * |Y ω| := by rw [Real.norm_eq_abs, abs_neg, abs_mul]
    have hA : ‖z v ^ τ ω - 1‖ ≤ ρ ^ τ ω / (ρ - 1) * (|L| * |v|) := by
      refine (norm_pow_sub_one_le hρ h2.le (τ ω)).trans ?_
      rw [← Real.norm_eq_abs v]
      exact mul_le_mul_of_nonneg_left h1 (div_nonneg (pow_nonneg hρ0 _) hρ1.le)
    have hB : ‖e - 1‖ ≤ |v| * (|C| * (ρ ^ τ ω / (ρ - 1))) :=
      he2.trans (mul_le_mul_of_nonneg_left (hYbd ω) (abs_nonneg v))
    calc ‖z v ^ τ ω * e - 1‖ = ‖(z v ^ τ ω - 1) * e + (e - 1)‖ := by
          congr 1
          ring
      _ ≤ ‖(z v ^ τ ω - 1) * e‖ + ‖e - 1‖ := norm_add_le _ _
      _ = ‖z v ^ τ ω - 1‖ + ‖e - 1‖ := by rw [norm_mul, he1, mul_one]
      _ ≤ ρ ^ τ ω / (ρ - 1) * (|L| * |v|) + |v| * (|C| * (ρ ^ τ ω / (ρ - 1))) :=
          add_le_add hA hB
      _ = K * ρ ^ τ ω * |v| := by
          rw [hK]
          ring
  -- differentiate under the integral sign; the integral is one near `0`
  have hτC : Integrable (fun ω => ((τ ω : ℝ) : ℂ) * z') μ := hτint.ofReal.mul_const z'
  have hYC : Integrable (fun ω => Complex.I * ((Y ω : ℝ) : ℂ)) μ :=
    hYint.ofReal.const_mul Complex.I
  have hderiv := hasDerivAt_integral_of_lip_at (μ := μ)
    (F := fun v ω => z v ^ τ ω * Complex.exp (-(Complex.I * (v : ℂ) * (Y ω : ℂ))))
    (F' := fun ω => ((τ ω : ℝ) : ℂ) * z' - Complex.I * ((Y ω : ℝ) : ℂ))
    (x₀ := 0) (bound := fun ω => K * ρ ^ τ ω) (s := Metric.ball 0 ε)
    (Metric.ball_mem_nhds 0 hε) (fun v _ => (hFmeas v).aestronglyMeasurable) hF0int
    (hτC.sub hYC) (ae_of_all _ hlip) (hτ.const_mul K) (ae_of_all _ hdiff)
  have hconst : HasDerivAt
      (fun v : ℝ => ∫ ω, z v ^ τ ω * Complex.exp (-(Complex.I * (v : ℂ) * (Y ω : ℂ))) ∂μ) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℂ)).congr_of_eventuallyEq hroot
  have h0 := hderiv.unique hconst
  rw [integral_sub hτC hYC, integral_mul_const, integral_const_mul, integral_complex_ofReal,
    integral_complex_ofReal] at h0
  linear_combination h0

/-- **The length cancels.** Against the reference turn, which reads one on every return, the slope of
the root for the reading `Y` is the mean of `Y`. -/
theorem root_slope_ratio {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (τ : Ω → ℕ) (Y : Ω → ℝ) (hτm : Measurable τ) (hYm : Measurable Y) (hτ1 : ∀ ω, 1 ≤ τ ω)
    (ρ : ℝ) (hρ : 1 < ρ) (hτ : Integrable (fun ω => ρ ^ τ ω) μ) (C : ℝ)
    (hY : ∀ ω, |Y ω| ≤ C * (τ ω : ℝ))
    (z z₁ : ℝ → ℂ) (z' z₁' : ℂ) (hz0 : z 0 = 1) (hz : HasDerivAt z z' 0)
    (hz₁0 : z₁ 0 = 1) (hz₁ : HasDerivAt z₁ z₁' 0)
    (hroot : ∀ᶠ v in 𝓝 (0 : ℝ),
      ∫ ω, z v ^ τ ω * Complex.exp (-(Complex.I * (v : ℂ) * (Y ω : ℂ))) ∂μ = 1)
    (hroot₁ : ∀ᶠ u in 𝓝 (0 : ℝ),
      ∫ ω, z₁ u ^ τ ω * Complex.exp (-(Complex.I * (u : ℂ))) ∂μ = 1) :
    z' = z₁' * ((∫ ω, Y ω ∂μ : ℝ) : ℂ) := by
  have h1 := root_slope_of_returns μ τ Y hτm hYm ρ hρ hτ C hY z z' hz0 hz hroot
  -- the reading one: `|1| ≤ 1 · τ`, the length being at least one
  have hY1 : ∀ ω, |(fun _ : Ω => (1 : ℝ)) ω| ≤ 1 * (τ ω : ℝ) := by
    intro ω
    simp only [abs_one, one_mul]
    exact_mod_cast hτ1 ω
  have hroot₁' : ∀ᶠ u in 𝓝 (0 : ℝ), ∫ ω, z₁ u ^ τ ω *
      Complex.exp (-(Complex.I * (u : ℂ) * (((fun _ : Ω => (1 : ℝ)) ω : ℝ) : ℂ))) ∂μ = 1 := by
    filter_upwards [hroot₁] with u hu
    simpa only [Complex.ofReal_one, mul_one] using hu
  have h2 := root_slope_of_returns μ τ (fun _ => 1) hτm measurable_const ρ hρ hτ 1 hY1 z₁ z₁'
    hz₁0 hz₁ hroot₁'
  have hint1 : ∫ _ω, (1 : ℝ) ∂μ = 1 := by simp
  simp only [hint1, Complex.ofReal_one, mul_one] at h2
  -- the mean length is not zero, since `z₁' E τ = i`
  have hT : ((∫ ω, (τ ω : ℝ) ∂μ : ℝ) : ℂ) ≠ 0 := by
    intro h
    rw [h, mul_zero] at h2
    exact Complex.I_ne_zero h2.symm
  apply mul_right_cancel₀ hT
  linear_combination h1 - ((∫ ω, Y ω ∂μ : ℝ) : ℂ) * h2

end Returns

end ClosedDescription.CommonPhase
