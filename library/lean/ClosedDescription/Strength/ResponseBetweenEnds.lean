import Mathlib
import ClosedDescription.History.Recurrence
import ClosedDescription.Field.LongWavelength
import ClosedDescription.Ends.Detection

/-!
# The response between two ends at long wavelength

On the two sheets of positions, at the wave vector `p`, the walk is `B_p = Recurrence.twoSheetsP w` with the
phases `w = LongWavelength.phase p ε`; with the weight `u = (1 - ε²μ²/6)/4` of a step (`stepWeightAt`) its law
is `K = 1 - u B_p` (`law`). Between two vectors `a`, `b` on the 160 arrivals the response is `b · K⁻¹ a`
(`response`, the pairing without conjugation). At long wavelength

    (ε²/6) b · K⁻¹ a  →  (Σ b)(Σ a)/160 · 1/(μ² + |p|²)        (ε → 0, ε ≠ 0):

what joins the two ends is the product of what each end has of the stationary state, times the pole; an end
whose entries add up to zero has no pole. `P = 𝟙𝟙ᵀ/160` is the uniform projector (`uniform2`).

* **A rank-one change** of an invertible matrix (`inv_sub_vecMulVec`):
  `(M - v wᵀ)⁻¹ = M⁻¹ + (1 - wᵀM⁻¹v)⁻¹ (M⁻¹v)(wᵀM⁻¹)` when `1 - wᵀM⁻¹v ≠ 0`.
* **Zero momentum.** The phases are one (`phase_zero`), `B_0` is `twoSheets` (`twoSheetsP_one_apply`), and
  `B_0 𝟙 = 4 𝟙`, `𝟙ᵀ B_0 = 4 𝟙ᵀ` (`twoSheetsP_one_mulVec`, `ones_vecMul_twoSheetsP_one`).
* **No eigenvalue `-4` on the eighty arrivals** (`no_minus_four`): where `|y|` is greatest, `B y = -4 y` gives
  the four arrivals of its row the value `-y`; the closed walk of five steps (`cycleStep`, `B_cycleStep`,
  `cycleStep_five`) changes the sign five times and returns, so `y = 0`.
* **The matrix of `4`**, `1 - B_0/4 + P`, is invertible (`isUnit_base`); it and its inverse fix `𝟙` on both
  sides (`base_fixes_ones`). On a vector of its kernel the entries add up to zero, so `B_0 v = 4 v`: the sum of
  the two sheets is uniform (`Detection.eq_smul_ones_of_mulVec`) and their difference has the value `-4`.
* **Near `ε = 0`.** `K(0) = 1 - B_0/4` (`law_zero`), every entry of `K` is continuous (`continuous_law_apply`),
  `K + P` is invertible near `0` with `(K + P)⁻¹ → (1 - B_0/4 + P)⁻¹` (`eventually_isUnit_law_add`,
  `tendsto_inv_law_add_apply`), and the eigenvector `ψ` of the largest eigenvalue `λ` tends to `4 𝟙`
  (`tendsto_branchVector`).
* **The denominator** `den = 1 - 𝟙ᵀ(K + P)⁻¹𝟙/160` (`den`): from `Kψ = (1 - uλ)ψ`,
  `den · 𝟙ᵀψ = (1 - uλ) · 𝟙ᵀ(K + P)⁻¹ψ` (`den_mul_sum`), so `den/(1 - uλ) → 1` (`tendsto_den_div`).
* **The response.** `K = (K + P) - (𝟙/160)𝟙ᵀ`: for `ε ≠ 0` near `0`, `K` is invertible and
  `b·K⁻¹a = b·(K+P)⁻¹a + den⁻¹ (b·(K+P)⁻¹𝟙/160)(𝟙ᵀ(K+P)⁻¹a)` (`response_eq`); with
  `(ε²/6)/(1 - uλ) → 1/(μ² + |p|²)` this gives `response_tendsto` and `response_tendsto_zero`. All in one
  theorem: `response_between_ends`.

Thing: two ends of the walk on the two sheets of positions, at a wave vector.
Unknown: what joins them at long wavelength.
Uses: `Recurrence` (`twoSheetsP`, `twoSheets`, `twoSheets_sums`, `card_twoSheets`); `LongWavelength` (`phase`, `phaseSum`, `branch`, `branchVector`, `branchVector_eigen`, `continuous_phaseSum`, `phaseSum_zero`, `eventually_four_lt`, `tendsto_branch`, `tendsto_pole_inverse`, `tendsto_pole`); `Detection` (`eq_smul_ones_of_mulVec`); `Problem.Graph` (`Flag`, `B`, `step`, `vEmpty`, `row_sums`, `card_flag`); Mathlib (matrices and their inverses, limits, the complex numbers).
Gives: `inv_sub_vecMulVec` (1); `phase_zero`, `twoSheetsP_one_apply`, `twoSheetsP_one_mulVec`, `ones_vecMul_twoSheetsP_one` (2); `no_minus_four` (3); `isUnit_base`, `base_fixes_ones` (4); `law_zero`, `continuous_law_apply`, `eventually_isUnit_law_add`, `tendsto_inv_law_add_apply` (5); `tendsto_branchVector` (6); `tendsto_den_div` (7); `response_tendsto` (8); `response_tendsto_zero` (9); `response_between_ends` (10).
-/

namespace ClosedDescription.ResponseBetweenEnds

open Filter Topology
open Problem.Graph (Flag B)
open scoped Matrix

noncomputable section

/-! ## The definitions -/

/-- The weight of a step, `u = (1 - ε²μ²/6)/4`. -/
def stepWeightAt (μ ε : ℝ) : ℝ := (1 - ε ^ 2 * μ ^ 2 / 6) / 4

/-- The law of the walk on the two sheets of positions at the wave vector `p`: `K = 1 - u B_p`. -/
def law (p : Fin 5 → ℝ) (μ ε : ℝ) : Matrix (Fin 2 × Flag) (Fin 2 × Flag) ℂ :=
  1 - ((stepWeightAt μ ε : ℝ) : ℂ) • Recurrence.twoSheetsP (LongWavelength.phase p ε)

/-- The uniform projector on the 160 arrivals of the two sheets, `P = 𝟙𝟙ᵀ/160`. -/
def uniform2 : Matrix (Fin 2 × Flag) (Fin 2 × Flag) ℂ := Matrix.of fun _ _ => (1 / 160 : ℂ)

/-- The response between the ends `a` and `b`: `b · K⁻¹ a`, the pairing without conjugation. -/
def response (p : Fin 5 → ℝ) (μ ε : ℝ) (a b : Fin 2 × Flag → ℂ) : ℂ :=
  b ⬝ᵥ ((law p μ ε)⁻¹ *ᵥ a)

/-- The denominator of the rank-one change, `1 - 𝟙ᵀ (K + P)⁻¹ 𝟙 / 160`. -/
def den (p : Fin 5 → ℝ) (μ ε : ℝ) : ℂ :=
  1 - ∑ x, ∑ y, (1 / 160 : ℂ) * ((law p μ ε + uniform2)⁻¹) x y

/-! ## Statement 1: a rank-one change of an invertible matrix -/

theorem mulVec_apply_sum {R : Type*} [CommRing R] {m n : Type*} [Fintype n] (M : Matrix m n R)
    (v : n → R) (i : m) : (M *ᵥ v) i = ∑ j, M i j * v j := rfl

theorem vecMul_apply_sum {R : Type*} [CommRing R] {m n : Type*} [Fintype m] (v : m → R)
    (M : Matrix m n R) (j : n) : (v ᵥ* M) j = ∑ i, v i * M i j := rfl

theorem mul_vecMulVec_eq {R : Type*} [CommRing R] {m n o : Type*} [Fintype n] (A : Matrix m n R)
    (x : n → R) (y : o → R) : A * Matrix.vecMulVec x y = Matrix.vecMulVec (A *ᵥ x) y := by
  ext i j
  rw [Matrix.mul_apply, Matrix.vecMulVec_apply, mulVec_apply_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.vecMulVec_apply]; ring

theorem vecMulVec_mul_eq {R : Type*} [CommRing R] {m n o : Type*} [Fintype n] (x : m → R)
    (y : n → R) (A : Matrix n o R) : Matrix.vecMulVec x y * A = Matrix.vecMulVec x (y ᵥ* A) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.vecMulVec_apply, vecMul_apply_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.vecMulVec_apply]; ring

theorem vecMulVec_mul_vecMulVec_eq {R : Type*} [CommRing R] {m n o : Type*} [Fintype n] (x : m → R)
    (y x' : n → R) (y' : o → R) :
    Matrix.vecMulVec x y * Matrix.vecMulVec x' y' = (y ⬝ᵥ x') • Matrix.vecMulVec x y' := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.vecMulVec_apply, Matrix.vecMulVec_apply]; ring

/-- **Statement 1. A rank-one change of an invertible matrix.** For `1 - wᵀM⁻¹v ≠ 0`, `M - v wᵀ` is
invertible, with the inverse `M⁻¹ + (1 - wᵀM⁻¹v)⁻¹ (M⁻¹v)(wᵀM⁻¹)`. -/
theorem inv_sub_vecMulVec {𝕜 : Type*} [Field 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n 𝕜) (hM : IsUnit M) (v w : n → 𝕜) (h : 1 - w ⬝ᵥ (M⁻¹ *ᵥ v) ≠ 0) :
    IsUnit (M - Matrix.vecMulVec v w) ∧
      (M - Matrix.vecMulVec v w)⁻¹ =
        M⁻¹ + (1 - w ⬝ᵥ (M⁻¹ *ᵥ v))⁻¹ • Matrix.vecMulVec (M⁻¹ *ᵥ v) (w ᵥ* M⁻¹) := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 hM
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hMv : M *ᵥ (M⁻¹ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
  have e1 : M * Matrix.vecMulVec (M⁻¹ *ᵥ v) (w ᵥ* M⁻¹) = Matrix.vecMulVec v (w ᵥ* M⁻¹) := by
    rw [mul_vecMulVec_eq, hMv]
  have e2 : Matrix.vecMulVec v w * M⁻¹ = Matrix.vecMulVec v (w ᵥ* M⁻¹) := vecMulVec_mul_eq v w M⁻¹
  have e3 : Matrix.vecMulVec v w * Matrix.vecMulVec (M⁻¹ *ᵥ v) (w ᵥ* M⁻¹) =
      (w ⬝ᵥ (M⁻¹ *ᵥ v)) • Matrix.vecMulVec v (w ᵥ* M⁻¹) :=
    vecMulVec_mul_vecMulVec_eq v w (M⁻¹ *ᵥ v) (w ᵥ* M⁻¹)
  have hinv : (1 - w ⬝ᵥ (M⁻¹ *ᵥ v))⁻¹ * (1 - w ⬝ᵥ (M⁻¹ *ᵥ v)) = 1 := inv_mul_cancel₀ h
  have hc : (1 - w ⬝ᵥ (M⁻¹ *ᵥ v))⁻¹ * (w ⬝ᵥ (M⁻¹ *ᵥ v)) = (1 - w ⬝ᵥ (M⁻¹ *ᵥ v))⁻¹ - 1 := by
    linear_combination (-1 : 𝕜) * hinv
  have key : (M - Matrix.vecMulVec v w) *
      (M⁻¹ + (1 - w ⬝ᵥ (M⁻¹ *ᵥ v))⁻¹ • Matrix.vecMulVec (M⁻¹ *ᵥ v) (w ᵥ* M⁻¹)) = 1 := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hMM, e1, e2, e3,
      smul_smul, hc, sub_smul, one_smul]
    abel
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse key),
    Matrix.inv_eq_right_inv key⟩

/-! ## Statement 2: zero momentum -/

/-- The sum of a constant over the 160 arrivals of the two sheets. -/
theorem sum_const_two (c : ℂ) : ∑ _x : Fin 2 × Flag, c = 160 * c := by
  rw [Finset.sum_const, Finset.card_univ, Recurrence.card_twoSheets, nsmul_eq_mul]
  norm_num

/-- The sum of a constant over the eighty arrivals. -/
theorem sum_const_flag (c : ℂ) : ∑ _x : Flag, c = 80 * c := by
  rw [Finset.sum_const, Finset.card_univ, Problem.Graph.card_flag, nsmul_eq_mul]
  norm_num

/-- A sum over the two sheets, sheet by sheet. -/
theorem sum_two (f : Fin 2 × Flag → ℂ) : ∑ x, f x = ∑ y : Flag, f (0, y) + ∑ y : Flag, f (1, y) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]

/-- **Statement 2 (a).** At `ε = 0` the phases are one. -/
theorem phase_zero (p : Fin 5 → ℝ) (t : Fin 5) : LongWavelength.phase p 0 t = 1 := by
  simp [LongWavelength.phase]

/-- **Statement 2 (b).** The entries of `twoSheetsP 1` are those of `twoSheets`. -/
theorem twoSheetsP_one_apply (a b : Fin 2 × Flag) :
    Recurrence.twoSheetsP (fun _ => (1 : ℂ)) a b = ((Recurrence.twoSheets a b : ℕ) : ℂ) := by
  by_cases h : a.1 = b.1
  · simp [Recurrence.twoSheetsP, Recurrence.twoSheets, h]
  · simp [Recurrence.twoSheetsP, Recurrence.twoSheets, h]

/-- **Statement 2 (b)**, as matrices. -/
theorem twoSheetsP_one :
    Recurrence.twoSheetsP (fun _ => (1 : ℂ)) = Recurrence.twoSheets.map (Nat.cast : ℕ → ℂ) := by
  ext a b
  rw [twoSheetsP_one_apply, Matrix.map_apply]

/-- **Statement 2 (c).** The vector of ones has the value `4` on the right. -/
theorem twoSheetsP_one_mulVec :
    Recurrence.twoSheetsP (fun _ => (1 : ℂ)) *ᵥ (fun _ => 1) = (4 : ℂ) • fun _ => 1 := by
  funext a
  rw [mulVec_apply_sum, Pi.smul_apply, smul_eq_mul]
  simp only [mul_one, twoSheetsP_one_apply]
  rw [← Nat.cast_sum, (Recurrence.twoSheets_sums a).1]
  norm_num

/-- **Statement 2 (c).** The vector of ones has the value `4` on the left. -/
theorem ones_vecMul_twoSheetsP_one :
    (fun _ => 1) ᵥ* Recurrence.twoSheetsP (fun _ => (1 : ℂ)) = (4 : ℂ) • fun _ => 1 := by
  funext b
  rw [vecMul_apply_sum, Pi.smul_apply, smul_eq_mul]
  simp only [one_mul, mul_one, twoSheetsP_one_apply]
  rw [← Nat.cast_sum, (Recurrence.twoSheets_sums b).2]
  norm_num

/-- On the first sheet, `B_0` reads the second. -/
theorem twoSheetsP_one_mulVec_zero (v : Fin 2 × Flag → ℂ) (x : Flag) :
    (Recurrence.twoSheetsP (fun _ => (1 : ℂ)) *ᵥ v) (0, x) = ∑ y, (B x y : ℂ) * v (1, y) := by
  rw [mulVec_apply_sum, sum_two]
  simp [twoSheetsP_one_apply, Recurrence.twoSheets]

/-- On the second sheet, `B_0` reads the first. -/
theorem twoSheetsP_one_mulVec_one (v : Fin 2 × Flag → ℂ) (x : Flag) :
    (Recurrence.twoSheetsP (fun _ => (1 : ℂ)) *ᵥ v) (1, x) = ∑ y, (B x y : ℂ) * v (0, y) := by
  rw [mulVec_apply_sum, sum_two]
  simp [twoSheetsP_one_apply, Recurrence.twoSheets]

/-! ## Statement 3: the walk on the eighty arrivals has no eigenvalue `-4` -/

/-- One step of a closed walk of five steps: from the arrival `(S, t)` along its line `t`, arriving along the
next line `t + 1`. -/
def cycleStep (x : Flag) : Flag := (Problem.Graph.step x.1 x.2, x.2 + 1)

/-- The step of the closed walk is a step of the walk: `B x (c x) = 1`. -/
theorem B_cycleStep : ∀ x : Flag, B x (cycleStep x) = 1 := by decide +kernel

/-- Five steps of the closed walk return to the same arrival (the five lines once each). -/
theorem cycleStep_five : ∀ x : Flag,
    cycleStep (cycleStep (cycleStep (cycleStep (cycleStep x)))) = x := by decide +kernel

theorem mulVec_real_apply (M : Matrix Flag Flag ℝ) (v : Flag → ℝ) (x : Flag) :
    (M *ᵥ v) x = ∑ y, M x y * v y := rfl

theorem row_sum_B (x : Flag) : ∑ y, (B x y : ℝ) = 4 := by
  rw [← Nat.cast_sum, Problem.Graph.row_sums x]
  norm_num

/-- **Statement 3.** The walk on the eighty arrivals has no eigenvalue `-4`. -/
theorem no_minus_four (y : Flag → ℝ) (hy : B.map (Nat.cast : ℕ → ℝ) *ᵥ y = (-4 : ℝ) • y) : y = 0 := by
  obtain ⟨x0, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun x => |y x|)
    ⟨((Problem.Graph.vEmpty, 0) : Flag), Finset.mem_univ _⟩
  have hmax' : ∀ x, |y x| ≤ |y x0| := fun x => hmax x (Finset.mem_univ _)
  -- at an arrival where `|y|` is greatest the next arrival of the closed walk carries `-y`
  have flip : ∀ x, |y x| = |y x0| → y (cycleStep x) = -y x := by
    intro x hx
    have hrow := congrFun hy x
    rw [mulVec_real_apply, Pi.smul_apply, smul_eq_mul] at hrow
    simp only [Matrix.map_apply] at hrow
    have hsum : ∑ z, (B x z : ℝ) * (y z * y x + y x ^ 2) = 0 := by
      have e : ∑ z, (B x z : ℝ) * (y z * y x + y x ^ 2) =
          (∑ z, (B x z : ℝ) * y z) * y x + (∑ z, (B x z : ℝ)) * y x ^ 2 := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ => by ring
      rw [e, hrow, row_sum_B]
      ring
    have hnn : ∀ z ∈ Finset.univ, 0 ≤ (B x z : ℝ) * (y z * y x + y x ^ 2) := by
      intro z _
      refine mul_nonneg (Nat.cast_nonneg _) ?_
      have h1 : |y z| ≤ |y x| := by rw [hx]; exact hmax' z
      have h2 : -(y z * y x) ≤ |y z| * |y x| := by
        rw [← abs_mul, ← abs_neg]
        exact le_abs_self _
      have h3 : |y z| * |y x| ≤ |y x| * |y x| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      have h4 : |y x| * |y x| = y x ^ 2 := by rw [abs_mul_abs_self, sq]
      linarith
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum (cycleStep x) (Finset.mem_univ _)
    rw [B_cycleStep x, Nat.cast_one, one_mul] at hz
    by_cases h0 : y x = 0
    · have hx0 : |y x0| = 0 := by rw [← hx, h0, abs_zero]
      have h5 : |y (cycleStep x)| ≤ 0 := by rw [← hx0]; exact hmax' _
      rw [abs_nonpos_iff.1 h5, h0, neg_zero]
    · have h6 : y x * (y (cycleStep x) + y x) = 0 := by linear_combination hz
      rcases mul_eq_zero.1 h6 with h7 | h7
      · exact absurd h7 h0
      · linear_combination h7
  have keep : ∀ x, |y x| = |y x0| → |y (cycleStep x)| = |y x0| := fun x hx => by
    rw [flip x hx, abs_neg, hx]
  have k1 := keep x0 rfl
  have k2 := keep _ k1
  have k3 := keep _ k2
  have k4 := keep _ k3
  have f1 := flip x0 rfl
  have f2 := flip _ k1
  have f3 := flip _ k2
  have f4 := flip _ k3
  have f5 := flip _ k4
  rw [cycleStep_five] at f5
  have hx0 : y x0 = 0 := by linarith
  funext x
  have hx := hmax' x
  rw [hx0, abs_zero] at hx
  exact abs_nonpos_iff.1 hx

/-- The real and the imaginary parts of a complex eigenvector of `B` with a real eigenvalue. -/
theorem re_im_mulVec (y : Flag → ℂ) (c : ℝ) (hy : ∀ x, ∑ z, (B x z : ℂ) * y z = (c : ℂ) * y x) :
    B.map (Nat.cast : ℕ → ℝ) *ᵥ (fun x => (y x).re) = c • (fun x => (y x).re) ∧
      B.map (Nat.cast : ℕ → ℝ) *ᵥ (fun x => (y x).im) = c • (fun x => (y x).im) := by
  constructor
  · funext x
    have h := congrArg Complex.re (hy x)
    rw [Complex.re_sum, Complex.re_ofReal_mul] at h
    rw [mulVec_real_apply, Pi.smul_apply, smul_eq_mul, ← h]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.map_apply, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  · funext x
    have h := congrArg Complex.im (hy x)
    rw [Complex.im_sum, Complex.im_ofReal_mul] at h
    rw [mulVec_real_apply, Pi.smul_apply, smul_eq_mul, ← h]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.map_apply, ← Complex.ofReal_natCast, Complex.im_ofReal_mul]

/-- Statement 3 for complex vectors. -/
theorem no_minus_four_complex (y : Flag → ℂ) (hy : ∀ x, ∑ z, (B x z : ℂ) * y z = -4 * y x) : y = 0 := by
  obtain ⟨h1, h2⟩ := re_im_mulVec y (-4) (fun x => by
    rw [hy x, Complex.ofReal_neg, Complex.ofReal_ofNat])
  have hr := no_minus_four _ h1
  have hi := no_minus_four _ h2
  funext x
  apply Complex.ext
  · simpa using congrFun hr x
  · simpa using congrFun hi x

/-- The eigenvectors of the value `4` of `B` are uniform, for complex vectors. -/
theorem four_complex (y : Flag → ℂ) (hy : ∀ x, ∑ z, (B x z : ℂ) * y z = 4 * y x) :
    ∃ c : ℂ, ∀ x, y x = c := by
  obtain ⟨h1, h2⟩ := re_im_mulVec y 4 (fun x => by rw [hy x, Complex.ofReal_ofNat])
  obtain ⟨a, ha⟩ := Detection.eq_smul_ones_of_mulVec _ h1
  obtain ⟨b, hb⟩ := Detection.eq_smul_ones_of_mulVec _ h2
  refine ⟨⟨a, b⟩, fun x => Complex.ext ?_ ?_⟩
  · simpa using congrFun ha x
  · simpa using congrFun hb x

/-! ## Statement 4: the matrix of `4` -/

theorem uniform2_mulVec (v : Fin 2 × Flag → ℂ) :
    uniform2 *ᵥ v = ((1 / 160) * ∑ x, v x) • fun _ => (1 : ℂ) := by
  funext a
  simp only [mulVec_apply_sum, uniform2, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, mul_one,
    Finset.mul_sum]

theorem uniform2_mulVec_ones : uniform2 *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
  rw [uniform2_mulVec, sum_const_two]
  funext a
  simp only [Pi.smul_apply, smul_eq_mul]
  norm_num

theorem ones_vecMul_uniform2 : (fun _ => (1 : ℂ)) ᵥ* uniform2 = fun _ => 1 := by
  funext a
  simp only [vecMul_apply_sum, uniform2, Matrix.of_apply, one_mul]
  rw [sum_const_two]
  norm_num

theorem base_mulVec_ones :
    ((1 : Matrix (Fin 2 × Flag) (Fin 2 × Flag) ℂ) - (1 / 4 : ℂ) • Recurrence.twoSheetsP (fun _ => 1) +
      uniform2) *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
  rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, twoSheetsP_one_mulVec,
    uniform2_mulVec_ones]
  funext x
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  norm_num

theorem ones_vecMul_base :
    (fun _ => (1 : ℂ)) ᵥ* ((1 : Matrix (Fin 2 × Flag) (Fin 2 × Flag) ℂ) -
      (1 / 4 : ℂ) • Recurrence.twoSheetsP (fun _ => 1) + uniform2) = fun _ => 1 := by
  rw [Matrix.vecMul_add, Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_smul, ones_vecMul_twoSheetsP_one,
    ones_vecMul_uniform2]
  funext x
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  norm_num

/-- **Statement 4.** `1 - B_0/4 + P` is invertible. -/
theorem isUnit_base :
    IsUnit ((1 : Matrix (Fin 2 × Flag) (Fin 2 × Flag) ℂ) - (1 / 4 : ℂ) • Recurrence.twoSheetsP (fun _ => 1) +
      uniform2) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  apply hv0
  -- the entries of `v` add up to zero
  have hs : ∑ x, v x = 0 := by
    have h := congrArg (fun u => (fun _ => (1 : ℂ)) ⬝ᵥ u) hv
    simp only [dotProduct_zero] at h
    rw [Matrix.dotProduct_mulVec, ones_vecMul_base] at h
    simpa [dotProduct] using h
  -- so `B_0 v = 4 v`
  have hB : ∀ a, (Recurrence.twoSheetsP (fun _ => (1 : ℂ)) *ᵥ v) a = 4 * v a := by
    intro a
    have h := congrFun hv a
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, uniform2_mulVec, hs] at h
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    linear_combination (-4 : ℂ) * h
  have h0 : ∀ x, ∑ y, (B x y : ℂ) * v (1, y) = 4 * v (0, x) := fun x => by
    rw [← twoSheetsP_one_mulVec_zero, hB]
  have h1 : ∀ x, ∑ y, (B x y : ℂ) * v (0, y) = 4 * v (1, x) := fun x => by
    rw [← twoSheetsP_one_mulVec_one, hB]
  -- the sum of the two sheets is uniform, their difference is zero
  obtain ⟨c, hc⟩ := four_complex (fun x => v (0, x) + v (1, x)) (fun x => by
    simp only [mul_add, Finset.sum_add_distrib, h0, h1]
    ring)
  have hd := no_minus_four_complex (fun x => v (0, x) - v (1, x)) (fun x => by
    simp only [mul_sub, Finset.sum_sub_distrib, h0, h1]
    ring)
  have hs2 : ∑ x : Flag, (v (0, x) + v (1, x)) = 0 := by
    rw [Finset.sum_add_distrib, ← sum_two, hs]
  have hc0 : c = 0 := by
    have e : ∑ x : Flag, (v (0, x) + v (1, x)) = ∑ _x : Flag, c := Finset.sum_congr rfl fun x _ => hc x
    rw [sum_const_flag, hs2] at e
    have h80 : (80 : ℂ) ≠ 0 := by norm_num
    exact (mul_eq_zero.1 e.symm).resolve_left h80
  funext a
  obtain ⟨i, x⟩ := a
  have e1 : v (0, x) + v (1, x) = 0 := (hc x).trans hc0
  have e2 : v (0, x) - v (1, x) = 0 := congrFun hd x
  show v (i, x) = 0
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
  · linear_combination (e1 + e2) / 2
  · linear_combination (e1 - e2) / 2

/-- **Statement 4.** The matrix `1 - B_0/4 + P` and its inverse fix the vector of ones on both sides. -/
theorem base_fixes_ones :
    ((1 : Matrix (Fin 2 × Flag) (Fin 2 × Flag) ℂ) - (1 / 4 : ℂ) • Recurrence.twoSheetsP (fun _ => 1) +
        uniform2) *ᵥ (fun _ => (1 : ℂ)) = (fun _ => 1) ∧
      (fun _ => (1 : ℂ)) ᵥ* ((1 : Matrix (Fin 2 × Flag) (Fin 2 × Flag) ℂ) -
        (1 / 4 : ℂ) • Recurrence.twoSheetsP (fun _ => 1) + uniform2) = (fun _ => 1) ∧
      ((1 : Matrix (Fin 2 × Flag) (Fin 2 × Flag) ℂ) - (1 / 4 : ℂ) • Recurrence.twoSheetsP (fun _ => 1) +
        uniform2)⁻¹ *ᵥ (fun _ => (1 : ℂ)) = (fun _ => 1) ∧
      (fun _ => (1 : ℂ)) ᵥ* ((1 : Matrix (Fin 2 × Flag) (Fin 2 × Flag) ℂ) -
        (1 / 4 : ℂ) • Recurrence.twoSheetsP (fun _ => 1) + uniform2)⁻¹ = (fun _ => 1) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 isUnit_base
  refine ⟨base_mulVec_ones, ones_vecMul_base, ?_, ?_⟩
  · conv_lhs => rw [← base_mulVec_ones]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · conv_lhs => rw [← ones_vecMul_base]
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one]

theorem inv_base_mulVec_const (c : ℂ) :
    ((1 : Matrix (Fin 2 × Flag) (Fin 2 × Flag) ℂ) - (1 / 4 : ℂ) • Recurrence.twoSheetsP (fun _ => 1) +
      uniform2)⁻¹ *ᵥ (fun _ => c) = fun _ => c := by
  have h : (fun _ : Fin 2 × Flag => c) = c • fun _ => (1 : ℂ) := by
    funext x
    simp
  rw [h, Matrix.mulVec_smul, base_fixes_ones.2.2.1]

theorem ones_vecMul_inv_base :
    (fun _ => (1 : ℂ)) ᵥ* ((1 : Matrix (Fin 2 × Flag) (Fin 2 × Flag) ℂ) -
      (1 / 4 : ℂ) • Recurrence.twoSheetsP (fun _ => 1) + uniform2)⁻¹ = fun _ => 1 :=
  base_fixes_ones.2.2.2

/-! ## Statement 5: the law near `ε = 0` -/

theorem stepWeightAt_zero (μ : ℝ) : stepWeightAt μ 0 = 1 / 4 := by
  simp [stepWeightAt]

/-- **Statement 5 (a).** `K(0) = 1 - B_0/4`. -/
theorem law_zero (p : Fin 5 → ℝ) (μ : ℝ) :
    law p μ 0 = 1 - (1 / 4 : ℂ) • Recurrence.twoSheetsP (fun _ => 1) := by
  have hw : LongWavelength.phase p 0 = fun _ => (1 : ℂ) := funext (phase_zero p)
  have hu : ((stepWeightAt μ 0 : ℝ) : ℂ) = 1 / 4 := by
    rw [stepWeightAt_zero]
    norm_num
  rw [law, hw, hu]

theorem continuous_phase (p : Fin 5 → ℝ) (t : Fin 5) :
    Continuous fun ε : ℝ => LongWavelength.phase p ε t := by
  unfold LongWavelength.phase
  fun_prop

theorem continuous_twoSheetsP_phase (p : Fin 5 → ℝ) (a b : Fin 2 × Flag) :
    Continuous fun ε : ℝ => Recurrence.twoSheetsP (LongWavelength.phase p ε) a b := by
  show Continuous fun ε : ℝ => if a.1 = b.1 then (0 : ℂ) else
    (if a.1 = 0 then LongWavelength.phase p ε a.2.2 else star (LongWavelength.phase p ε a.2.2)) *
      (B a.2 b.2 : ℂ)
  refine continuous_if_const _ (fun _ => continuous_const) (fun _ => ?_)
  exact (continuous_if_const _ (fun _ => continuous_phase p a.2.2)
    (fun _ => (continuous_phase p a.2.2).star)).mul continuous_const

theorem continuous_law (p : Fin 5 → ℝ) (μ : ℝ) : Continuous fun ε : ℝ => law p μ ε := by
  have hu : Continuous fun ε : ℝ => ((stepWeightAt μ ε : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (show Continuous fun ε : ℝ => stepWeightAt μ ε by
      unfold stepWeightAt
      fun_prop)
  have hB : Continuous fun ε : ℝ => Recurrence.twoSheetsP (LongWavelength.phase p ε) :=
    continuous_matrix fun a b => continuous_twoSheetsP_phase p a b
  show Continuous fun ε : ℝ =>
    (1 : Matrix (Fin 2 × Flag) (Fin 2 × Flag) ℂ) - ((stepWeightAt μ ε : ℝ) : ℂ) •
      Recurrence.twoSheetsP (LongWavelength.phase p ε)
  exact continuous_const.sub (hu.smul hB)

/-- **Statement 5 (b).** Every entry of `K` is continuous in `ε`. -/
theorem continuous_law_apply (p : Fin 5 → ℝ) (μ : ℝ) (a b : Fin 2 × Flag) :
    Continuous fun ε : ℝ => law p μ ε a b :=
  (continuous_law p μ).matrix_elem a b

theorem det_law_add_zero_ne (p : Fin 5 → ℝ) (μ : ℝ) : (law p μ 0 + uniform2).det ≠ 0 := by
  rw [law_zero]
  exact isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 isUnit_base)

/-- **Statement 5 (c).** `K + P` is invertible for all `ε` near `0`. -/
theorem eventually_isUnit_law_add (p : Fin 5 → ℝ) (μ : ℝ) :
    ∀ᶠ ε in nhds (0 : ℝ), IsUnit (law p μ ε + uniform2) := by
  have hc : Continuous fun ε : ℝ => law p μ ε + uniform2 := (continuous_law p μ).add continuous_const
  filter_upwards [hc.matrix_det.continuousAt.eventually_ne (det_law_add_zero_ne p μ)] with ε hε
  exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hε)

theorem tendsto_inv_law_add (p : Fin 5 → ℝ) (μ : ℝ) :
    Filter.Tendsto (fun ε : ℝ => (law p μ ε + uniform2)⁻¹) (nhds 0)
      (nhds (((1 : Matrix (Fin 2 × Flag) (Fin 2 × Flag) ℂ) -
        (1 / 4 : ℂ) • Recurrence.twoSheetsP (fun _ => 1) + uniform2)⁻¹)) := by
  have hc : Continuous fun ε : ℝ => law p μ ε + uniform2 := (continuous_law p μ).add continuous_const
  have h1 : ContinuousAt Ring.inverse (law p μ 0 + uniform2).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (det_law_add_zero_ne p μ)
  have hcA : ContinuousAt (fun ε : ℝ => law p μ ε + uniform2) 0 := hc.continuousAt
  have hinv : ContinuousAt (fun ε : ℝ => (law p μ ε + uniform2)⁻¹) 0 :=
    (continuousAt_matrix_inv _ h1).comp_of_eq hcA rfl
  have h := hinv.tendsto
  rw [← law_zero p μ]
  exact h

/-- **Statement 5 (d).** The inverse of `K + P` tends, entry by entry, to the inverse of the matrix of `4`. -/
theorem tendsto_inv_law_add_apply (p : Fin 5 → ℝ) (μ : ℝ) (a b : Fin 2 × Flag) :
    Filter.Tendsto (fun ε : ℝ => (law p μ ε + uniform2)⁻¹ a b) (nhds 0)
      (nhds (((1 : Matrix (Fin 2 × Flag) (Fin 2 × Flag) ℂ) -
        (1 / 4 : ℂ) • Recurrence.twoSheetsP (fun _ => 1) + uniform2)⁻¹ a b)) := by
  have hc : Continuous fun M : Matrix (Fin 2 × Flag) (Fin 2 × Flag) ℂ => M a b :=
    continuous_id.matrix_elem a b
  exact (hc.tendsto _).comp (tendsto_inv_law_add p μ)

/-! ## Statement 6: the eigenvector tends to the uniform vector -/

/-- **Statement 6.** The eigenvector of the largest eigenvalue tends to the uniform vector `4`. -/
theorem tendsto_branchVector (p : Fin 5 → ℝ) (x : Fin 2 × Flag) :
    Filter.Tendsto (fun ε : ℝ => LongWavelength.branchVector p ε x) (nhds 0) (nhds 4) := by
  obtain ⟨i, y⟩ := x
  have hZ : Filter.Tendsto (fun ε : ℝ => LongWavelength.phaseSum p ε) (nhds 0) (nhds 5) :=
    (LongWavelength.continuous_phaseSum p).tendsto' 0 5 (LongWavelength.phaseSum_zero p)
  have hlam : Filter.Tendsto
      (fun ε : ℝ => ((LongWavelength.branch ‖LongWavelength.phaseSum p ε‖ : ℝ) : ℂ)) (nhds 0) (nhds 4) := by
    have h := (Complex.continuous_ofReal.tendsto 4).comp (LongWavelength.tendsto_branch p)
    rw [Complex.ofReal_ofNat] at h
    exact h
  have hw : Filter.Tendsto (fun ε : ℝ => LongWavelength.phase p ε y.2) (nhds 0) (nhds 1) :=
    (continuous_phase p y.2).tendsto' 0 1 (phase_zero p y.2)
  have c1 : Filter.Tendsto (fun _ : ℝ => (1 : ℂ)) (nhds 0) (nhds 1) := tendsto_const_nhds
  have c4 : Filter.Tendsto (fun _ : ℝ => (4 : ℂ)) (nhds 0) (nhds 4) := tendsto_const_nhds
  have hden := (hlam.pow 2).sub c1
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
  · have h := (((hlam.mul hw).mul ((hlam.pow 2).add c4)).sub (hlam.mul hZ)).div hden (by norm_num)
    rw [show ((4 : ℂ) * 1 * (4 ^ 2 + 4) - 4 * 5) / (4 ^ 2 - 1) = 4 by norm_num] at h
    exact Filter.Tendsto.congr (fun ε => rfl) h
  · have h := (((hlam.mul hw.star).mul (hlam.mul hZ)).sub ((hlam.pow 2).add c4)).div hden (by norm_num)
    rw [show ((4 : ℂ) * star 1 * (4 * 5) - (4 ^ 2 + 4)) / (4 ^ 2 - 1) = 4 by norm_num] at h
    exact Filter.Tendsto.congr (fun ε => rfl) h

/-! ## Statement 7: the denominator -/

/-- The algebra of the denominator: if `M ψ = d ψ + (c Σψ) 𝟙` for an invertible `M`, then
`(1 - c 𝟙ᵀM⁻¹𝟙) Σψ = d 𝟙ᵀM⁻¹ψ`. -/
theorem rank_one_identity {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (hM : IsUnit M)
    (ψ : n → ℂ) (d c : ℂ) (h : M *ᵥ ψ = d • ψ + (c * ∑ x, ψ x) • fun _ => (1 : ℂ)) :
    (1 - c * ∑ x, (M⁻¹ *ᵥ fun _ => (1 : ℂ)) x) * ∑ x, ψ x = d * ∑ x, (M⁻¹ *ᵥ ψ) x := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 hM
  have h1 : ψ = d • (M⁻¹ *ᵥ ψ) + (c * ∑ x, ψ x) • (M⁻¹ *ᵥ fun _ => (1 : ℂ)) := by
    calc ψ = M⁻¹ *ᵥ (M *ᵥ ψ) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
      _ = d • (M⁻¹ *ᵥ ψ) + (c * ∑ x, ψ x) • (M⁻¹ *ᵥ fun _ => (1 : ℂ)) := by
          rw [h, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have e : ∀ x, ψ x = d * (M⁻¹ *ᵥ ψ) x + (c * ∑ x, ψ x) * (M⁻¹ *ᵥ fun _ => (1 : ℂ)) x := fun x => by
    have hx := congrFun h1 x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx
    exact hx
  have h2 : ∑ x, ψ x = d * ∑ x, (M⁻¹ *ᵥ ψ) x + (c * ∑ x, ψ x) * ∑ x, (M⁻¹ *ᵥ fun _ => (1 : ℂ)) x := by
    calc ∑ x, ψ x = ∑ x, (d * (M⁻¹ *ᵥ ψ) x + (c * ∑ x, ψ x) * (M⁻¹ *ᵥ fun _ => (1 : ℂ)) x) :=
          Finset.sum_congr rfl fun x _ => e x
      _ = d * ∑ x, (M⁻¹ *ᵥ ψ) x + (c * ∑ x, ψ x) * ∑ x, (M⁻¹ *ᵥ fun _ => (1 : ℂ)) x := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linear_combination h2

theorem den_eq (p : Fin 5 → ℝ) (μ ε : ℝ) :
    den p μ ε = 1 - (1 / 160) * ∑ x, ((law p μ ε + uniform2)⁻¹ *ᵥ fun _ => (1 : ℂ)) x := by
  simp only [den, mulVec_apply_sum, mul_one, Finset.mul_sum]

/-- On the eigenvector of the largest eigenvalue, `K ψ = (1 - uλ) ψ`. -/
theorem law_mulVec_branchVector (p : Fin 5 → ℝ) (μ ε : ℝ) (h4 : 4 < ‖LongWavelength.phaseSum p ε‖) :
    law p μ ε *ᵥ LongWavelength.branchVector p ε =
      ((1 - stepWeightAt μ ε * LongWavelength.branch ‖LongWavelength.phaseSum p ε‖ : ℝ) : ℂ) •
        LongWavelength.branchVector p ε := by
  have hB : Recurrence.twoSheetsP (LongWavelength.phase p ε) *ᵥ LongWavelength.branchVector p ε =
      ((LongWavelength.branch ‖LongWavelength.phaseSum p ε‖ : ℝ) : ℂ) • LongWavelength.branchVector p ε := by
    funext a
    rw [mulVec_apply_sum, Pi.smul_apply, smul_eq_mul]
    exact (LongWavelength.branchVector_eigen p ε h4).2 a
  rw [law, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hB, smul_smul]
  funext a
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- **The identity of the denominator**: `den · 𝟙ᵀψ = (1 - uλ) · 𝟙ᵀ(K + P)⁻¹ψ`. -/
theorem den_mul_sum (p : Fin 5 → ℝ) (μ ε : ℝ) (h4 : 4 < ‖LongWavelength.phaseSum p ε‖)
    (hM : IsUnit (law p μ ε + uniform2)) :
    den p μ ε * ∑ x, LongWavelength.branchVector p ε x =
      ((1 - stepWeightAt μ ε * LongWavelength.branch ‖LongWavelength.phaseSum p ε‖ : ℝ) : ℂ) *
        ∑ x, ((law p μ ε + uniform2)⁻¹ *ᵥ LongWavelength.branchVector p ε) x := by
  rw [den_eq]
  apply rank_one_identity _ hM
  rw [Matrix.add_mulVec, law_mulVec_branchVector p μ ε h4, uniform2_mulVec]

theorem tendsto_sum_branchVector (p : Fin 5 → ℝ) :
    Filter.Tendsto (fun ε : ℝ => ∑ x, LongWavelength.branchVector p ε x) (nhds 0) (nhds 640) := by
  have h640 : (640 : ℂ) = ∑ _x : Fin 2 × Flag, (4 : ℂ) := by
    rw [sum_const_two]
    norm_num
  rw [h640]
  exact tendsto_finsetSum _ fun x _ => tendsto_branchVector p x

theorem tendsto_mulVec {l : Filter ℝ} {F : ℝ → Matrix (Fin 2 × Flag) (Fin 2 × Flag) ℂ}
    {A : Matrix (Fin 2 × Flag) (Fin 2 × Flag) ℂ} {v : ℝ → Fin 2 × Flag → ℂ} {w : Fin 2 × Flag → ℂ}
    (hF : ∀ i j, Filter.Tendsto (fun ε => F ε i j) l (nhds (A i j)))
    (hv : ∀ j, Filter.Tendsto (fun ε => v ε j) l (nhds (w j))) (i : Fin 2 × Flag) :
    Filter.Tendsto (fun ε => (F ε *ᵥ v ε) i) l (nhds ((A *ᵥ w) i)) := by
  simp only [mulVec_apply_sum]
  exact tendsto_finsetSum _ fun j _ => (hF i j).mul (hv j)

theorem tendsto_vecMul {l : Filter ℝ} {F : ℝ → Matrix (Fin 2 × Flag) (Fin 2 × Flag) ℂ}
    {A : Matrix (Fin 2 × Flag) (Fin 2 × Flag) ℂ} {v : ℝ → Fin 2 × Flag → ℂ} {w : Fin 2 × Flag → ℂ}
    (hF : ∀ i j, Filter.Tendsto (fun ε => F ε i j) l (nhds (A i j)))
    (hv : ∀ i, Filter.Tendsto (fun ε => v ε i) l (nhds (w i))) (j : Fin 2 × Flag) :
    Filter.Tendsto (fun ε => (v ε ᵥ* F ε) j) l (nhds ((w ᵥ* A) j)) := by
  simp only [vecMul_apply_sum]
  exact tendsto_finsetSum _ fun i _ => (hv i).mul (hF i j)

theorem tendsto_dotProduct {l : Filter ℝ} {f g : ℝ → Fin 2 × Flag → ℂ} {a b : Fin 2 × Flag → ℂ}
    (hf : ∀ i, Filter.Tendsto (fun ε => f ε i) l (nhds (a i)))
    (hg : ∀ i, Filter.Tendsto (fun ε => g ε i) l (nhds (b i))) :
    Filter.Tendsto (fun ε => f ε ⬝ᵥ g ε) l (nhds (a ⬝ᵥ b)) := by
  simp only [dotProduct]
  exact tendsto_finsetSum _ fun i _ => (hf i).mul (hg i)

theorem tendsto_sum_inv_mulVec (p : Fin 5 → ℝ) (μ : ℝ) :
    Filter.Tendsto (fun ε : ℝ => ∑ x, ((law p μ ε + uniform2)⁻¹ *ᵥ LongWavelength.branchVector p ε) x)
      (nhds 0) (nhds 640) := by
  have h := tendsto_finsetSum (Finset.univ : Finset (Fin 2 × Flag)) fun x _ =>
    tendsto_mulVec (tendsto_inv_law_add_apply p μ) (tendsto_branchVector p) x
  have hval : ∑ x : Fin 2 × Flag, (((1 : Matrix (Fin 2 × Flag) (Fin 2 × Flag) ℂ) -
      (1 / 4 : ℂ) • Recurrence.twoSheetsP (fun _ => 1) + uniform2)⁻¹ *ᵥ fun _ => (4 : ℂ)) x = 640 := by
    simp only [inv_base_mulVec_const, sum_const_two]
    norm_num
  rw [hval] at h
  exact h

/-- Where the inverse of the pole is not zero: `1 - uλ ≠ 0` for `ε ≠ 0` near `0`. -/
theorem eventually_pole_ne (p : Fin 5 → ℝ) (hp : ∑ k, p k = 0) (μ : ℝ) (hm : μ ^ 2 + p ⬝ᵥ p ≠ 0) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) {0}ᶜ,
      (1 - stepWeightAt μ ε * LongWavelength.branch ‖LongWavelength.phaseSum p ε‖ : ℝ) ≠ 0 := by
  have h6 : (μ ^ 2 + p ⬝ᵥ p) / 6 ≠ 0 := div_ne_zero hm (by norm_num)
  filter_upwards [(LongWavelength.tendsto_pole_inverse p hp μ).eventually_ne h6] with ε hε h0
  apply hε
  have h0' : 1 - (1 - ε ^ 2 * μ ^ 2 / 6) / 4 * LongWavelength.branch ‖LongWavelength.phaseSum p ε‖ = 0 := h0
  show (1 - (1 - ε ^ 2 * μ ^ 2 / 6) / 4 * LongWavelength.branch ‖LongWavelength.phaseSum p ε‖) / ε ^ 2 = 0
  rw [h0', zero_div]

/-- **Statement 7. The denominator.** For `Σ p = 0` and `μ² + |p|² ≠ 0`, `den/(1 - uλ) → 1`. -/
theorem tendsto_den_div (p : Fin 5 → ℝ) (hp : ∑ k, p k = 0) (μ : ℝ) (hm : μ ^ 2 + p ⬝ᵥ p ≠ 0) :
    Filter.Tendsto (fun ε : ℝ => den p μ ε /
      ((1 - stepWeightAt μ ε * LongWavelength.branch ‖LongWavelength.phaseSum p ε‖ : ℝ) : ℂ))
      (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
  have hS1 := tendsto_sum_branchVector p
  have hS2 := tendsto_sum_inv_mulVec p μ
  have hq : Filter.Tendsto (fun ε : ℝ =>
      (∑ x, ((law p μ ε + uniform2)⁻¹ *ᵥ LongWavelength.branchVector p ε) x) /
        ∑ x, LongWavelength.branchVector p ε x) (nhdsWithin 0 {0}ᶜ) (nhds ((640 : ℂ) / 640)) :=
    (hS2.div hS1 (by norm_num)).mono_left nhdsWithin_le_nhds
  rw [show (640 : ℂ) / 640 = 1 by norm_num] at hq
  refine Filter.Tendsto.congr' ?_ hq
  have hS1ne : ∀ᶠ ε in nhds (0 : ℝ), ∑ x, LongWavelength.branchVector p ε x ≠ 0 :=
    hS1.eventually_ne (by norm_num)
  filter_upwards [eventually_pole_ne p hp μ hm,
    (hS1ne.and ((LongWavelength.eventually_four_lt p).and (eventually_isUnit_law_add p μ))).filter_mono
      nhdsWithin_le_nhds] with ε hd hrest
  obtain ⟨hS, h4, hM⟩ := hrest
  have key := den_mul_sum p μ ε h4 hM
  have hd' : ((1 - stepWeightAt μ ε * LongWavelength.branch ‖LongWavelength.phaseSum p ε‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 hd
  rw [div_eq_div_iff hS hd', key]
  ring

/-! ## Statement 8: the response between two ends -/

theorem uniform2_eq_vecMulVec :
    uniform2 = Matrix.vecMulVec (fun _ : Fin 2 × Flag => (1 / 160 : ℂ)) (fun _ => 1) := by
  ext i j
  simp only [uniform2, Matrix.of_apply, Matrix.vecMulVec_apply, mul_one]

theorem law_eq_sub (p : Fin 5 → ℝ) (μ ε : ℝ) :
    law p μ ε = (law p μ ε + uniform2) -
      Matrix.vecMulVec (fun _ : Fin 2 × Flag => (1 / 160 : ℂ)) (fun _ => 1) := by
  rw [← uniform2_eq_vecMulVec, add_sub_cancel_right]

theorem one_sub_dot_eq_den (p : Fin 5 → ℝ) (μ ε : ℝ) :
    1 - (fun _ : Fin 2 × Flag => (1 : ℂ)) ⬝ᵥ ((law p μ ε + uniform2)⁻¹ *ᵥ fun _ => (1 / 160 : ℂ)) =
      den p μ ε := by
  simp only [den, dotProduct, one_mul, mulVec_apply_sum]
  congr 1
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_comm _ _

theorem mulVec_vecMulVec_eq (x y a : Fin 2 × Flag → ℂ) :
    Matrix.vecMulVec x y *ᵥ a = (y ⬝ᵥ a) • x := by
  funext i
  rw [mulVec_apply_sum, Pi.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [Matrix.vecMulVec_apply]; ring

/-- `K` is invertible where `K + P` is and the denominator is not zero. -/
theorem isUnit_law (p : Fin 5 → ℝ) (μ ε : ℝ) (hM : IsUnit (law p μ ε + uniform2)) (hden : den p μ ε ≠ 0) :
    IsUnit (law p μ ε) := by
  have h1 : 1 - (fun _ : Fin 2 × Flag => (1 : ℂ)) ⬝ᵥ ((law p μ ε + uniform2)⁻¹ *ᵥ fun _ => (1 / 160 : ℂ)) ≠ 0 := by
    rw [one_sub_dot_eq_den]
    exact hden
  rw [law_eq_sub]
  exact (inv_sub_vecMulVec _ hM _ _ h1).1

/-- **The response by the rank-one change**: `b·K⁻¹a = b·M⁻¹a + den⁻¹ (b·M⁻¹𝟙/160)(𝟙ᵀM⁻¹a)`,
`M = K + P`. -/
theorem response_eq (p : Fin 5 → ℝ) (μ ε : ℝ) (a b : Fin 2 × Flag → ℂ) (hM : IsUnit (law p μ ε + uniform2))
    (hden : den p μ ε ≠ 0) :
    response p μ ε a b = b ⬝ᵥ ((law p μ ε + uniform2)⁻¹ *ᵥ a) +
      (den p μ ε)⁻¹ * ((b ⬝ᵥ ((law p μ ε + uniform2)⁻¹ *ᵥ fun _ => (1 / 160 : ℂ))) *
        (((fun _ => (1 : ℂ)) ᵥ* (law p μ ε + uniform2)⁻¹) ⬝ᵥ a)) := by
  have h1 : 1 - (fun _ : Fin 2 × Flag => (1 : ℂ)) ⬝ᵥ ((law p μ ε + uniform2)⁻¹ *ᵥ fun _ => (1 / 160 : ℂ)) ≠ 0 := by
    rw [one_sub_dot_eq_den]
    exact hden
  have hinv := (inv_sub_vecMulVec _ hM (fun _ : Fin 2 × Flag => (1 / 160 : ℂ)) (fun _ => 1) h1).2
  rw [← law_eq_sub, one_sub_dot_eq_den] at hinv
  rw [response, hinv, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
    mulVec_vecMulVec_eq, dotProduct_smul]
  simp only [smul_eq_mul]
  ring

/-- Where `K + P` is invertible, `1 - uλ ≠ 0` and the denominator is not zero: `ε ≠ 0` near `0`. -/
theorem eventually_good (p : Fin 5 → ℝ) (hp : ∑ k, p k = 0) (μ : ℝ) (hm : μ ^ 2 + p ⬝ᵥ p ≠ 0) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) {0}ᶜ, IsUnit (law p μ ε + uniform2) ∧
      (1 - stepWeightAt μ ε * LongWavelength.branch ‖LongWavelength.phaseSum p ε‖ : ℝ) ≠ 0 ∧
      den p μ ε ≠ 0 := by
  filter_upwards [(eventually_isUnit_law_add p μ).filter_mono nhdsWithin_le_nhds,
    eventually_pole_ne p hp μ hm,
    (tendsto_den_div p hp μ hm).eventually_ne (one_ne_zero : (1 : ℂ) ≠ 0)] with ε hM hd hq
  refine ⟨hM, hd, fun h0 => hq ?_⟩
  rw [h0, zero_div]

theorem split_aux (e d n F1 X : ℂ) (hd : d ≠ 0) :
    e * F1 + e / d * (d / n) * X = e * (F1 + n⁻¹ * X) := by
  rw [div_mul_div_comm, mul_comm e d, mul_div_mul_left e n hd]
  ring

/-- The entries of `(K + P)⁻¹` on `ε ≠ 0` near `0`. -/
theorem tendsto_inv_entries (p : Fin 5 → ℝ) (μ : ℝ) (i j : Fin 2 × Flag) :
    Filter.Tendsto (fun ε : ℝ => (law p μ ε + uniform2)⁻¹ i j) (nhdsWithin 0 {0}ᶜ)
      (nhds (((1 : Matrix (Fin 2 × Flag) (Fin 2 × Flag) ℂ) -
        (1 / 4 : ℂ) • Recurrence.twoSheetsP (fun _ => 1) + uniform2)⁻¹ i j)) :=
  (tendsto_inv_law_add_apply p μ i j).mono_left nhdsWithin_le_nhds

/-- `b·(K + P)⁻¹a → b·N⁻¹a`. -/
theorem tendsto_first (p : Fin 5 → ℝ) (μ : ℝ) (a b : Fin 2 × Flag → ℂ) :
    Filter.Tendsto (fun ε : ℝ => b ⬝ᵥ ((law p μ ε + uniform2)⁻¹ *ᵥ a)) (nhdsWithin 0 {0}ᶜ)
      (nhds (b ⬝ᵥ (((1 : Matrix (Fin 2 × Flag) (Fin 2 × Flag) ℂ) -
        (1 / 4 : ℂ) • Recurrence.twoSheetsP (fun _ => 1) + uniform2)⁻¹ *ᵥ a))) :=
  tendsto_dotProduct (f := fun _ => b) (g := fun ε => (law p μ ε + uniform2)⁻¹ *ᵥ a)
    (fun _ => tendsto_const_nhds)
    (tendsto_mulVec (v := fun _ => a) (w := a) (tendsto_inv_entries p μ) (fun _ => tendsto_const_nhds))

/-- `b·(K + P)⁻¹𝟙/160 → (Σ b)/160`. -/
theorem tendsto_second (p : Fin 5 → ℝ) (μ : ℝ) (b : Fin 2 × Flag → ℂ) :
    Filter.Tendsto (fun ε : ℝ => b ⬝ᵥ ((law p μ ε + uniform2)⁻¹ *ᵥ fun _ => (1 / 160 : ℂ)))
      (nhdsWithin 0 {0}ᶜ) (nhds ((1 / 160 : ℂ) * ∑ x, b x)) := by
  have h := tendsto_first p μ (fun _ => (1 / 160 : ℂ)) b
  rw [inv_base_mulVec_const] at h
  have hb : b ⬝ᵥ (fun _ => (1 / 160 : ℂ)) = (1 / 160 : ℂ) * ∑ x, b x := by
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [hb] at h
  exact h

/-- `𝟙ᵀ(K + P)⁻¹a → Σ a`. -/
theorem tendsto_third (p : Fin 5 → ℝ) (μ : ℝ) (a : Fin 2 × Flag → ℂ) :
    Filter.Tendsto (fun ε : ℝ => ((fun _ => (1 : ℂ)) ᵥ* (law p μ ε + uniform2)⁻¹) ⬝ᵥ a)
      (nhdsWithin 0 {0}ᶜ) (nhds (∑ x, a x)) := by
  have h : Filter.Tendsto (fun ε : ℝ => ((fun _ => (1 : ℂ)) ᵥ* (law p μ ε + uniform2)⁻¹) ⬝ᵥ a)
      (nhdsWithin 0 {0}ᶜ) (nhds (((fun _ => (1 : ℂ)) ᵥ* ((1 : Matrix (Fin 2 × Flag) (Fin 2 × Flag) ℂ) -
        (1 / 4 : ℂ) • Recurrence.twoSheetsP (fun _ => 1) + uniform2)⁻¹) ⬝ᵥ a)) :=
    tendsto_dotProduct (f := fun ε => (fun _ => (1 : ℂ)) ᵥ* (law p μ ε + uniform2)⁻¹) (g := fun _ => a)
      (tendsto_vecMul (v := fun _ _ => (1 : ℂ)) (w := fun _ => 1) (tendsto_inv_entries p μ)
        (fun _ => tendsto_const_nhds))
      (fun _ => tendsto_const_nhds)
  rw [ones_vecMul_inv_base] at h
  have ha : (fun _ => (1 : ℂ)) ⬝ᵥ a = ∑ x, a x := by
    simp only [dotProduct, one_mul]
  rw [ha] at h
  exact h

/-- `ε²/6 → 0`. -/
theorem tendsto_step_sq :
    Filter.Tendsto (fun ε : ℝ => ((ε ^ 2 / 6 : ℝ) : ℂ)) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  have hc : Continuous fun ε : ℝ => ((ε ^ 2 / 6 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (show Continuous fun ε : ℝ => ε ^ 2 / 6 by fun_prop)
  exact (hc.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds

/-- The pole, in the complex numbers: `(ε²/6)/(1 - uλ) → 1/(μ² + |p|²)`. -/
theorem tendsto_pole_complex (p : Fin 5 → ℝ) (hp : ∑ k, p k = 0) (μ : ℝ) (hm : μ ^ 2 + p ⬝ᵥ p ≠ 0) :
    Filter.Tendsto (fun ε : ℝ => ((ε ^ 2 / 6 : ℝ) : ℂ) /
      ((1 - stepWeightAt μ ε * LongWavelength.branch ‖LongWavelength.phaseSum p ε‖ : ℝ) : ℂ))
      (nhdsWithin 0 {0}ᶜ) (nhds ((1 / (μ ^ 2 + p ⬝ᵥ p) : ℝ) : ℂ)) := by
  have h := (Complex.continuous_ofReal.tendsto _).comp (LongWavelength.tendsto_pole p hp μ hm)
  refine Filter.Tendsto.congr (fun ε => ?_) h
  rw [Function.comp_apply, ← Complex.ofReal_div, div_div]
  rfl

/-- `(1 - uλ)/den → 1`. -/
theorem tendsto_den_ratio (p : Fin 5 → ℝ) (hp : ∑ k, p k = 0) (μ : ℝ) (hm : μ ^ 2 + p ⬝ᵥ p ≠ 0) :
    Filter.Tendsto (fun ε : ℝ =>
      ((1 - stepWeightAt μ ε * LongWavelength.branch ‖LongWavelength.phaseSum p ε‖ : ℝ) : ℂ) / den p μ ε)
      (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
  have h := (tendsto_den_div p hp μ hm).inv₀ one_ne_zero
  rw [inv_one] at h
  exact Filter.Tendsto.congr (fun ε => inv_div _ _) h

/-- **Statement 8. The response between two ends at long wavelength.** For `Σ p = 0` and
`μ² + |p|² ≠ 0`: `K` is invertible for `ε ≠ 0` near `0`, and
`(ε²/6) b·K⁻¹a → (Σ b)(Σ a)/160 · 1/(μ² + |p|²)`. -/
theorem response_tendsto (p : Fin 5 → ℝ) (hp : ∑ k, p k = 0) (μ : ℝ) (hm : μ ^ 2 + p ⬝ᵥ p ≠ 0)
    (a b : Fin 2 × Flag → ℂ) :
    (∀ᶠ ε in nhdsWithin (0 : ℝ) {0}ᶜ, IsUnit (law p μ ε)) ∧
      Filter.Tendsto (fun ε : ℝ => ((ε ^ 2 / 6 : ℝ) : ℂ) * response p μ ε a b) (nhdsWithin 0 {0}ᶜ)
        (nhds ((∑ x, b x) * (∑ x, a x) / 160 * ((1 / (μ ^ 2 + p ⬝ᵥ p) : ℝ) : ℂ))) := by
  have hev := eventually_good p hp μ hm
  refine ⟨hev.mono fun ε h => isUnit_law p μ ε h.1 h.2.2, ?_⟩
  -- the first term: `b·(K + P)⁻¹a` has a finite limit
  obtain ⟨L1, hF1⟩ : ∃ L1 : ℂ, Filter.Tendsto
      (fun ε : ℝ => b ⬝ᵥ ((law p μ ε + uniform2)⁻¹ *ᵥ a)) (nhdsWithin 0 {0}ᶜ) (nhds L1) :=
    ⟨_, tendsto_first p μ a b⟩
  have hlim := (tendsto_step_sq.mul hF1).add
    (((tendsto_pole_complex p hp μ hm).mul (tendsto_den_ratio p hp μ hm)).mul
      ((tendsto_second p μ b).mul (tendsto_third p μ a)))
  have hval : (0 : ℂ) * L1 + ((1 / (μ ^ 2 + p ⬝ᵥ p) : ℝ) : ℂ) * 1 * ((1 / 160 : ℂ) * (∑ x, b x) * ∑ x, a x) =
      (∑ x, b x) * (∑ x, a x) / 160 * ((1 / (μ ^ 2 + p ⬝ᵥ p) : ℝ) : ℂ) := by
    ring
  rw [hval] at hlim
  refine Filter.Tendsto.congr' ?_ hlim
  filter_upwards [hev] with ε hε
  obtain ⟨hM, hd, hden⟩ := hε
  rw [response_eq p μ ε a b hM hden]
  exact split_aux _ _ _ _ _ (Complex.ofReal_ne_zero.2 hd)

/-! ## Statement 9: an end with no stationary part has no pole -/

/-- **Statement 9.** If the entries of one end add up to zero, the limit is `0`. -/
theorem response_tendsto_zero (p : Fin 5 → ℝ) (hp : ∑ k, p k = 0) (μ : ℝ) (hm : μ ^ 2 + p ⬝ᵥ p ≠ 0)
    (a b : Fin 2 × Flag → ℂ) (hab : ∑ x, a x = 0 ∨ ∑ x, b x = 0) :
    Filter.Tendsto (fun ε : ℝ => ((ε ^ 2 / 6 : ℝ) : ℂ) * response p μ ε a b) (nhdsWithin 0 {0}ᶜ)
      (nhds 0) := by
  have h := (response_tendsto p hp μ hm a b).2
  have h0 : (∑ x, b x) * (∑ x, a x) / 160 * ((1 / (μ ^ 2 + p ⬝ᵥ p) : ℝ) : ℂ) = 0 := by
    rcases hab with hab | hab <;> rw [hab] <;> ring
  rw [h0] at h
  exact h

/-! ## Statement 10: one theorem -/

/-- **Statement 10. The response between two ends at long wavelength**: the matrix of `4` is invertible and
fixes the vector of ones (statement 4); for `Σ p = 0` and `μ² + |p|² ≠ 0` the law is invertible for `ε ≠ 0`
near `0` and `(ε²/6) b·K⁻¹a → (Σ b)(Σ a)/160 · 1/(μ² + |p|²)` (statement 8), which is `0` when one end has
entries that add up to zero (statement 9). -/
theorem response_between_ends (p : Fin 5 → ℝ) (hp : ∑ k, p k = 0) (μ : ℝ) (hm : μ ^ 2 + p ⬝ᵥ p ≠ 0)
    (a b : Fin 2 × Flag → ℂ) :
    (IsUnit ((1 : Matrix (Fin 2 × Flag) (Fin 2 × Flag) ℂ) - (1 / 4 : ℂ) • Recurrence.twoSheetsP (fun _ => 1) +
        uniform2) ∧
      ((1 : Matrix (Fin 2 × Flag) (Fin 2 × Flag) ℂ) - (1 / 4 : ℂ) • Recurrence.twoSheetsP (fun _ => 1) +
          uniform2) *ᵥ (fun _ => (1 : ℂ)) = (fun _ => 1) ∧
      (fun _ => (1 : ℂ)) ᵥ* ((1 : Matrix (Fin 2 × Flag) (Fin 2 × Flag) ℂ) -
          (1 / 4 : ℂ) • Recurrence.twoSheetsP (fun _ => 1) + uniform2) = (fun _ => 1) ∧
      ((1 : Matrix (Fin 2 × Flag) (Fin 2 × Flag) ℂ) - (1 / 4 : ℂ) • Recurrence.twoSheetsP (fun _ => 1) +
          uniform2)⁻¹ *ᵥ (fun _ => (1 : ℂ)) = (fun _ => 1) ∧
      (fun _ => (1 : ℂ)) ᵥ* ((1 : Matrix (Fin 2 × Flag) (Fin 2 × Flag) ℂ) -
          (1 / 4 : ℂ) • Recurrence.twoSheetsP (fun _ => 1) + uniform2)⁻¹ = (fun _ => 1)) ∧
    ((∀ᶠ ε in nhdsWithin (0 : ℝ) {0}ᶜ, IsUnit (law p μ ε)) ∧
      Filter.Tendsto (fun ε : ℝ => ((ε ^ 2 / 6 : ℝ) : ℂ) * response p μ ε a b) (nhdsWithin 0 {0}ᶜ)
        (nhds ((∑ x, b x) * (∑ x, a x) / 160 * ((1 / (μ ^ 2 + p ⬝ᵥ p) : ℝ) : ℂ)))) ∧
    (∑ x, a x = 0 ∨ ∑ x, b x = 0 →
      Filter.Tendsto (fun ε : ℝ => ((ε ^ 2 / 6 : ℝ) : ℂ) * response p μ ε a b) (nhdsWithin 0 {0}ᶜ)
        (nhds 0)) :=
  ⟨⟨isUnit_base, base_fixes_ones⟩, response_tendsto p hp μ hm a b, response_tendsto_zero p hp μ hm a b⟩

end

end ClosedDescription.ResponseBetweenEnds
