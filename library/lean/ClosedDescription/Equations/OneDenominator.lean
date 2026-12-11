import Mathlib
import ClosedDescription.Equations.Kernel

/-!
# One denominator: the residue at a simple root and the motion of the root

A finite complex matrix `T` has a simple root when there are a right vector `r` and a left vector `l` with
`T r = lam r`, `l T = lam l`, `l ⬝ᵥ r = 1`, `lam ≠ 0`, and `1 - z₀ T + r l` invertible at `z₀ = lam⁻¹`
(`SimpleRoot`; without `lam ≠ 0` the root is lost, `simpleRoot_needs_ne_zero`). The kernel is `K(z) = 1 - z T`
(`Kernel.kernel`); `Q = r l` is its projector at the root.

* `Q` is a projector that `T` and `K(z)` multiply by numbers (`proj`). At `z₀` the kernel is singular and its
  null vectors are the multiples of `r`: the closed equation has one solution up to a factor (`kernel_ker`).
* Away from the root, `K(z)⁻¹ = (1 - z lam)⁻¹ Q + (K(z) + Q)⁻¹ (1 - Q)` (`resolvent_split`); at the root the
  right side is not the inverse (`resolvent_split_at_root`).
* The residue: `(z - z₀) K(z)⁻¹ → (l ⬝ᵥ K_z r)⁻¹ Q`, with `K_z = -T` the derivative of the kernel in `z` and
  `l ⬝ᵥ K_z r = -lam` (`tendsto_residue`). The response between two ends to a marked step `z T D`, over the
  response of the closed end, tends to `l ⬝ᵥ D r`, whatever the reading (`sourced_ratio`).
* The determinant of a family of matrices through `K(z₀)` has the derivative `det (K(z₀) + Q) (l ⬝ᵥ E r)`, `E`
  the derivative of the family (`hasDerivAt_det`): the adjugate of `K(z₀)` is `det (K(z₀) + Q) Q`.
* By the implicit function theorem the root of `det (1 - z T(μ)) = 0` near `z₀` moves with `μ`, and
  `z'(0) = -(l ⬝ᵥ K_μ r)/(l ⬝ᵥ K_z r)` (`root_of_family`); for `T + μ D` this is `-z₀² (l ⬝ᵥ D r)` (`root_shift`).
  The residue and the motion of the root have the same denominator `l ⬝ᵥ K_z r` (`one_denominator`).
* Unit row and column sums, `r = 1/m`, `l = 1`: a phase `e^{-i v c}` on the steps into a set `A` moves the root
  at the rate `-i z'(0)/z(0) = c |A|/m`, at first order (`phase_mark`) and for the exponential
  (`phase_mark_exp`); no marked state gives `0`, every state marked with `c = 1` gives `1`
  (`phase_mark_controls`).

Thing: a finite complex matrix with a simple root of `det (1 - z T)`, its right and left vectors, a mark.
Unknown: the residue of `(1 - z T)⁻¹` at the root and the motion of the root under the mark.
Uses: `Kernel` (`kernel`); Mathlib (the implicit function theorem `implicitFunctionOfBivariate`, the matrix determinant lemma).
Gives: `SimpleRoot`, `proj`, `kernel_ker`, `resolvent_split`, `tendsto_residue`, `sourced_ratio`, `hasDerivAt_det`, `root_of_family`, `root_shift`, `one_denominator`, `phase_mark`, `phase_mark_exp`.
-/

namespace ClosedDescription.OneDenominator

open Filter Topology
open scoped Matrix
open ClosedDescription.Kernel (kernel)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## The simple root -/

/-- **A simple root** of `det (1 - z T)` at `z₀ = lam⁻¹`: a right vector `r` and a left vector `l` of `T` with
the value `lam ≠ 0`, normalized by `l ⬝ᵥ r = 1`, and `1 - z₀ T + r l` invertible. -/
structure SimpleRoot (T : Matrix ι ι ℂ) (lam : ℂ) (r l : ι → ℂ) : Prop where
  right : T *ᵥ r = lam • r
  left : l ᵥ* T = lam • l
  dot_eq_one : l ⬝ᵥ r = 1
  ne_zero : lam ≠ 0
  isUnit : IsUnit (kernel T lam⁻¹ + Matrix.vecMulVec r l)

omit [Fintype ι] in
theorem kernel_eq (T : Matrix ι ι ℂ) (z : ℂ) : kernel T z = 1 - z • T := rfl

omit [Fintype ι] in
theorem kernel_apply (T : Matrix ι ι ℂ) (z : ℂ) (i j : ι) :
    kernel T z i j = (1 : Matrix ι ι ℂ) i j - z * T i j := by
  simp only [kernel_eq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]

omit [DecidableEq ι] in
/-- `(r l) x = (l ⬝ᵥ x) r`. -/
theorem vecMulVec_mulVec_eq (r l x : ι → ℂ) : Matrix.vecMulVec r l *ᵥ x = (l ⬝ᵥ x) • r := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

section Root

variable {T : Matrix ι ι ℂ} {lam : ℂ} {r l : ι → ℂ}

theorem Q_mul_Q (h : SimpleRoot T lam r l) :
    Matrix.vecMulVec r l * Matrix.vecMulVec r l = Matrix.vecMulVec r l := by
  rw [Matrix.vecMulVec_mul_vecMulVec, h.dot_eq_one, one_smul]

theorem T_mul_Q (h : SimpleRoot T lam r l) : T * Matrix.vecMulVec r l = lam • Matrix.vecMulVec r l := by
  rw [Matrix.mul_vecMulVec, h.right, Matrix.smul_vecMulVec]

theorem Q_mul_T (h : SimpleRoot T lam r l) : Matrix.vecMulVec r l * T = lam • Matrix.vecMulVec r l := by
  rw [Matrix.vecMulVec_mul, h.left, Matrix.vecMulVec_smul]

theorem kernel_mul_Q (h : SimpleRoot T lam r l) (z : ℂ) :
    kernel T z * Matrix.vecMulVec r l = (1 - z * lam) • Matrix.vecMulVec r l := by
  rw [kernel_eq, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, T_mul_Q h, smul_smul, sub_smul, one_smul]

theorem Q_mul_kernel (h : SimpleRoot T lam r l) (z : ℂ) :
    Matrix.vecMulVec r l * kernel T z = (1 - z * lam) • Matrix.vecMulVec r l := by
  rw [kernel_eq, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Q_mul_T h, smul_smul, sub_smul, one_smul]

/-- **Statement 1: the projector.** `Q = r l` is a projector, `T Q = Q T = lam Q`, and the kernel multiplies it
by `1 - z lam` on either side. -/
theorem proj (h : SimpleRoot T lam r l) :
    Matrix.vecMulVec r l * Matrix.vecMulVec r l = Matrix.vecMulVec r l ∧
      T * Matrix.vecMulVec r l = lam • Matrix.vecMulVec r l ∧
      Matrix.vecMulVec r l * T = lam • Matrix.vecMulVec r l ∧
      (∀ z : ℂ, kernel T z * Matrix.vecMulVec r l = (1 - z * lam) • Matrix.vecMulVec r l) ∧
      (∀ z : ℂ, Matrix.vecMulVec r l * kernel T z = (1 - z * lam) • Matrix.vecMulVec r l) :=
  ⟨Q_mul_Q h, T_mul_Q h, Q_mul_T h, kernel_mul_Q h, Q_mul_kernel h⟩

/-- `K(z₀) r = 0`. -/
theorem kernel_root_mulVec (h : SimpleRoot T lam r l) : kernel T lam⁻¹ *ᵥ r = 0 := by
  rw [kernel_eq, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, h.right, smul_smul,
    inv_mul_cancel₀ h.ne_zero, one_smul, sub_self]

/-- `l K(z₀) = 0`. -/
theorem vecMul_kernel_root (h : SimpleRoot T lam r l) : l ᵥ* kernel T lam⁻¹ = 0 := by
  rw [kernel_eq, Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_smul, h.left, smul_smul,
    inv_mul_cancel₀ h.ne_zero, one_smul, sub_self]

theorem r_ne_zero (h : SimpleRoot T lam r l) : r ≠ 0 := by
  intro hr
  have h1 := h.dot_eq_one
  rw [hr, dotProduct_zero] at h1
  exact zero_ne_one h1

/-- `(K(z₀) + Q) r = r`. -/
theorem N_mulVec_r (h : SimpleRoot T lam r l) :
    (kernel T lam⁻¹ + Matrix.vecMulVec r l) *ᵥ r = r := by
  rw [Matrix.add_mulVec, kernel_root_mulVec h, vecMulVec_mulVec_eq, h.dot_eq_one, one_smul, zero_add]

/-- `l (K(z₀) + Q) = l`. -/
theorem vecMul_N (h : SimpleRoot T lam r l) : l ᵥ* (kernel T lam⁻¹ + Matrix.vecMulVec r l) = l := by
  rw [Matrix.vecMul_add, vecMul_kernel_root h, Matrix.vecMul_vecMulVec, h.dot_eq_one, one_smul, zero_add]

theorem isUnit_det_N (h : SimpleRoot T lam r l) : IsUnit (kernel T lam⁻¹ + Matrix.vecMulVec r l).det :=
  (Matrix.isUnit_iff_isUnit_det _).1 h.isUnit

/-- `l (K(z₀) + Q)⁻¹ = l`. -/
theorem vecMul_N_inv (h : SimpleRoot T lam r l) :
    l ᵥ* (kernel T lam⁻¹ + Matrix.vecMulVec r l)⁻¹ = l := by
  have h1 : (l ᵥ* (kernel T lam⁻¹ + Matrix.vecMulVec r l)) ᵥ* (kernel T lam⁻¹ + Matrix.vecMulVec r l)⁻¹ =
      l ᵥ* (kernel T lam⁻¹ + Matrix.vecMulVec r l)⁻¹ := by
    rw [vecMul_N h]
  rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_det_N h), Matrix.vecMul_one] at h1
  exact h1.symm

/-- **Statement 2: the closed equation has one solution up to a factor.** `det K(z₀) = 0`, and
`K(z₀) x = 0` exactly when `x` is a multiple of `r`. -/
theorem kernel_ker (h : SimpleRoot T lam r l) :
    (kernel T lam⁻¹).det = 0 ∧ ∀ x : ι → ℂ, kernel T lam⁻¹ *ᵥ x = 0 ↔ ∃ c : ℂ, x = c • r := by
  refine ⟨Matrix.exists_mulVec_eq_zero_iff.1 ⟨r, r_ne_zero h, kernel_root_mulVec h⟩,
    fun x => ⟨fun hx => ⟨l ⬝ᵥ x, ?_⟩, ?_⟩⟩
  · apply Matrix.mulVec_injective_iff_isUnit.2 h.isUnit
    rw [Matrix.mulVec_smul, N_mulVec_r h, Matrix.add_mulVec, hx, zero_add, vecMulVec_mulVec_eq]
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, kernel_root_mulVec h, smul_zero]

/-- **Statement 3: the split of the inverse.** Away from the root (`z lam ≠ 1`, `K(z) + Q` invertible),
`K(z)` is invertible and `K(z)⁻¹ = (1 - z lam)⁻¹ Q + (K(z) + Q)⁻¹ (1 - Q)`. -/
theorem resolvent_split (h : SimpleRoot T lam r l) {z : ℂ} (hz : z * lam ≠ 1)
    (hN : IsUnit (kernel T z + Matrix.vecMulVec r l)) :
    IsUnit (kernel T z) ∧
      (kernel T z)⁻¹ = (1 - z * lam)⁻¹ • Matrix.vecMulVec r l +
        (kernel T z + Matrix.vecMulVec r l)⁻¹ * (1 - Matrix.vecMulVec r l) := by
  have hNd : IsUnit (kernel T z + Matrix.vecMulVec r l).det := (Matrix.isUnit_iff_isUnit_det _).1 hN
  have h1z : (1 - z * lam) ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  have hQQ := Q_mul_Q h
  have hKQ := kernel_mul_Q h z
  have hQK := Q_mul_kernel h z
  have hcomm : (kernel T z + Matrix.vecMulVec r l) * (1 - Matrix.vecMulVec r l) =
      (1 - Matrix.vecMulVec r l) * (kernel T z + Matrix.vecMulVec r l) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      hKQ, hQK, hQQ]
    abel
  have hcomm' : (kernel T z + Matrix.vecMulVec r l)⁻¹ * (1 - Matrix.vecMulVec r l) =
      (1 - Matrix.vecMulVec r l) * (kernel T z + Matrix.vecMulVec r l)⁻¹ := by
    calc (kernel T z + Matrix.vecMulVec r l)⁻¹ * (1 - Matrix.vecMulVec r l)
        = (kernel T z + Matrix.vecMulVec r l)⁻¹ *
            ((1 - Matrix.vecMulVec r l) * (kernel T z + Matrix.vecMulVec r l)) *
              (kernel T z + Matrix.vecMulVec r l)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hNd, Matrix.mul_one]
      _ = (kernel T z + Matrix.vecMulVec r l)⁻¹ *
            ((kernel T z + Matrix.vecMulVec r l) * (1 - Matrix.vecMulVec r l)) *
              (kernel T z + Matrix.vecMulVec r l)⁻¹ := by rw [hcomm]
      _ = (1 - Matrix.vecMulVec r l) * (kernel T z + Matrix.vecMulVec r l)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hNd, Matrix.one_mul]
  have hKN : kernel T z * (1 - Matrix.vecMulVec r l) =
      (kernel T z + Matrix.vecMulVec r l) * (1 - Matrix.vecMulVec r l) := by
    rw [Matrix.add_mul, Matrix.mul_sub (Matrix.vecMulVec r l), Matrix.mul_one, hQQ, sub_self, add_zero]
  have hright : kernel T z * ((1 - z * lam)⁻¹ • Matrix.vecMulVec r l +
      (kernel T z + Matrix.vecMulVec r l)⁻¹ * (1 - Matrix.vecMulVec r l)) = 1 := by
    rw [Matrix.mul_add, Matrix.mul_smul, hKQ, smul_smul, inv_mul_cancel₀ h1z, one_smul, hcomm',
      ← Matrix.mul_assoc, hKN, hcomm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hNd, Matrix.mul_one]
    abel
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse hright),
    Matrix.inv_eq_right_inv hright⟩

/-! ## The residue -/

/-- `l ⬝ᵥ (-T) r = -lam`: the derivative of the kernel in `z`, between the two vectors. -/
theorem dot_neg_T (h : SimpleRoot T lam r l) : l ⬝ᵥ ((-T) *ᵥ r) = -lam := by
  rw [Matrix.neg_mulVec, dotProduct_neg, h.right, dotProduct_smul, h.dot_eq_one, smul_eq_mul, mul_one]

omit [Fintype ι] in
theorem continuous_kernel_add (T Q : Matrix ι ι ℂ) : Continuous fun z : ℂ => kernel T z + Q := by
  show Continuous fun z : ℂ => (1 - z • T) + Q
  fun_prop

/-- The inverse of `K(z) + Q` is continuous at the root. -/
theorem continuousAt_inv_N (h : SimpleRoot T lam r l) :
    ContinuousAt (fun z : ℂ => (kernel T z + Matrix.vecMulVec r l)⁻¹) lam⁻¹ := by
  have h1 : ContinuousAt Ring.inverse (kernel T lam⁻¹ + Matrix.vecMulVec r l).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (isUnit_det_N h).ne_zero
  exact ContinuousAt.comp (x := lam⁻¹) (g := Inv.inv)
    (f := fun z : ℂ => kernel T z + Matrix.vecMulVec r l) (continuousAt_matrix_inv _ h1)
    (continuous_kernel_add T _).continuousAt

/-- Near the root `K(z) + Q` stays invertible. -/
theorem eventually_isUnit_N (h : SimpleRoot T lam r l) :
    ∀ᶠ z in 𝓝 lam⁻¹, IsUnit (kernel T z + Matrix.vecMulVec r l) := by
  filter_upwards [((continuous_kernel_add T (Matrix.vecMulVec r l)).matrix_det.continuousAt).eventually_ne
    (isUnit_det_N h).ne_zero] with z hz
  exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hz)

theorem mul_ne_one_of_ne {z : ℂ} (hz : z ≠ lam⁻¹) : z * lam ≠ 1 := fun h1 =>
  hz (eq_inv_of_mul_eq_one_left h1)

/-- `1 - z lam = (z - z₀) (-lam)`. -/
theorem one_sub_mul_eq (h : SimpleRoot T lam r l) (z : ℂ) : 1 - z * lam = (z - lam⁻¹) * (-lam) := by
  have hinv : lam⁻¹ * lam = 1 := inv_mul_cancel₀ h.ne_zero
  linear_combination (-1 : ℂ) * hinv

/-- **Statement 4: the residue.** `(z - z₀) K(z)⁻¹ → (l ⬝ᵥ (-T) r)⁻¹ Q` as `z → z₀`, `z ≠ z₀`, and
`l ⬝ᵥ (-T) r = -lam`. -/
theorem tendsto_residue (h : SimpleRoot T lam r l) :
    Tendsto (fun z => (z - lam⁻¹) • (kernel T z)⁻¹) (𝓝[≠] lam⁻¹)
        (𝓝 ((l ⬝ᵥ ((-T) *ᵥ r))⁻¹ • Matrix.vecMulVec r l)) ∧
      l ⬝ᵥ ((-T) *ᵥ r) = -lam := by
  refine ⟨?_, dot_neg_T h⟩
  rw [dot_neg_T h]
  have hg : ContinuousAt (fun z : ℂ => (-lam)⁻¹ • Matrix.vecMulVec r l +
      (z - lam⁻¹) • ((kernel T z + Matrix.vecMulVec r l)⁻¹ * (1 - Matrix.vecMulVec r l))) lam⁻¹ :=
    continuousAt_const.add ((continuousAt_id.sub continuousAt_const).smul
      ((continuousAt_inv_N h).mul continuousAt_const))
  have hlim : Tendsto (fun z : ℂ => (-lam)⁻¹ • Matrix.vecMulVec r l +
      (z - lam⁻¹) • ((kernel T z + Matrix.vecMulVec r l)⁻¹ * (1 - Matrix.vecMulVec r l))) (𝓝[≠] lam⁻¹)
      (𝓝 ((-lam)⁻¹ • Matrix.vecMulVec r l)) := by
    have h2 := hg.tendsto
    simp only [sub_self, zero_smul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [(eventually_isUnit_N h).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hN hz
  have hzne : z ≠ lam⁻¹ := hz
  have hz' : z * lam ≠ 1 := mul_ne_one_of_ne hzne
  have hzl : z - lam⁻¹ ≠ 0 := sub_ne_zero.2 hzne
  rw [(resolvent_split h hz' hN).2, smul_add, smul_smul, one_sub_mul_eq h z, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ hzl, one_mul]

/-- **Statement 5: the sourced response over the closed response.** For a mark `D` and a reading `jB` with
`jB ⬝ᵥ r ≠ 0`, the response to a marked step `z T D` over the response of the closed end tends to
`l ⬝ᵥ D r`, whatever the reading. -/
theorem sourced_ratio (h : SimpleRoot T lam r l) (D : Matrix ι ι ℂ) (jB : ι → ℂ) (hjB : jB ⬝ᵥ r ≠ 0) :
    Tendsto (fun z => (jB ⬝ᵥ ((kernel T z)⁻¹ *ᵥ ((z • (T * D)) *ᵥ r))) / (jB ⬝ᵥ ((kernel T z)⁻¹ *ᵥ r)))
      (𝓝[≠] lam⁻¹) (𝓝 (l ⬝ᵥ (D *ᵥ r))) := by
  have hG : Continuous fun p : ℂ × Matrix ι ι ℂ => p.1 * lam * (l ⬝ᵥ (D *ᵥ r)) +
      (1 - p.1 * lam) * (jB ⬝ᵥ ((p.2 * (1 - Matrix.vecMulVec r l)) *ᵥ ((p.1 • (T * D)) *ᵥ r))) / (jB ⬝ᵥ r) := by
    fun_prop
  have hpair : ContinuousAt (fun z : ℂ => (z, (kernel T z + Matrix.vecMulVec r l)⁻¹)) lam⁻¹ :=
    continuousAt_id.prodMk (continuousAt_inv_N h)
  have hg := ContinuousAt.comp (x := lam⁻¹)
    (g := fun p : ℂ × Matrix ι ι ℂ => p.1 * lam * (l ⬝ᵥ (D *ᵥ r)) +
      (1 - p.1 * lam) * (jB ⬝ᵥ ((p.2 * (1 - Matrix.vecMulVec r l)) *ᵥ ((p.1 • (T * D)) *ᵥ r))) / (jB ⬝ᵥ r))
    (f := fun z : ℂ => (z, (kernel T z + Matrix.vecMulVec r l)⁻¹)) hG.continuousAt hpair
  have hlim : Tendsto (fun z : ℂ => z * lam * (l ⬝ᵥ (D *ᵥ r)) +
      (1 - z * lam) * (jB ⬝ᵥ (((kernel T z + Matrix.vecMulVec r l)⁻¹ * (1 - Matrix.vecMulVec r l)) *ᵥ
        ((z • (T * D)) *ᵥ r))) / (jB ⬝ᵥ r)) (𝓝[≠] lam⁻¹) (𝓝 (l ⬝ᵥ (D *ᵥ r))) := by
    have h2 := hg.tendsto
    simp only [Function.comp_def, inv_mul_cancel₀ h.ne_zero, sub_self, zero_mul, zero_div, add_zero,
      one_mul] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [(eventually_isUnit_N h).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hN hz
  have hzne : z ≠ lam⁻¹ := hz
  have hz' : z * lam ≠ 1 := mul_ne_one_of_ne hzne
  have h1z : (1 - z * lam) ≠ 0 := sub_ne_zero.2 (Ne.symm hz')
  have hRr : ((kernel T z + Matrix.vecMulVec r l)⁻¹ * (1 - Matrix.vecMulVec r l)) *ᵥ r = 0 := by
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, vecMulVec_mulVec_eq, h.dot_eq_one,
      one_smul, sub_self, Matrix.mulVec_zero]
  have hlv : l ⬝ᵥ ((z • (T * D)) *ᵥ r) = z * lam * (l ⬝ᵥ (D *ᵥ r)) := by
    rw [Matrix.smul_mulVec z (T * D) r, ← Matrix.mulVec_mulVec r T D, dotProduct_smul,
      Matrix.dotProduct_mulVec l T (D *ᵥ r), h.left, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  have hden : jB ⬝ᵥ ((kernel T z)⁻¹ *ᵥ r) = (1 - z * lam)⁻¹ * (jB ⬝ᵥ r) := by
    rw [(resolvent_split h hz' hN).2, Matrix.add_mulVec, hRr, add_zero,
      Matrix.smul_mulVec (1 - z * lam)⁻¹ (Matrix.vecMulVec r l) r, vecMulVec_mulVec_eq r l r,
      h.dot_eq_one, one_smul, dotProduct_smul, smul_eq_mul]
  have hnum : jB ⬝ᵥ ((kernel T z)⁻¹ *ᵥ ((z • (T * D)) *ᵥ r)) =
      (1 - z * lam)⁻¹ * (z * lam * (l ⬝ᵥ (D *ᵥ r))) * (jB ⬝ᵥ r) +
        jB ⬝ᵥ (((kernel T z + Matrix.vecMulVec r l)⁻¹ * (1 - Matrix.vecMulVec r l)) *ᵥ ((z • (T * D)) *ᵥ r)) := by
    rw [(resolvent_split h hz' hN).2,
      Matrix.add_mulVec ((1 - z * lam)⁻¹ • Matrix.vecMulVec r l)
        ((kernel T z + Matrix.vecMulVec r l)⁻¹ * (1 - Matrix.vecMulVec r l)) ((z • (T * D)) *ᵥ r),
      Matrix.smul_mulVec (1 - z * lam)⁻¹ (Matrix.vecMulVec r l) ((z • (T * D)) *ᵥ r),
      vecMulVec_mulVec_eq r l ((z • (T * D)) *ᵥ r), hlv, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    ring
  rw [hnum, hden]
  field_simp

end Root

/-! ## The derivative of the determinant at a simple root -/

/-- `det (1 - x y) = 1 - y ⬝ᵥ x`. -/
theorem det_one_sub_vecMulVec (x y : ι → ℂ) : (1 - Matrix.vecMulVec x y).det = 1 - y ⬝ᵥ x := by
  have e : (1 : Matrix ι ι ℂ) - Matrix.vecMulVec x y =
      1 + Matrix.replicateCol Unit (-x) * Matrix.replicateRow Unit y := by
    rw [← Matrix.vecMulVec_eq Unit, Matrix.neg_vecMulVec, sub_eq_add_neg]
  rw [e, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_neg, sub_eq_add_neg]

/-- **The matrix determinant lemma** in the form used here: if `M + r l` is invertible and `l ⬝ᵥ r = 1`, then
`det M = det (M + r l) (l ⬝ᵥ (M + r l)⁻¹ M r)`. -/
theorem det_eq_det_add_mul (r l : ι → ℂ) (hlr : l ⬝ᵥ r = 1) (M : Matrix ι ι ℂ)
    (hN : IsUnit (M + Matrix.vecMulVec r l).det) :
    M.det = (M + Matrix.vecMulVec r l).det *
      (l ⬝ᵥ ((M + Matrix.vecMulVec r l)⁻¹ *ᵥ (M *ᵥ r))) := by
  have hM : M = (M + Matrix.vecMulVec r l) *
      (1 - Matrix.vecMulVec ((M + Matrix.vecMulVec r l)⁻¹ *ᵥ r) l) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_vecMulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hN, Matrix.one_mulVec, add_sub_cancel_right]
  have hMr : M *ᵥ r = (M + Matrix.vecMulVec r l) *ᵥ r - r := by
    rw [Matrix.add_mulVec, vecMulVec_mulVec_eq, hlr, one_smul, add_sub_cancel_right]
  have hx : (M + Matrix.vecMulVec r l)⁻¹ *ᵥ (M *ᵥ r) = r - (M + Matrix.vecMulVec r l)⁻¹ *ᵥ r := by
    rw [hMr, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hN, Matrix.one_mulVec]
  conv_lhs => rw [hM]
  rw [Matrix.det_mul, det_one_sub_vecMulVec, hx, dotProduct_sub, hlr]

section Derivative

variable {T : Matrix ι ι ℂ} {lam : ℂ} {r l : ι → ℂ}

/-- **The derivative of the determinant at a simple root.** For a family of matrices `M(t)` with
`M(s) = K(z₀)` whose entries have the derivatives `E` at `s`,
`d/dt det M(t) = det (K(z₀) + Q) (l ⬝ᵥ E r)` at `s`. -/
theorem hasDerivAt_det (h : SimpleRoot T lam r l) (M : ℂ → Matrix ι ι ℂ) (E : Matrix ι ι ℂ) (s : ℂ)
    (hMs : M s = kernel T lam⁻¹) (hM : ∀ i j, HasDerivAt (fun t => M t i j) (E i j) s) :
    HasDerivAt (fun t => (M t).det)
      ((kernel T lam⁻¹ + Matrix.vecMulVec r l).det * (l ⬝ᵥ (E *ᵥ r))) s := by
  have hMc : ContinuousAt M s :=
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (hM i j).continuousAt
  have hNc : ContinuousAt (fun t => M t + Matrix.vecMulVec r l) s := hMc.add continuousAt_const
  have hN0 : IsUnit (M s + Matrix.vecMulVec r l).det := by
    rw [hMs]
    exact isUnit_det_N h
  have hdetc : ContinuousAt (fun t => (M t + Matrix.vecMulVec r l).det) s :=
    ContinuousAt.comp (x := s) (g := fun A : Matrix ι ι ℂ => A.det)
      (f := fun t => M t + Matrix.vecMulVec r l) (continuous_id.matrix_det).continuousAt hNc
  have hNev : ∀ᶠ t in 𝓝 s, IsUnit (M t + Matrix.vecMulVec r l).det := by
    filter_upwards [hdetc.eventually_ne hN0.ne_zero] with t ht
    exact isUnit_iff_ne_zero.2 ht
  have hinv : ContinuousAt (fun t => (M t + Matrix.vecMulVec r l)⁻¹) s := by
    have h1 : ContinuousAt Ring.inverse (M s + Matrix.vecMulVec r l).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hN0.ne_zero
    exact ContinuousAt.comp (x := s) (g := Inv.inv) (f := fun t => M t + Matrix.vecMulVec r l)
      (continuousAt_matrix_inv _ h1) hNc
  have hslopeM : Tendsto (fun t => (t - s)⁻¹ • (M t - M s)) (𝓝[≠] s) (𝓝 E) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    refine (hasDerivAt_iff_tendsto_slope.1 (hM i j)).congr fun t => ?_
    simp only [slope_def_module, Matrix.smul_apply, Matrix.sub_apply]
  have hΦ : Continuous fun p : Matrix ι ι ℂ × Matrix ι ι ℂ × Matrix ι ι ℂ =>
      p.1.det * (l ⬝ᵥ (p.2.1 *ᵥ (p.2.2 *ᵥ r))) :=
    continuous_fst.matrix_det.mul (continuous_const.dotProduct
      (continuous_snd.fst.matrix_mulVec (continuous_snd.snd.matrix_mulVec continuous_const)))
  have hN1 : Tendsto (fun t => M t + Matrix.vecMulVec r l) (𝓝[≠] s)
      (𝓝 (M s + Matrix.vecMulVec r l)) := hNc.tendsto.mono_left nhdsWithin_le_nhds
  have hN2 : Tendsto (fun t => (M t + Matrix.vecMulVec r l)⁻¹) (𝓝[≠] s)
      (𝓝 (M s + Matrix.vecMulVec r l)⁻¹) := hinv.tendsto.mono_left nhdsWithin_le_nhds
  have hpair : Tendsto (fun t => (M t + Matrix.vecMulVec r l,
      (M t + Matrix.vecMulVec r l)⁻¹, (t - s)⁻¹ • (M t - M s))) (𝓝[≠] s)
      (𝓝 (M s + Matrix.vecMulVec r l, (M s + Matrix.vecMulVec r l)⁻¹, E)) :=
    hN1.prodMk_nhds (hN2.prodMk_nhds hslopeM)
  have key : Tendsto (fun t => (M t + Matrix.vecMulVec r l).det *
      (l ⬝ᵥ ((M t + Matrix.vecMulVec r l)⁻¹ *ᵥ (((t - s)⁻¹ • (M t - M s)) *ᵥ r))))
      (𝓝[≠] s) (𝓝 ((M s + Matrix.vecMulVec r l).det *
        (l ⬝ᵥ ((M s + Matrix.vecMulVec r l)⁻¹ *ᵥ (E *ᵥ r))))) :=
    Filter.Tendsto.comp (f := fun t => (M t + Matrix.vecMulVec r l,
      (M t + Matrix.vecMulVec r l)⁻¹, (t - s)⁻¹ • (M t - M s)))
      (hΦ.tendsto (M s + Matrix.vecMulVec r l, (M s + Matrix.vecMulVec r l)⁻¹, E)) hpair
  have htarget : (M s + Matrix.vecMulVec r l).det *
      (l ⬝ᵥ ((M s + Matrix.vecMulVec r l)⁻¹ *ᵥ (E *ᵥ r))) =
      (kernel T lam⁻¹ + Matrix.vecMulVec r l).det * (l ⬝ᵥ (E *ᵥ r)) := by
    rw [hMs, Matrix.dotProduct_mulVec, vecMul_N_inv h]
  rw [htarget] at key
  rw [hasDerivAt_iff_tendsto_slope]
  refine key.congr' ?_
  have hdet0 : (M s).det = 0 := by
    rw [hMs]
    exact (kernel_ker h).1
  have hMsr : M s *ᵥ r = 0 := by
    rw [hMs]
    exact kernel_root_mulVec h
  filter_upwards [hNev.filter_mono nhdsWithin_le_nhds] with t ht
  simp only [slope_def_module]
  rw [hdet0, sub_zero, det_eq_det_add_mul r l h.dot_eq_one (M t) ht]
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, hMsr, sub_zero, Matrix.mulVec_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  ring

end Derivative

/-! ## The motion of the root -/

/-- The determinant of the kernel of a family of matrices `T(μ)`: `det (1 - z T(μ))`. -/
noncomputable def detFamily (Tf : ℂ → Matrix ι ι ℂ) (μ z : ℂ) : ℂ := (kernel (Tf μ) z).det

/-- The derivative of `detFamily` in the mark `μ`, a linear map of `ℂ`. -/
noncomputable def derivMark (Tf : ℂ → Matrix ι ι ℂ) (μ z : ℂ) : ℂ →L[ℂ] ℂ :=
  (fderiv ℂ (fun p : ℂ × ℂ => detFamily Tf p.1 p.2) (μ, z)).comp (ContinuousLinearMap.inl ℂ ℂ ℂ)

/-- The derivative of `detFamily` in the count `z`, a linear map of `ℂ`. -/
noncomputable def derivCount (Tf : ℂ → Matrix ι ι ℂ) (μ z : ℂ) : ℂ →L[ℂ] ℂ :=
  (fderiv ℂ (fun p : ℂ × ℂ => detFamily Tf p.1 p.2) (μ, z)).comp (ContinuousLinearMap.inr ℂ ℂ ℂ)

/-- `det (1 - z T(μ))` is continuously differentiable in `(μ, z)` when the entries of `T(μ)` are: the Leibniz
formula is a sum of products of entries. -/
theorem contDiff_detFamily (Tf : ℂ → Matrix ι ι ℂ) (hsmooth : ∀ i j, ContDiff ℂ 1 fun μ => Tf μ i j) :
    ContDiff ℂ 1 fun p : ℂ × ℂ => detFamily Tf p.1 p.2 := by
  have hent : ∀ i j, ContDiff ℂ 1 fun p : ℂ × ℂ => kernel (Tf p.1) p.2 i j := by
    intro i j
    have e : (fun p : ℂ × ℂ => kernel (Tf p.1) p.2 i j) =
        fun p : ℂ × ℂ => (1 : Matrix ι ι ℂ) i j - p.2 * Tf p.1 i j :=
      funext fun p => kernel_apply _ _ _ _
    rw [e]
    exact contDiff_const.sub (contDiff_snd.mul ((hsmooth i j).comp contDiff_fst))
  unfold detFamily
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hent (σ i) i)

omit [Fintype ι] in
/-- The entries of `1 - z T` in `z`. -/
theorem hasDerivAt_kernel_count (A : Matrix ι ι ℂ) (i j : ι) (x : ℂ) :
    HasDerivAt (fun t => kernel A t i j) (-(A i j)) x := by
  have e : (fun t => kernel A t i j) = fun t => (1 : Matrix ι ι ℂ) i j - t * A i j :=
    funext fun t => kernel_apply _ _ _ _
  rw [e]
  exact (((hasDerivAt_id' x).mul_const (A i j)).const_sub _).congr_deriv (by rw [one_mul])

omit [Fintype ι] in
/-- The entries of `1 - z T(t)` in `t`. -/
theorem hasDerivAt_kernel_entry (Tf : ℂ → Matrix ι ι ℂ) (z : ℂ) (i j : ι) {d x : ℂ}
    (hd : HasDerivAt (fun t => Tf t i j) d x) :
    HasDerivAt (fun t => kernel (Tf t) z i j) (-(z * d)) x := by
  have e : (fun t => kernel (Tf t) z i j) = fun t => (1 : Matrix ι ι ℂ) i j - z * Tf t i j :=
    funext fun t => kernel_apply _ _ _ _
  rw [e]
  exact (hd.const_mul z).const_sub _

/-- A linear map of `ℂ` with `f 1 ≠ 0` is invertible, with the inverse `(f 1)⁻¹`. -/
theorem inverse_of_apply_one {f : ℂ →L[ℂ] ℂ} (hf : f 1 ≠ 0) :
    f.IsInvertible ∧ f.inverse = (f 1)⁻¹ • ContinuousLinearMap.id ℂ ℂ := by
  have h1 : f ∘L ((f 1)⁻¹ • ContinuousLinearMap.id ℂ ℂ) = ContinuousLinearMap.id ℂ ℂ := by
    apply ContinuousLinearMap.ext_ring
    rw [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      map_smul, smul_eq_mul, inv_mul_cancel₀ hf]
  have h2 : ((f 1)⁻¹ • ContinuousLinearMap.id ℂ ℂ) ∘L f = ContinuousLinearMap.id ℂ ℂ := by
    apply ContinuousLinearMap.ext_ring
    rw [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, inv_mul_cancel₀ hf]
  exact ⟨ContinuousLinearMap.IsInvertible.of_inverse h1 h2, ContinuousLinearMap.inverse_eq h1 h2⟩

/-- `(d a)⁻¹ (d b) = b / a` for `d ≠ 0`. -/
theorem inv_mul_cancel_common {d a b : ℂ} (hd : d ≠ 0) : (d * a)⁻¹ * (d * b) = b / a := by
  rw [mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hd, one_mul, div_eq_inv_mul]

section Motion

variable {T : Matrix ι ι ℂ} {lam : ℂ} {r l : ι → ℂ}

/-- **The motion of the root under a family `T(μ)`** (the implicit function theorem). For a family with
continuously differentiable entries, `T(0) = T` and the derivative `D` at `0`: there is `zs` with
`zs 0 = z₀`, the derivative `-(l ⬝ᵥ K_μ r)/(l ⬝ᵥ K_z r)` at `0` (`K_z = -T`, `K_μ = -(z₀ D)`), a root of
`det (1 - zs(μ) T(μ))` for `μ` near `0`, and near `(0, z₀)` the only root. -/
theorem root_of_family (h : SimpleRoot T lam r l) (Tf : ℂ → Matrix ι ι ℂ) (D : Matrix ι ι ℂ)
    (hT0 : Tf 0 = T) (hsmooth : ∀ i j, ContDiff ℂ 1 fun μ => Tf μ i j)
    (hD : ∀ i j, HasDerivAt (fun μ => Tf μ i j) (D i j) 0) :
    ∃ zs : ℂ → ℂ, zs 0 = lam⁻¹ ∧
      HasDerivAt zs (-(l ⬝ᵥ ((-(lam⁻¹ • D)) *ᵥ r)) / (l ⬝ᵥ ((-T) *ᵥ r))) 0 ∧
      (∀ᶠ μ in 𝓝 (0 : ℂ), (kernel (Tf μ) (zs μ)).det = 0) ∧
      (∀ᶠ p in 𝓝 ((0 : ℂ), lam⁻¹), (kernel (Tf p.1) p.2).det = 0 ↔ p.2 = zs p.1) := by
  subst hT0
  have hF := contDiff_detFamily Tf hsmooth
  have hdiff : Differentiable ℂ fun p : ℂ × ℂ => detFamily Tf p.1 p.2 := hF.differentiable (by norm_num)
  have df₁ : ∀ᶠ v in 𝓝 ((0 : ℂ), lam⁻¹), HasFDerivAt (detFamily Tf · v.2) (derivMark Tf v.1 v.2) v.1 := by
    refine Eventually.of_forall fun v => ?_
    have h1 : HasFDerivAt ((fun p : ℂ × ℂ => detFamily Tf p.1 p.2) ∘ fun μ : ℂ => (μ, v.2))
        ((fderiv ℂ (fun p : ℂ × ℂ => detFamily Tf p.1 p.2) (v.1, v.2)).comp
          (ContinuousLinearMap.inl ℂ ℂ ℂ)) v.1 :=
      HasFDerivAt.comp (g := fun p : ℂ × ℂ => detFamily Tf p.1 p.2) (f := fun μ : ℂ => (μ, v.2)) v.1
        (hdiff (v.1, v.2)).hasFDerivAt (hasFDerivAt_prodMk_left v.1 v.2)
    exact h1
  have df₂ : ∀ᶠ v in 𝓝 ((0 : ℂ), lam⁻¹), HasFDerivAt (detFamily Tf v.1 ·) (derivCount Tf v.1 v.2) v.2 := by
    refine Eventually.of_forall fun v => ?_
    have h1 : HasFDerivAt ((fun p : ℂ × ℂ => detFamily Tf p.1 p.2) ∘ fun z : ℂ => (v.1, z))
        ((fderiv ℂ (fun p : ℂ × ℂ => detFamily Tf p.1 p.2) (v.1, v.2)).comp
          (ContinuousLinearMap.inr ℂ ℂ ℂ)) v.2 :=
      HasFDerivAt.comp (g := fun p : ℂ × ℂ => detFamily Tf p.1 p.2) (f := fun z : ℂ => (v.1, z)) v.2
        (hdiff (v.1, v.2)).hasFDerivAt (hasFDerivAt_prodMk_right v.1 v.2)
    exact h1
  have cf₁ : ContinuousAt ↿(derivMark Tf) ((0 : ℂ), lam⁻¹) := by
    have hc : Continuous fun p : ℂ × ℂ =>
        (fderiv ℂ (fun q : ℂ × ℂ => detFamily Tf q.1 q.2) p).comp (ContinuousLinearMap.inl ℂ ℂ ℂ) :=
      (hF.continuous_fderiv (by simp)).clm_comp continuous_const
    exact hc.continuousAt
  have cf₂ : ContinuousAt ↿(derivCount Tf) ((0 : ℂ), lam⁻¹) := by
    have hc : Continuous fun p : ℂ × ℂ =>
        (fderiv ℂ (fun q : ℂ × ℂ => detFamily Tf q.1 q.2) p).comp (ContinuousLinearMap.inr ℂ ℂ ℂ) :=
      (hF.continuous_fderiv (by simp)).clm_comp continuous_const
    exact hc.continuousAt
  -- the two partial derivatives at the root
  have hz : HasDerivAt (detFamily Tf 0 ·)
      ((kernel (Tf 0) lam⁻¹ + Matrix.vecMulVec r l).det * (l ⬝ᵥ ((-(Tf 0)) *ᵥ r))) lam⁻¹ :=
    hasDerivAt_det h (kernel (Tf 0)) (-(Tf 0)) lam⁻¹ rfl fun i j =>
      hasDerivAt_kernel_count (Tf 0) i j lam⁻¹
  have hmu : HasDerivAt (detFamily Tf · lam⁻¹)
      ((kernel (Tf 0) lam⁻¹ + Matrix.vecMulVec r l).det * (l ⬝ᵥ ((-(lam⁻¹ • D)) *ᵥ r))) 0 :=
    hasDerivAt_det h (fun μ => kernel (Tf μ) lam⁻¹) (-(lam⁻¹ • D)) 0 rfl fun i j =>
      hasDerivAt_kernel_entry Tf lam⁻¹ i j (hD i j)
  have hc₂ : derivCount Tf 0 lam⁻¹ 1 =
      (kernel (Tf 0) lam⁻¹ + Matrix.vecMulVec r l).det * (l ⬝ᵥ ((-(Tf 0)) *ᵥ r)) :=
    (df₂.self_of_nhds.hasDerivAt).unique hz
  have hc₁ : derivMark Tf 0 lam⁻¹ 1 =
      (kernel (Tf 0) lam⁻¹ + Matrix.vecMulVec r l).det * (l ⬝ᵥ ((-(lam⁻¹ • D)) *ᵥ r)) :=
    (df₁.self_of_nhds.hasDerivAt).unique hmu
  have hd : (kernel (Tf 0) lam⁻¹ + Matrix.vecMulVec r l).det ≠ 0 := (isUnit_det_N h).ne_zero
  have hc₂ne : derivCount Tf 0 lam⁻¹ 1 ≠ 0 := by
    rw [hc₂, dot_neg_T h]
    exact mul_ne_zero hd (neg_ne_zero.2 h.ne_zero)
  obtain ⟨if₂u, hinv⟩ := inverse_of_apply_one hc₂ne
  have hroot := eventually_apply_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u
  have hiff := eventually_apply_eq_iff_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u
  have hderiv := (hasStrictFDerivAt_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u).hasFDerivAt.hasDerivAt
  have h0 : detFamily Tf 0 lam⁻¹ = 0 := (kernel_ker h).1
  refine ⟨implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u, hiff.self_of_nhds.1 rfl, ?_, ?_, ?_⟩
  · refine hderiv.congr_deriv ?_
    try dsimp only
    rw [hinv]
    simp only [neg_apply, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [hc₁, hc₂, inv_mul_cancel_common hd, neg_div]
  · filter_upwards [hroot] with μ hμ
    exact hμ.trans h0
  · filter_upwards [hiff] with p hp
    exact ⟨fun H => (hp.1 (H.trans h0.symm)).symm, fun H => (hp.2 H.symm).trans h0⟩

omit [Fintype ι] [DecidableEq ι] in
theorem affine_apply (T D : Matrix ι ι ℂ) (i j : ι) :
    (fun μ : ℂ => (T + μ • D) i j) = fun μ => T i j + μ * D i j :=
  funext fun μ => by simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem affine_smooth (T D : Matrix ι ι ℂ) (i j : ι) : ContDiff ℂ 1 fun μ : ℂ => (T + μ • D) i j := by
  rw [affine_apply]
  exact contDiff_const.add (contDiff_id.mul contDiff_const)

omit [Fintype ι] [DecidableEq ι] in
theorem affine_deriv (T D : Matrix ι ι ℂ) (i j : ι) :
    HasDerivAt (fun μ : ℂ => (T + μ • D) i j) (D i j) 0 := by
  rw [affine_apply]
  exact (((hasDerivAt_id' 0).mul_const (D i j)).const_add (T i j)).congr_deriv (one_mul _)

/-- `-(l ⬝ᵥ K_μ r)/(l ⬝ᵥ K_z r) = -z₀² (l ⬝ᵥ D r)`. -/
theorem shift_value (h : SimpleRoot T lam r l) (D : Matrix ι ι ℂ) :
    -(l ⬝ᵥ ((-(lam⁻¹ • D)) *ᵥ r)) / (l ⬝ᵥ ((-T) *ᵥ r)) = -(lam⁻¹ ^ 2) * (l ⬝ᵥ (D *ᵥ r)) := by
  rw [dot_neg_T h, Matrix.neg_mulVec, Matrix.smul_mulVec, dotProduct_neg, dotProduct_smul, smul_eq_mul,
    neg_neg, div_neg, div_eq_mul_inv]
  ring

/-- **Statement 6: the motion of the root under a mark.** For every `D` there is `zs` with `zs 0 = z₀`,
`zs'(0) = -z₀² (l ⬝ᵥ D r)`, `det (1 - zs(μ)(T + μ D)) = 0` for `μ` near `0`, and near `(0, z₀)` the only
root. -/
theorem root_shift (h : SimpleRoot T lam r l) (D : Matrix ι ι ℂ) :
    ∃ zs : ℂ → ℂ, zs 0 = lam⁻¹ ∧ HasDerivAt zs (-(lam⁻¹ ^ 2) * (l ⬝ᵥ (D *ᵥ r))) 0 ∧
      (∀ᶠ μ in 𝓝 (0 : ℂ), (kernel (T + μ • D) (zs μ)).det = 0) ∧
      (∀ᶠ p in 𝓝 ((0 : ℂ), lam⁻¹), (kernel (T + p.1 • D) p.2).det = 0 ↔ p.2 = zs p.1) := by
  obtain ⟨zs, h0, hd, hr, hi⟩ := root_of_family h (fun μ => T + μ • D) D (by simp)
    (affine_smooth T D) (affine_deriv T D)
  exact ⟨zs, h0, hd.congr_deriv (shift_value h D), hr, hi⟩

/-- **Statement 7: one denominator.** `K_z = -T` and `K_μ = -(z₀ D)` are the derivatives of
`1 - z (T + μ D)` in `z` and in `μ` at `(0, z₀)`; the residue of the inverse at the root is
`(l ⬝ᵥ K_z r)⁻¹ Q`, and the root moves with the derivative `-(l ⬝ᵥ K_μ r)/(l ⬝ᵥ K_z r)`: the same denominator. -/
theorem one_denominator (h : SimpleRoot T lam r l) (D : Matrix ι ι ℂ) :
    (∀ i j, HasDerivAt (fun z : ℂ => kernel (T + (0 : ℂ) • D) z i j) ((-T) i j) lam⁻¹) ∧
      (∀ i j, HasDerivAt (fun μ : ℂ => kernel (T + μ • D) lam⁻¹ i j) ((-(lam⁻¹ • D)) i j) 0) ∧
      Tendsto (fun z => (z - lam⁻¹) • (kernel T z)⁻¹) (𝓝[≠] lam⁻¹)
        (𝓝 ((l ⬝ᵥ ((-T) *ᵥ r))⁻¹ • Matrix.vecMulVec r l)) ∧
      ∃ zs : ℂ → ℂ, zs 0 = lam⁻¹ ∧
        HasDerivAt zs (-(l ⬝ᵥ ((-(lam⁻¹ • D)) *ᵥ r)) / (l ⬝ᵥ ((-T) *ᵥ r))) 0 ∧
        (∀ᶠ μ in 𝓝 (0 : ℂ), (kernel (T + μ • D) (zs μ)).det = 0) ∧
        (∀ᶠ p in 𝓝 ((0 : ℂ), lam⁻¹), (kernel (T + p.1 • D) p.2).det = 0 ↔ p.2 = zs p.1) := by
  refine ⟨fun i j => ?_, fun i j => ?_, (tendsto_residue h).1,
    root_of_family h (fun μ => T + μ • D) D (by simp) (affine_smooth T D) (affine_deriv T D)⟩
  · rw [zero_smul, add_zero]
    exact hasDerivAt_kernel_count T i j lam⁻¹
  · exact hasDerivAt_kernel_entry (fun μ => T + μ • D) lam⁻¹ i j (affine_deriv T D i j)

end Motion

/-! ## The control of the split at the root -/

/-- The example: `T = diag(1, 0)`, `r = l = (1, 0)`, `lam = 1`. -/
theorem simpleRoot_example :
    SimpleRoot (Matrix.diagonal ![(1 : ℂ), 0]) 1 ![1, 0] ![1, 0] where
  right := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec_diagonal]
  left := by
    ext i
    fin_cases i <;> simp [Matrix.vecMul_diagonal]
  dot_eq_one := by simp [dotProduct, Fin.sum_univ_two]
  ne_zero := one_ne_zero
  isUnit := by
    have e : kernel (Matrix.diagonal ![(1 : ℂ), 0]) (1 : ℂ)⁻¹ + Matrix.vecMulVec ![1, 0] ![1, 0] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [kernel_eq, Matrix.vecMulVec_apply, Matrix.one_apply]
    rw [e]
    exact isUnit_one

/-- **Control of statement 3: at the root the split is not the inverse.** For `T = diag(1, 0)`,
`r = l = (1, 0)`, `lam = 1`: the inverse of the singular `K(1)` is `0` (the convention of the inverse), while
the right side `(1 - 1)⁻¹ Q + (K(1) + Q)⁻¹ (1 - Q)` is `diag(0, 1)`. -/
theorem resolvent_split_at_root :
    ∃ (T : Matrix (Fin 2) (Fin 2) ℂ) (lam : ℂ) (r l : Fin 2 → ℂ), SimpleRoot T lam r l ∧
      (kernel T lam⁻¹)⁻¹ ≠ (1 - lam⁻¹ * lam)⁻¹ • Matrix.vecMulVec r l +
        (kernel T lam⁻¹ + Matrix.vecMulVec r l)⁻¹ * (1 - Matrix.vecMulVec r l) := by
  refine ⟨Matrix.diagonal ![(1 : ℂ), 0], 1, ![1, 0], ![1, 0], simpleRoot_example, ?_⟩
  have hN : kernel (Matrix.diagonal ![(1 : ℂ), 0]) (1 : ℂ)⁻¹ + Matrix.vecMulVec ![1, 0] ![1, 0] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [kernel_eq, Matrix.vecMulVec_apply, Matrix.one_apply]
  have hK : ¬ IsUnit (kernel (Matrix.diagonal ![(1 : ℂ), 0]) (1 : ℂ)⁻¹).det := by
    rw [(kernel_ker simpleRoot_example).1]
    exact not_isUnit_zero
  have hinv1 : (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  intro heq
  have h11 := congrFun (congrFun heq 1) 1
  rw [Matrix.nonsing_inv_apply_not_isUnit _ hK, hN, hinv1] at h11
  simp at h11

/-- **Control: `lam ≠ 0` cannot be dropped.** With `lam = 0`, the matrix `T = 0` on one state, `r = l = 1`
meet every other condition of `SimpleRoot`, while `K(0⁻¹) = 1` is not singular (statement 2 would fail). -/
theorem simpleRoot_needs_ne_zero :
    ∃ (T : Matrix (Fin 1) (Fin 1) ℂ) (r l : Fin 1 → ℂ), T *ᵥ r = (0 : ℂ) • r ∧ l ᵥ* T = (0 : ℂ) • l ∧
      l ⬝ᵥ r = 1 ∧ IsUnit (kernel T (0 : ℂ)⁻¹ + Matrix.vecMulVec r l) ∧ (kernel T (0 : ℂ)⁻¹).det ≠ 0 := by
  refine ⟨0, fun _ => 1, fun _ => 1, by simp, by simp, by simp [dotProduct], ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_unique]
    norm_num [kernel_eq, Matrix.vecMulVec_apply]
  · rw [kernel_eq, smul_zero, sub_zero, Matrix.det_one]
    exact one_ne_zero

/-! ## A phase on a set of steps, for unit row and column sums -/

section Phase

variable {T : Matrix ι ι ℂ}

/-- Unit row and column sums and `K(1) + 𝟙𝟙ᵀ/m` invertible: a simple root at `z₀ = 1` with `r = 1/m`, `l = 1`. -/
theorem simpleRoot_unitSums {m : ℕ} (hm : Fintype.card ι = m) (hm0 : 0 < m)
    (hrow : ∀ i, ∑ j, T i j = 1) (hcol : ∀ j, ∑ i, T i j = 1)
    (hN : IsUnit (kernel T 1 + Matrix.vecMulVec (fun _ => (m : ℂ)⁻¹) (fun _ => 1))) :
    SimpleRoot T 1 (fun _ => (m : ℂ)⁻¹) (fun _ => 1) where
  right := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, one_mul]
    rw [← Finset.sum_mul, hrow i, one_mul]
  left := by
    funext j
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, one_mul]
    exact hcol j
  dot_eq_one := by
    simp only [dotProduct, one_mul, Finset.sum_const, Finset.card_univ, hm, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hm0.ne')
  ne_zero := one_ne_zero
  isUnit := by
    rw [inv_one]
    exact hN

/-- `l ⬝ᵥ D r = -i c |A|/m` for the first order `D = -i T diag(c [j ∈ A])` of the phase on the steps into `A`. -/
theorem dot_phase {m : ℕ} (h : SimpleRoot T 1 (fun _ => (m : ℂ)⁻¹) (fun _ => 1)) (A : Finset ι) (c : ℂ) :
    (fun _ => (1 : ℂ)) ⬝ᵥ (((-Complex.I) • (T * Matrix.diagonal fun i => if i ∈ A then c else 0)) *ᵥ
      fun _ => (m : ℂ)⁻¹) = -Complex.I * c * A.card / m := by
  have hv : (fun _ => (1 : ℂ)) ᵥ* ((-Complex.I) • (T * Matrix.diagonal fun i => if i ∈ A then c else 0)) =
      fun j => -Complex.I * (if j ∈ A then c else 0) := by
    rw [Matrix.vecMul_smul, ← Matrix.vecMul_vecMul, h.left, one_smul]
    funext j
    simp only [Pi.smul_apply, Matrix.vecMul_diagonal, one_mul, smul_eq_mul]
  have hs : ∑ x : ι, -Complex.I * (if x ∈ A then c else 0) * (m : ℂ)⁻¹ =
      -Complex.I * (m : ℂ)⁻¹ * ∑ x : ι, (if x ∈ A then c else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [Matrix.dotProduct_mulVec, hv]
  simp only [dotProduct]
  rw [hs, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  ring

/-- The phase for a family `T(v)` with `T(0) = T` and the derivative `-i T diag(c [j ∈ A])` at `0`: the root of
`det (1 - z T(v)) = 0` through `(0, 1)` has `-i z'(0)/z(0) = c |A|/m`, and so has every root function through
`(0, 1)` that is continuous at `0`. -/
theorem phase_of_family {m : ℕ} (hm : Fintype.card ι = m) (hm0 : 0 < m)
    (hrow : ∀ i, ∑ j, T i j = 1) (hcol : ∀ j, ∑ i, T i j = 1)
    (hN : IsUnit (kernel T 1 + Matrix.vecMulVec (fun _ => (m : ℂ)⁻¹) (fun _ => 1)))
    (A : Finset ι) (c : ℂ) (Tf : ℂ → Matrix ι ι ℂ) (hT0 : Tf 0 = T)
    (hsmooth : ∀ i j, ContDiff ℂ 1 fun v => Tf v i j)
    (hD : ∀ i j, HasDerivAt (fun v => Tf v i j)
      (((-Complex.I) • (T * Matrix.diagonal fun i => if i ∈ A then c else 0)) i j) 0) :
    (∃ zs : ℂ → ℂ, zs 0 = 1 ∧ HasDerivAt zs (Complex.I * c * A.card / m) 0 ∧
      (∀ᶠ v in 𝓝 (0 : ℂ), (kernel (Tf v) (zs v)).det = 0) ∧
      (∀ᶠ p in 𝓝 ((0 : ℂ), (1 : ℂ)), (kernel (Tf p.1) p.2).det = 0 ↔ p.2 = zs p.1) ∧
      -Complex.I * (deriv zs 0 / zs 0) = c * A.card / m) ∧
    (∀ zs : ℂ → ℂ, zs 0 = 1 → ContinuousAt zs 0 → (∀ᶠ v in 𝓝 (0 : ℂ), (kernel (Tf v) (zs v)).det = 0) →
      -Complex.I * (deriv zs 0 / zs 0) = c * A.card / m) := by
  have h := simpleRoot_unitSums hm hm0 hrow hcol hN
  obtain ⟨zs, hz0, hderiv, hroot, hiff⟩ := root_of_family h Tf _ hT0 hsmooth hD
  rw [inv_one] at hz0 hiff
  have hval : -((fun _ => (1 : ℂ)) ⬝ᵥ ((-((1 : ℂ)⁻¹ •
      ((-Complex.I) • (T * Matrix.diagonal fun i => if i ∈ A then c else 0)))) *ᵥ fun _ => (m : ℂ)⁻¹)) /
      ((fun _ => (1 : ℂ)) ⬝ᵥ ((-T) *ᵥ fun _ => (m : ℂ)⁻¹)) = Complex.I * c * A.card / m := by
    rw [shift_value h, dot_phase h, inv_one]
    ring
  have hI : -Complex.I * Complex.I = 1 := by
    rw [neg_mul, Complex.I_mul_I, neg_neg]
  have hzs : -Complex.I * (deriv zs 0 / zs 0) = c * A.card / m := by
    rw [(hderiv.congr_deriv hval).deriv, hz0, div_one]
    linear_combination (c * A.card / m) * hI
  refine ⟨⟨zs, hz0, hderiv.congr_deriv hval, hroot, hiff, hzs⟩, ?_⟩
  intro zs' hz0' hzc' hroot'
  have ht : Tendsto (fun v : ℂ => (v, zs' v)) (𝓝 0) (𝓝 ((0 : ℂ), (1 : ℂ))) := by
    have h2 := hzc'.tendsto
    rw [hz0'] at h2
    exact tendsto_id.prodMk_nhds h2
  have heq : zs' =ᶠ[𝓝 0] zs := by
    filter_upwards [ht.eventually hiff, hroot'] with v hv1 hv2
    exact hv1.1 hv2
  have hzs1 := hzs
  rw [hz0] at hzs1
  rw [heq.deriv_eq, hz0']
  exact hzs1

/-- **Statement 8: a phase on a set of steps.** Let `ι` have `m > 0` elements, the rows and the columns of `T`
add up to one, and `K(1) + 𝟙𝟙ᵀ/m` be invertible. For the first order `D = -i T diag(c [j ∈ A])` of the phase
`e^{-i v c}` on the steps into `A`, the root `zs` of statement 6 has `zs 0 = 1` and
`-i zs'(0)/zs(0) = c |A|/m`; every root function through `(0, 1)` that is continuous at `0` has the same
derivative there. -/
theorem phase_mark {m : ℕ} (hm : Fintype.card ι = m) (hm0 : 0 < m)
    (hrow : ∀ i, ∑ j, T i j = 1) (hcol : ∀ j, ∑ i, T i j = 1)
    (hN : IsUnit (kernel T 1 + Matrix.vecMulVec (fun _ => (m : ℂ)⁻¹) (fun _ => 1)))
    (A : Finset ι) (c : ℂ) :
    (∃ zs : ℂ → ℂ, zs 0 = 1 ∧ HasDerivAt zs (Complex.I * c * A.card / m) 0 ∧
      (∀ᶠ v in 𝓝 (0 : ℂ), (kernel (T + v • ((-Complex.I) •
        (T * Matrix.diagonal fun i => if i ∈ A then c else 0))) (zs v)).det = 0) ∧
      (∀ᶠ p in 𝓝 ((0 : ℂ), (1 : ℂ)), (kernel (T + p.1 • ((-Complex.I) •
        (T * Matrix.diagonal fun i => if i ∈ A then c else 0))) p.2).det = 0 ↔ p.2 = zs p.1) ∧
      -Complex.I * (deriv zs 0 / zs 0) = c * A.card / m) ∧
    (∀ zs : ℂ → ℂ, zs 0 = 1 → ContinuousAt zs 0 →
      (∀ᶠ v in 𝓝 (0 : ℂ), (kernel (T + v • ((-Complex.I) •
        (T * Matrix.diagonal fun i => if i ∈ A then c else 0))) (zs v)).det = 0) →
      -Complex.I * (deriv zs 0 / zs 0) = c * A.card / m) :=
  phase_of_family hm hm0 hrow hcol hN A c
    (fun v => T + v • ((-Complex.I) • (T * Matrix.diagonal fun i => if i ∈ A then c else 0)))
    (by simp) (affine_smooth T _) (affine_deriv T _)

/-- **Controls of statement 8.** With no marked state the root does not move: `-i zs'(0)/zs(0) = 0`; with every
state marked and `c = 1` it moves at the rate one. -/
theorem phase_mark_controls {m : ℕ} (hm : Fintype.card ι = m) (hm0 : 0 < m)
    (hrow : ∀ i, ∑ j, T i j = 1) (hcol : ∀ j, ∑ i, T i j = 1)
    (hN : IsUnit (kernel T 1 + Matrix.vecMulVec (fun _ => (m : ℂ)⁻¹) (fun _ => 1))) (c : ℂ) :
    (∀ zs : ℂ → ℂ, zs 0 = 1 → ContinuousAt zs 0 →
      (∀ᶠ v in 𝓝 (0 : ℂ), (kernel (T + v • ((-Complex.I) •
        (T * Matrix.diagonal fun i => if i ∈ (∅ : Finset ι) then c else 0))) (zs v)).det = 0) →
      -Complex.I * (deriv zs 0 / zs 0) = 0) ∧
    (∀ zs : ℂ → ℂ, zs 0 = 1 → ContinuousAt zs 0 →
      (∀ᶠ v in 𝓝 (0 : ℂ), (kernel (T + v • ((-Complex.I) •
        (T * Matrix.diagonal fun i => if i ∈ (Finset.univ : Finset ι) then (1 : ℂ) else 0))) (zs v)).det = 0) →
      -Complex.I * (deriv zs 0 / zs 0) = 1) := by
  refine ⟨fun zs h0 hc hr => ?_, fun zs h0 hc hr => ?_⟩
  · rw [(phase_mark hm hm0 hrow hcol hN ∅ c).2 zs h0 hc hr]
    simp
  · rw [(phase_mark hm hm0 hrow hcol hN Finset.univ 1).2 zs h0 hc hr, Finset.card_univ, hm, one_mul]
    exact div_self (Nat.cast_ne_zero.2 hm0.ne')

/-- **Statement 9: the exponential phase.** The same value for the family
`T diag(e^{-i v c [j ∈ A]})` in the place of `T + v D`: a root function near `v = 0` with the same
derivative. -/
theorem phase_mark_exp {m : ℕ} (hm : Fintype.card ι = m) (hm0 : 0 < m)
    (hrow : ∀ i, ∑ j, T i j = 1) (hcol : ∀ j, ∑ i, T i j = 1)
    (hN : IsUnit (kernel T 1 + Matrix.vecMulVec (fun _ => (m : ℂ)⁻¹) (fun _ => 1)))
    (A : Finset ι) (c : ℂ) :
    (∃ zs : ℂ → ℂ, zs 0 = 1 ∧ HasDerivAt zs (Complex.I * c * A.card / m) 0 ∧
      (∀ᶠ v in 𝓝 (0 : ℂ), (kernel (T * Matrix.diagonal fun i =>
        Complex.exp (-Complex.I * v * (if i ∈ A then c else 0))) (zs v)).det = 0) ∧
      (∀ᶠ p in 𝓝 ((0 : ℂ), (1 : ℂ)), (kernel (T * Matrix.diagonal fun i =>
        Complex.exp (-Complex.I * p.1 * (if i ∈ A then c else 0))) p.2).det = 0 ↔ p.2 = zs p.1) ∧
      -Complex.I * (deriv zs 0 / zs 0) = c * A.card / m) ∧
    (∀ zs : ℂ → ℂ, zs 0 = 1 → ContinuousAt zs 0 →
      (∀ᶠ v in 𝓝 (0 : ℂ), (kernel (T * Matrix.diagonal fun i =>
        Complex.exp (-Complex.I * v * (if i ∈ A then c else 0))) (zs v)).det = 0) →
      -Complex.I * (deriv zs 0 / zs 0) = c * A.card / m) := by
  refine phase_of_family hm hm0 hrow hcol hN A c
    (fun v => T * Matrix.diagonal fun i => Complex.exp (-Complex.I * v * (if i ∈ A then c else 0)))
    (by simp) (fun i j => ?_) (fun i j => ?_)
  · show ContDiff ℂ 1 fun v : ℂ =>
      (T * Matrix.diagonal fun k => Complex.exp (-Complex.I * v * (if k ∈ A then c else 0))) i j
    simp only [Matrix.mul_diagonal]
    exact contDiff_const.mul (Complex.contDiff_exp.comp ((contDiff_const.mul contDiff_id).mul contDiff_const))
  · show HasDerivAt (fun v : ℂ =>
      (T * Matrix.diagonal fun k => Complex.exp (-Complex.I * v * (if k ∈ A then c else 0))) i j)
      (((-Complex.I) • (T * Matrix.diagonal fun k => if k ∈ A then c else 0)) i j) 0
    simp only [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    have h1 := ((((hasDerivAt_id' (0 : ℂ)).const_mul (-Complex.I)).mul_const
      (if j ∈ A then c else 0)).cexp).const_mul (T i j)
    refine h1.congr_deriv ?_
    simp only [mul_zero, zero_mul, Complex.exp_zero]
    ring

end Phase

end ClosedDescription.OneDenominator
