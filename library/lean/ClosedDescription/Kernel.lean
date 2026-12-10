import Mathlib

/-!
# The kernel of a matrix of transfers

`kernel T z = 1 - z T`.

A matrix of transfers `T` on a finite index set, with a count `z`, has one kernel `1 - z T` and two
equations: the closed equation `kernel T z *ᵥ Ψ = 0` and the sourced equation `kernel T z *ᵥ Ψ = j`.
When the kernel is invertible the sourced equation has exactly one solution (`sourced`); over a field
the closed equation has a solution other than zero exactly when the determinant of the kernel
vanishes (`closed`). Where the geometric series of `z T` converges, its sum is the inverse of the
kernel (`series`): the powers of `z T` are a way of computing that inverse.

The index set is then split into a kept part `m` and an eliminated part `n`,
`T = fromBlocks A B C D`, and the kernel splits with it (`kernel_fromBlocks`). Eliminating `n` leaves
the kernel of the first return to `m`, `firstReturn A B C D z = z A + z² B (1 - z D)⁻¹ C`: the Schur
complement of the eliminated block is `1 - firstReturn`, with no hypothesis (`schur`); the
determinant factorizes (`det_kernel`, `det_kernel_one`); the kept block of the inverse is the inverse
of the reduced kernel (`inv_kept`); the sourced equation reduces to the kept part with a reduced
source (`reduced_source`); and the first return is the series `∑ z^(k+2) B D^k C` (`firstReturn_series`).

At the count one, unit row sums and unit column sums of `T` pass to the first return
(`reduced_row_sum`, `reduced_col_sum`; not without the inverse, `reduced_row_sum_needs_unit`), the
reduced source keeps the total of the source (`reduced_source_total`), and the derivative of the
first return at the count one has the sum of entries `card m + card n`: counted in the kept indices,
a whole return has the length of all the indices (`count_whole`, `hasDerivAt_firstReturn`). When
`D * D = 0` the first return is `A + B C + B D C` (`nilpotent`).

Over the complex numbers the determinant of the kernel is the exponential of minus the series of the
traces of the powers near `z = 0` (`det_kernel_trace`): a closed loop of `k + 1` steps is counted once
for each of its starting points in the trace, and the divisor `k + 1` takes that count away.

Thing: a matrix of transfers on a finite index set, with a count `z`.
Unknown: the solutions of the closed and of the sourced equation of its kernel, and the kernel
  reduced to a kept part of the index set.
Uses: Mathlib only.
Gives: `kernel`, `kernel_apply`, `sourced`, `closed`, `series`, `firstReturn`, `kernel_fromBlocks`,
  `schur`, `det_kernel`, `inv_kept`, `reduced_source`, `firstReturn_series`, `reduced_row_sum`,
  `reduced_col_sum`, `reduced_source_total`, `firstReturnDeriv`, `count_whole`,
  `hasDerivAt_firstReturn`, `nilpotent`, `det_kernel_trace`.
-/

namespace ClosedDescription.Kernel

/-- The kernel of a matrix of transfers `T` at the count `z`: `1 - z T`. -/
def kernel {ι : Type*} [DecidableEq ι] {R : Type*} [CommRing R] (T : Matrix ι ι R) (z : R) : Matrix ι ι R :=
  1 - z • T

open scoped Matrix

/-! ## The kernel, its closed and its sourced equation -/

section TheKernel

variable {ι : Type*} [DecidableEq ι] {R : Type*} [CommRing R]

theorem kernel_def (T : Matrix ι ι R) (z : R) : kernel T z = 1 - z • T := rfl

/-- The entries of the kernel. -/
theorem kernel_apply (T : Matrix ι ι R) (z : R) (i j : ι) :
    kernel T z i j = (1 : Matrix ι ι R) i j - z * T i j := by
  rw [kernel, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]

variable [Fintype ι]

/-- The sourced equation: when the kernel is invertible, `kernel T z *ᵥ Ψ = j` has exactly the
solution `Ψ = (kernel T z)⁻¹ *ᵥ j`. -/
theorem sourced (T : Matrix ι ι R) (z : R) (hK : IsUnit (kernel T z)) (j Ψ : ι → R) :
    kernel T z *ᵥ Ψ = j ↔ Ψ = (kernel T z)⁻¹ *ᵥ j := by
  have hdet : IsUnit (kernel T z).det := (Matrix.isUnit_iff_isUnit_det _).mp hK
  constructor
  · rintro rfl
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · rintro rfl
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- The closed equation: over a field, `kernel T z *ᵥ Ψ = 0` has a solution other than zero exactly
when the determinant of the kernel vanishes. -/
theorem closed {K : Type*} [Field K] (T : Matrix ι ι K) (z : K) :
    (∃ Ψ, Ψ ≠ 0 ∧ kernel T z *ᵥ Ψ = 0) ↔ (kernel T z).det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff

/-- Where the geometric series of `z T` converges, its sum is the inverse of the kernel, on both
sides. -/
theorem series (T : Matrix ι ι ℂ) (z : ℂ) (S : Matrix ι ι ℂ)
    (h : HasSum (fun n : ℕ => (z • T) ^ n) S) :
    kernel T z * S = 1 ∧ S * kernel T z = 1 := by
  have hp := h.tendsto_sum_nat
  have h0 := h.summable.tendsto_atTop_zero
  have hlim : Filter.Tendsto (fun N : ℕ => 1 - (z • T) ^ N) Filter.atTop (nhds 1) := by
    have := (tendsto_const_nhds (x := (1 : Matrix ι ι ℂ))).sub h0
    rwa [sub_zero] at this
  constructor
  · refine tendsto_nhds_unique (hp.const_mul (kernel T z)) ?_
    simpa only [kernel, mul_neg_geom_sum] using hlim
  · refine tendsto_nhds_unique (hp.mul_const (kernel T z)) ?_
    simpa only [kernel, geom_sum_mul_neg] using hlim

end TheKernel

/-! ## Elimination of a part of the index set -/

section Elimination

variable {m n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The first return to the kept part `m` through the eliminated part `n`:
`z A + z² B (1 - z D)⁻¹ C`. -/
noncomputable def firstReturn (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R)
    (D : Matrix n n R) (z : R) : Matrix m m R :=
  z • A + z ^ 2 • (B * (1 - z • D)⁻¹ * C)

variable [DecidableEq m]

omit [Fintype n] in
/-- The kernel of a block matrix in blocks. -/
theorem kernel_fromBlocks (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R)
    (D : Matrix n n R) (z : R) :
    kernel (Matrix.fromBlocks A B C D) z =
      Matrix.fromBlocks (1 - z • A) (-(z • B)) (-(z • C)) (1 - z • D) := by
  ext (i | i) (j | j) <;> simp [kernel, Matrix.one_apply]

/-- The Schur complement of the eliminated block of the kernel is `1 - firstReturn`. No hypothesis
is needed: the identity holds for whatever matrix stands for the inverse of `1 - z D`. -/
theorem schur (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R) (z : R) :
    (1 - z • A) - (-(z • B)) * (1 - z • D)⁻¹ * (-(z • C)) = 1 - firstReturn A B C D z := by
  rw [firstReturn, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, sub_sub, sq]

variable [Fintype m]

/-- The determinant of the kernel is the determinant of the eliminated block times the determinant of
the reduced kernel. -/
theorem det_kernel (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R)
    (z : R) (hD : IsUnit (1 - z • D)) :
    (kernel (Matrix.fromBlocks A B C D) z).det =
      (1 - z • D).det * (1 - firstReturn A B C D z).det := by
  let _ : Invertible (1 - z • D) := hD.invertible
  rw [kernel_fromBlocks, Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv, schur]

/-- With one kept index the second factor is a number. -/
theorem det_kernel_one (A : Matrix Unit Unit R) (B : Matrix Unit n R) (C : Matrix n Unit R)
    (D : Matrix n n R) (z : R) (hD : IsUnit (1 - z • D)) :
    (kernel (Matrix.fromBlocks A B C D) z).det =
      (1 - z • D).det * (1 - firstReturn A B C D z () ()) := by
  have h := det_kernel A B C D z hD
  rw [Matrix.det_unique (1 - firstReturn A B C D z)] at h
  exact h

/-- The control: without the invertibility of `1 - z D` the determinant need not factorize. One kept
and one eliminated index, `A = 0`, `B = C = D = 1`, `z = 1`: the determinant of the kernel is `-1`,
while `det (1 - z D) = 0`. -/
theorem det_kernel_needs_unit :
    ∃ (A B C D : Matrix Unit Unit ℚ) (z : ℚ), ¬ IsUnit (1 - z • D) ∧
      (kernel (Matrix.fromBlocks A B C D) z).det ≠
        (1 - z • D).det * (1 - firstReturn A B C D z).det := by
  refine ⟨0, 1, 1, 1, 1, by simp, ?_⟩
  rw [kernel_fromBlocks]
  simp [Matrix.det_fromBlocks_one₁₁, Matrix.det_unique]

/-- The kept block of the inverse of the kernel is the inverse of the reduced kernel. -/
theorem inv_kept (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R)
    (z : R) (hD : IsUnit (1 - z • D)) (hF : IsUnit (1 - firstReturn A B C D z)) :
    IsUnit (kernel (Matrix.fromBlocks A B C D) z) ∧
      ((kernel (Matrix.fromBlocks A B C D) z)⁻¹).toBlocks₁₁ = (1 - firstReturn A B C D z)⁻¹ := by
  let _ : Invertible (1 - z • D) := hD.invertible
  have hS : (1 - z • A) - (-(z • B)) * ⅟(1 - z • D) * (-(z • C)) = 1 - firstReturn A B C D z := by
    rw [Matrix.invOf_eq_nonsing_inv, schur]
  have hS' : IsUnit ((1 - z • A) - (-(z • B)) * ⅟(1 - z • D) * (-(z • C))) := by
    rw [hS]; exact hF
  let _ : Invertible ((1 - z • A) - (-(z • B)) * ⅟(1 - z • D) * (-(z • C))) := hS'.invertible
  let _ := Matrix.fromBlocks₂₂Invertible (1 - z • A) (-(z • B)) (-(z • C)) (1 - z • D)
  rw [kernel_fromBlocks]
  refine ⟨isUnit_of_invertible _, ?_⟩
  rw [← Matrix.invOf_eq_nonsing_inv
      (Matrix.fromBlocks (1 - z • A) (-(z • B)) (-(z • C)) (1 - z • D)),
    Matrix.invOf_fromBlocks₂₂_eq, Matrix.toBlocks_fromBlocks₁₁,
    Matrix.invOf_eq_nonsing_inv ((1 - z • A) - (-(z • B)) * ⅟(1 - z • D) * (-(z • C))), hS]

/-- The sourced equation reduced to the kept part: the kept components solve the reduced kernel with
the reduced source `j₁ + z B (1 - z D)⁻¹ j₂`, and the eliminated components follow from them. -/
theorem reduced_source (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R)
    (z : R) (hD : IsUnit (1 - z • D)) (hF : IsUnit (1 - firstReturn A B C D z))
    (j₁ : m → R) (j₂ : n → R) (Ψ : m ⊕ n → R)
    (hΨ : Ψ = (kernel (Matrix.fromBlocks A B C D) z)⁻¹ *ᵥ Sum.elim j₁ j₂) :
    (1 - firstReturn A B C D z) *ᵥ (Ψ ∘ Sum.inl) = j₁ + z • (B *ᵥ ((1 - z • D)⁻¹ *ᵥ j₂)) ∧
      Ψ ∘ Sum.inr = (1 - z • D)⁻¹ *ᵥ (j₂ + z • (C *ᵥ (Ψ ∘ Sum.inl))) := by
  have hK := (inv_kept A B C D z hD hF).1
  have hKΨ : kernel (Matrix.fromBlocks A B C D) z *ᵥ Ψ = Sum.elim j₁ j₂ :=
    (sourced _ z hK _ _).mpr hΨ
  rw [kernel_fromBlocks, Matrix.fromBlocks_mulVec] at hKΨ
  have e1 := congrArg (fun f => f ∘ Sum.inl) hKΨ
  have e2 := congrArg (fun f => f ∘ Sum.inr) hKΨ
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr] at e1 e2
  rw [Matrix.neg_mulVec, Matrix.smul_mulVec] at e1 e2
  have hDdet : IsUnit (1 - z • D).det := (Matrix.isUnit_iff_isUnit_det _).mp hD
  have h2 : (1 - z • D) *ᵥ (Ψ ∘ Sum.inr) = j₂ + z • (C *ᵥ (Ψ ∘ Sum.inl)) := by
    rw [← e2]; abel
  have hy : Ψ ∘ Sum.inr = (1 - z • D)⁻¹ *ᵥ (j₂ + z • (C *ᵥ (Ψ ∘ Sum.inl))) := by
    rw [← h2, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hDdet, Matrix.one_mulVec]
  refine ⟨?_, hy⟩
  have h1 : (1 - z • A) *ᵥ (Ψ ∘ Sum.inl) = j₁ + z • (B *ᵥ (Ψ ∘ Sum.inr)) := by
    rw [← e1]; abel
  rw [firstReturn, sub_add_eq_sub_sub, Matrix.sub_mulVec, h1, hy, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_add, Matrix.mulVec_smul, smul_add, smul_smul, ← sq]
  abel

omit [DecidableEq m] [Fintype m] in
/-- Over `ℂ`: where the geometric series of `z D` converges to `S`, the first return is
`z A + z² B S C`, and it is the series of the products through the eliminated part. -/
theorem firstReturn_series (A : Matrix m m ℂ) (B : Matrix m n ℂ) (C : Matrix n m ℂ)
    (D : Matrix n n ℂ) (z : ℂ) (S : Matrix n n ℂ) (h : HasSum (fun k : ℕ => (z • D) ^ k) S) :
    firstReturn A B C D z = z • A + z ^ 2 • (B * S * C) ∧
      HasSum (fun k : ℕ => z ^ (k + 2) • (B * D ^ k * C)) (firstReturn A B C D z - z • A) := by
  have hS : (1 - z • D)⁻¹ = S := Matrix.inv_eq_right_inv (series D z S h).1
  have h1 : firstReturn A B C D z = z • A + z ^ 2 • (B * S * C) := by rw [firstReturn, hS]
  refine ⟨h1, ?_⟩
  rw [h1, add_sub_cancel_left]
  let g : Matrix n n ℂ →+ Matrix m m ℂ :=
    { toFun := fun X => z ^ 2 • (B * X * C)
      map_zero' := by simp
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul, smul_add] }
  have hg : Continuous g :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).const_smul (z ^ 2)
  have hfun : (fun k : ℕ => z ^ (k + 2) • (B * D ^ k * C)) = ⇑g ∘ fun k : ℕ => (z • D) ^ k := by
    funext k
    show z ^ (k + 2) • (B * D ^ k * C) = z ^ 2 • (B * (z • D) ^ k * C)
    rw [smul_pow, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← pow_add, add_comm 2 k]
  rw [hfun]
  exact h.map g hg

end Elimination

/-! ## Unit sums at the count one -/

section UnitSums

variable {m n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The derivative of the first return at the count one, with `G = (1 - D)⁻¹`:
`A + 2 B G C + B G D G C`. -/
noncomputable def firstReturnDeriv (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R)
    (D : Matrix n n R) : Matrix m m R :=
  A + (2 : R) • (B * (1 - D)⁻¹ * C) + B * (1 - D)⁻¹ * D * (1 - D)⁻¹ * C

theorem mulVec_one_apply {k l : Type*} [Fintype l] (M : Matrix k l R) (i : k) :
    (M *ᵥ (1 : l → R)) i = ∑ j, M i j := by
  simp [Matrix.mulVec, dotProduct]

theorem one_vecMul_apply {k l : Type*} [Fintype k] (M : Matrix k l R) (j : l) :
    ((1 : k → R) ᵥ* M) j = ∑ i, M i j := by
  simp [Matrix.vecMul, dotProduct]

theorem sum_sum_eq_one_dotProduct {k l : Type*} [Fintype k] [Fintype l] (M : Matrix k l R) :
    ∑ i, ∑ j, M i j = (1 : k → R) ⬝ᵥ (M *ᵥ (1 : l → R)) := by
  simp [dotProduct, Matrix.mulVec]

variable [Fintype m]

omit [DecidableEq n] in
/-- Unit row sums of `fromBlocks A B C D`, block by block. -/
theorem rows_split (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R)
    (hrow : ∀ i, ∑ j, Matrix.fromBlocks A B C D i j = 1) :
    A *ᵥ 1 + B *ᵥ 1 = 1 ∧ C *ᵥ 1 + D *ᵥ 1 = 1 := by
  constructor
  · funext i
    have h := hrow (Sum.inl i)
    simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂] at h
    simp only [Pi.add_apply, mulVec_one_apply, Pi.one_apply, h]
  · funext i
    have h := hrow (Sum.inr i)
    simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂] at h
    simp only [Pi.add_apply, mulVec_one_apply, Pi.one_apply, h]

omit [DecidableEq n] in
/-- Unit column sums of `fromBlocks A B C D`, block by block. -/
theorem cols_split (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R)
    (hcol : ∀ j, ∑ i, Matrix.fromBlocks A B C D i j = 1) :
    1 ᵥ* A + 1 ᵥ* C = 1 ∧ 1 ᵥ* B + 1 ᵥ* D = 1 := by
  constructor
  · funext j
    have h := hcol (Sum.inl j)
    simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁] at h
    simp only [Pi.add_apply, one_vecMul_apply, Pi.one_apply, h]
  · funext j
    have h := hcol (Sum.inr j)
    simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂] at h
    simp only [Pi.add_apply, one_vecMul_apply, Pi.one_apply, h]

/-- With unit row sums, `(1 - D)⁻¹ C` sends the vector of ones to the vector of ones. -/
theorem inv_mulVec_C_one (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R)
    (D : Matrix n n R) (hrow : ∀ i, ∑ j, Matrix.fromBlocks A B C D i j = 1)
    (hD : IsUnit (1 - D)) :
    (1 - D)⁻¹ *ᵥ (C *ᵥ 1) = 1 := by
  have hCD : C *ᵥ (1 : m → R) = (1 - D) *ᵥ 1 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    exact eq_sub_of_add_eq (rows_split A B C D hrow).2
  rw [hCD, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hD),
    Matrix.one_mulVec]

/-- With unit column sums, the row of ones times `B (1 - D)⁻¹` is the row of ones. -/
theorem one_vecMul_B_inv (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R)
    (D : Matrix n n R) (hcol : ∀ j, ∑ i, Matrix.fromBlocks A B C D i j = 1)
    (hD : IsUnit (1 - D)) :
    (1 ᵥ* B) ᵥ* (1 - D)⁻¹ = 1 := by
  have hBD : (1 : m → R) ᵥ* B = 1 ᵥ* (1 - D) := by
    rw [Matrix.vecMul_sub, Matrix.vecMul_one]
    exact eq_sub_of_add_eq (cols_split A B C D hcol).2
  rw [hBD, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hD),
    Matrix.vecMul_one]

/-- Unit row sums pass to the first return at the count one. -/
theorem reduced_row_sum (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R)
    (hrow : ∀ i, ∑ j, Matrix.fromBlocks A B C D i j = 1) (hD : IsUnit (1 - D)) :
    ∀ i, ∑ j, firstReturn A B C D 1 i j = 1 := by
  have hP : firstReturn A B C D 1 *ᵥ (1 : m → R) = 1 := by
    simp only [firstReturn, one_smul, one_pow]
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      inv_mulVec_C_one A B C D hrow hD]
    exact (rows_split A B C D hrow).1
  intro i
  simpa [mulVec_one_apply] using congrFun hP i

/-- Unit column sums pass to the first return at the count one. -/
theorem reduced_col_sum (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R)
    (hcol : ∀ j, ∑ i, Matrix.fromBlocks A B C D i j = 1) (hD : IsUnit (1 - D)) :
    ∀ j, ∑ i, firstReturn A B C D 1 i j = 1 := by
  have hP : (1 : m → R) ᵥ* firstReturn A B C D 1 = 1 := by
    simp only [firstReturn, one_smul, one_pow]
    rw [Matrix.vecMul_add, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
      one_vecMul_B_inv A B C D hcol hD]
    exact (cols_split A B C D hcol).1
  intro j
  simpa [one_vecMul_apply] using congrFun hP j

/-- The control: without the invertibility of `1 - D` the unit row sums need not pass. One kept and
one eliminated index, `A = 0`, `B = 1`, `C = 0`, `D = 1`: the rows sum to one, `1 - D = 0`, and the
row of the first return (with the inverse of `0`, which is `0`) has the sum `0`. -/
theorem reduced_row_sum_needs_unit :
    ∃ (A B C D : Matrix Unit Unit ℚ), (∀ i, ∑ j, Matrix.fromBlocks A B C D i j = 1) ∧
      ¬ IsUnit (1 - D) ∧ ∃ i, ∑ j, firstReturn A B C D 1 i j ≠ 1 := by
  refine ⟨0, 1, 0, 1, ?_, ?_, ⟨(), ?_⟩⟩
  · rintro (⟨⟩ | ⟨⟩) <;> simp [Fintype.sum_sum_type]
  · simp
  · simp [firstReturn]

/-- With unit column sums, the reduced source keeps the total of the source. -/
theorem reduced_source_total (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R)
    (D : Matrix n n R) (hcol : ∀ j, ∑ i, Matrix.fromBlocks A B C D i j = 1)
    (hD : IsUnit (1 - D)) (j₁ : m → R) (j₂ : n → R) :
    ∑ i, (j₁ + B *ᵥ ((1 - D)⁻¹ *ᵥ j₂)) i = ∑ i, j₁ i + ∑ i, j₂ i := by
  have h : ∑ i, (B *ᵥ ((1 - D)⁻¹ *ᵥ j₂)) i = ∑ i, j₂ i := by
    rw [← one_dotProduct, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
      one_vecMul_B_inv A B C D hcol hD, one_dotProduct]
  simp only [Pi.add_apply, Finset.sum_add_distrib, h]

/-- The control: without the invertibility of `1 - D` the total need not be kept. One kept and one
eliminated index, `A = 1`, `B = 0`, `C = 0`, `D = 1`, `j₁ = 0`, `j₂ = 1`: the columns sum to one,
`1 - D = 0`, and the reduced source has the total `0`, not `1`. -/
theorem reduced_source_total_needs_unit :
    ∃ (A B C D : Matrix Unit Unit ℚ) (j₁ j₂ : Unit → ℚ),
      (∀ j, ∑ i, Matrix.fromBlocks A B C D i j = 1) ∧ ¬ IsUnit (1 - D) ∧
        ∑ i, (j₁ + B *ᵥ ((1 - D)⁻¹ *ᵥ j₂)) i ≠ ∑ i, j₁ i + ∑ i, j₂ i := by
  refine ⟨1, 0, 0, 1, 0, 1, ?_, by simp, by simp⟩
  rintro (⟨⟩ | ⟨⟩) <;> simp [Fintype.sum_sum_type]

/-- The whole count: with unit row sums and unit column sums, the sum of all entries of the
derivative of the first return at the count one is the number of all indices. -/
theorem count_whole (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R)
    (hrow : ∀ i, ∑ j, Matrix.fromBlocks A B C D i j = 1)
    (hcol : ∀ j, ∑ i, Matrix.fromBlocks A B C D i j = 1) (hD : IsUnit (1 - D)) :
    ∑ i, ∑ j, firstReturnDeriv A B C D i j = (Fintype.card m : R) + Fintype.card n := by
  have hGC := inv_mulVec_C_one A B C D hrow hD
  have hBG := one_vecMul_B_inv A B C D hcol hD
  obtain ⟨r1, r2⟩ := rows_split A B C D hrow
  have e1 : (1 : m → R) ⬝ᵥ ((B * (1 - D)⁻¹ * C) *ᵥ 1) = 1 ⬝ᵥ (B *ᵥ 1) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hGC]
  have e2 : (1 : m → R) ⬝ᵥ ((B * (1 - D)⁻¹ * C) *ᵥ 1) = 1 ⬝ᵥ (C *ᵥ 1) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.vecMul_vecMul, hBG]
  have e3 : (1 : m → R) ⬝ᵥ ((B * (1 - D)⁻¹ * D * (1 - D)⁻¹ * C) *ᵥ 1) = 1 ⬝ᵥ (D *ᵥ 1) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hGC, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.vecMul_vecMul, hBG]
  have e12 : (2 : R) • ((1 : m → R) ⬝ᵥ ((B * (1 - D)⁻¹ * C) *ᵥ 1)) =
      (1 : m → R) ⬝ᵥ (B *ᵥ 1) + (1 : n → R) ⬝ᵥ (C *ᵥ 1) := by
    rw [two_smul]
    nth_rewrite 1 [e1]
    rw [e2]
  have hm : (1 : m → R) ⬝ᵥ (A *ᵥ 1) + (1 : m → R) ⬝ᵥ (B *ᵥ 1) = Fintype.card m := by
    rw [← dotProduct_add, r1]; simp [dotProduct]
  have hn : (1 : n → R) ⬝ᵥ (C *ᵥ 1) + (1 : n → R) ⬝ᵥ (D *ᵥ 1) = Fintype.card n := by
    rw [← dotProduct_add, r2]; simp [dotProduct]
  rw [sum_sum_eq_one_dotProduct, firstReturnDeriv, Matrix.add_mulVec, Matrix.add_mulVec,
    dotProduct_add, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, e12, e3, ← hm, ← hn]
  ring

omit [Fintype m] in
/-- A nilpotent eliminated block: when `D * D = 0`, `1 - D` is invertible with inverse `1 + D`, and
the first return at the count one is `A + B C + B D C`. -/
theorem nilpotent (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R)
    (hD : D * D = 0) :
    IsUnit (1 - D) ∧ (1 - D)⁻¹ = 1 + D ∧ firstReturn A B C D 1 = A + B * C + B * D * C := by
  have h : (1 - D) * (1 + D) = 1 := by
    rw [sub_mul, one_mul, mul_add, mul_one, hD, add_zero, add_sub_cancel_right]
  have hinv : (1 - D)⁻¹ = 1 + D := Matrix.inv_eq_right_inv h
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse h), hinv, ?_⟩
  simp only [firstReturn, one_smul, one_pow, hinv, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    add_assoc]

end UnitSums

/-! ## The derivative of the first return at the count one -/

section Derivative

open scoped Matrix.Norms.Elementwise
open Filter Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {m n : Type*} [Fintype m] [Fintype n]
  [DecidableEq n]

/-- Over `ℝ`, over `ℂ`, and over any nontrivially normed field (matrices with their usual topology):
the derivative of the first return at the count one is `firstReturnDeriv`. -/
theorem hasDerivAt_firstReturn (A : Matrix m m 𝕜) (B : Matrix m n 𝕜) (C : Matrix n m 𝕜)
    (D : Matrix n n 𝕜) (hD : IsUnit (1 - D)) :
    HasDerivAt (fun z => firstReturn A B C D z) (firstReturnDeriv A B C D) 1 := by
  have hDdet : IsUnit (1 - D).det := (Matrix.isUnit_iff_isUnit_det _).mp hD
  have hcont : Continuous fun z : 𝕜 => 1 - z • D :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hdet1 : (1 - (1 : 𝕜) • D).det ≠ 0 := by rw [one_smul]; exact hDdet.ne_zero
  have hN : ContinuousAt (fun z : 𝕜 => (1 - z • D)⁻¹) 1 := by
    have h2 : ContinuousAt Inv.inv (1 - (1 : 𝕜) • D) := by
      apply continuousAt_matrix_inv
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet1
    exact ContinuousAt.comp (g := Inv.inv) (f := fun z : 𝕜 => 1 - z • D) (x := (1 : 𝕜)) h2
      hcont.continuousAt
  have hL : Continuous fun X : Matrix n n 𝕜 => B * X * C :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hR : Continuous fun X : Matrix n n 𝕜 => B * (X * D * (1 - D)⁻¹) * C :=
    (continuous_const.matrix_mul
      ((continuous_id.matrix_mul continuous_const).matrix_mul continuous_const)).matrix_mul
      continuous_const
  have hΦ : ContinuousAt (fun z : 𝕜 => A + (z + 1) • (B * (1 - z • D)⁻¹ * C) +
      B * ((1 - z • D)⁻¹ * D * (1 - D)⁻¹) * C) 1 :=
    (continuousAt_const.add ((continuousAt_id.add continuousAt_const).smul
      (hL.continuousAt.comp hN))).add (hR.continuousAt.comp hN)
  have hΦ1 : A + ((1 : 𝕜) + 1) • (B * (1 - (1 : 𝕜) • D)⁻¹ * C) +
      B * ((1 - (1 : 𝕜) • D)⁻¹ * D * (1 - D)⁻¹) * C = firstReturnDeriv A B C D := by
    rw [one_smul, one_add_one_eq_two, firstReturnDeriv]
    simp only [Matrix.mul_assoc]
  have hev : ∀ᶠ z in 𝓝[≠] (1 : 𝕜), A + (z + 1) • (B * (1 - z • D)⁻¹ * C) +
      B * ((1 - z • D)⁻¹ * D * (1 - D)⁻¹) * C = slope (fun z => firstReturn A B C D z) 1 z := by
    have hU : ∀ᶠ z in 𝓝 (1 : 𝕜), (1 - z • D).det ≠ 0 :=
      hcont.matrix_det.continuousAt.eventually_ne hdet1
    filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with z hz hz1
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have e1 : (1 - z • D)⁻¹ * (1 - z • D) = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hz)
    have e2 : (1 - D) * (1 - D)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hDdet
    have hNG : (1 - z • D)⁻¹ - (1 - D)⁻¹ = (z - 1) • ((1 - z • D)⁻¹ * D * (1 - D)⁻¹) := by
      calc (1 - z • D)⁻¹ - (1 - D)⁻¹
          = (1 - z • D)⁻¹ * ((1 - D) * (1 - D)⁻¹) - (1 - z • D)⁻¹ * (1 - z • D) * (1 - D)⁻¹ := by
            rw [e1, e2, mul_one, one_mul]
        _ = (1 - z • D)⁻¹ * ((1 - D) - (1 - z • D)) * (1 - D)⁻¹ := by
            rw [← mul_assoc, ← sub_mul, ← mul_sub]
        _ = (z - 1) • ((1 - z • D)⁻¹ * D * (1 - D)⁻¹) := by
            rw [sub_sub_sub_cancel_left, show z • D - D = (z - 1) • D by rw [sub_smul, one_smul],
              Matrix.mul_smul, Matrix.smul_mul]
    have hZ : (z - 1) • (B * ((1 - z • D)⁻¹ * D * (1 - D)⁻¹) * C) =
        B * (1 - z • D)⁻¹ * C - B * (1 - D)⁻¹ * C := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← hNG, Matrix.mul_sub, Matrix.sub_mul]
    have hf : firstReturn A B C D z - firstReturn A B C D 1 = (z - 1) • (A +
        (z + 1) • (B * (1 - z • D)⁻¹ * C) + B * ((1 - z • D)⁻¹ * D * (1 - D)⁻¹) * C) := by
      simp only [firstReturn, one_smul, one_pow]
      rw [smul_add, smul_add, hZ]
      module
    simp only [slope_def_module]
    rw [hf, smul_smul, inv_mul_cancel₀ hz1', one_smul]
  -- the statement uses the topology of matrices; the slope criterion is read in the entrywise norm,
  -- whose topology is that topology
  rw [← hΦ1]
  refine hasDerivAt_iff_tendsto_slope.mpr ?_
  exact (hΦ.tendsto.mono_left nhdsWithin_le_nhds).congr' hev

/-- The derivative of the first return at the count one, over `ℝ`. -/
theorem hasDerivAt_firstReturn_real (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ)
    (D : Matrix n n ℝ) (hD : IsUnit (1 - D)) :
    HasDerivAt (fun z => firstReturn A B C D z) (firstReturnDeriv A B C D) 1 :=
  hasDerivAt_firstReturn A B C D hD

/-- The derivative of the first return at the count one, over `ℂ`. -/
theorem hasDerivAt_firstReturn_complex (A : Matrix m m ℂ) (B : Matrix m n ℂ) (C : Matrix n m ℂ)
    (D : Matrix n n ℂ) (hD : IsUnit (1 - D)) :
    HasDerivAt (fun z => firstReturn A B C D z) (firstReturnDeriv A B C D) 1 :=
  hasDerivAt_firstReturn A B C D hD

end Derivative

/-! ## The determinant and the closed loops, over `ℂ` -/

section Determinant

open Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A product of negatives over a multiset. -/
theorem prod_map_neg_of_eq (s : Multiset ℂ) (f g : ℂ → ℂ) (h : ∀ a, g a = -f a) :
    (s.map g).prod = (-1) ^ s.card * (s.map f).prod := by
  rw [← Multiset.card_map f s, ← Multiset.prod_map_neg, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro a _
  simp [h]

theorem card_roots_charpoly (T : Matrix ι ι ℂ) : T.charpoly.roots.card = Fintype.card ι := by
  rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim]

/-- `det (T - c) = ∏ (λ - c)` over the roots `λ` of the characteristic polynomial. -/
theorem det_sub_smul_one (T : Matrix ι ι ℂ) (c : ℂ) :
    (T - c • (1 : Matrix ι ι ℂ)).det = (T.charpoly.roots.map fun a => a - c).prod := by
  have h1 : T - c • (1 : Matrix ι ι ℂ) = -(Matrix.scalar ι c - T) := by
    rw [neg_sub, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  have hsq : ((-1 : ℂ) ^ Fintype.card ι) * (-1) ^ Fintype.card ι = 1 := by
    rw [← mul_pow]; norm_num
  rw [h1, Matrix.det_neg, ← Matrix.eval_charpoly,
    (IsAlgClosed.splits T.charpoly).eval_eq_prod_roots_of_monic (Matrix.charpoly_monic T),
    prod_map_neg_of_eq T.charpoly.roots (fun a => a - c) (fun a => c - a) (fun a => (neg_sub a c).symm),
    card_roots_charpoly, ← mul_assoc, hsq, one_mul]

/-- `det (1 - z T) = ∏ (1 - z λ)` over the roots `λ` of the characteristic polynomial. -/
theorem det_kernel_eq_prod (T : Matrix ι ι ℂ) (z : ℂ) :
    (kernel T z).det = (T.charpoly.roots.map fun a => 1 - z * a).prod := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [kernel]
  have h1 : kernel T z = z • (Matrix.scalar ι z⁻¹ - T) := by
    rw [kernel, smul_sub, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, smul_smul,
      mul_inv_cancel₀ hz, one_smul]
  have h2 : (T.charpoly.roots.map fun a => 1 - z * a) =
      T.charpoly.roots.map fun a => z * (z⁻¹ - a) := by
    apply Multiset.map_congr rfl
    intro a _
    rw [mul_sub, mul_inv_cancel₀ hz]
  rw [h1, Matrix.det_smul, ← Matrix.eval_charpoly,
    (IsAlgClosed.splits T.charpoly).eval_eq_prod_roots_of_monic (Matrix.charpoly_monic T), h2,
    Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, card_roots_charpoly]

/-- `det (T^k - y) = ∏ (λ^k - y)`: the roots of unity factor `X^k - y`. -/
theorem det_pow_sub_smul_one (T : Matrix ι ι ℂ) {k : ℕ} (hk : 0 < k) (y : ℂ) :
    (T ^ k - y • (1 : Matrix ι ι ℂ)).det = (T.charpoly.roots.map fun a => a ^ k - y).prod := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq y hk
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ k := ⟨_, Complex.isPrimitiveRoot_exp k hk.ne'⟩
  have hpoly : (X ^ k - C y : ℂ[X]) = ∏ i ∈ Finset.range k, (X - C (ζ ^ i * α)) :=
    X_pow_sub_C_eq_prod hζ hk hα
  -- the determinant of a polynomial in `T` is multiplicative in the polynomial
  let φ : ℂ[X] →* ℂ := Matrix.detMonoidHom.comp (Polynomial.aeval T).toMonoidHom
  have hφ : ∀ p : ℂ[X], φ p = (Polynomial.aeval T p).det := fun p => rfl
  have hlin : ∀ c : ℂ, φ (X - C c) = (T - c • (1 : Matrix ι ι ℂ)).det := by
    intro c
    rw [hφ, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
  have hlhs : (T ^ k - y • (1 : Matrix ι ι ℂ)).det = φ (X ^ k - C y) := by
    rw [hφ, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one]
  have hroot : ∀ a : ℂ, a ^ k - y = ∏ i ∈ Finset.range k, (a - ζ ^ i * α) := by
    intro a
    have := congrArg (Polynomial.eval a) hpoly
    simpa only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_prod] using this
  rw [hlhs, hpoly, map_prod]
  simp_rw [hlin, det_sub_smul_one, hroot]
  simp only [Finset.prod_eq_multiset_prod]
  exact Multiset.prod_map_prod_map _ _

/-- The characteristic polynomial of `T^k` has the roots `λ^k`. -/
theorem charpoly_pow_eq (T : Matrix ι ι ℂ) {k : ℕ} (hk : 0 < k) :
    (T ^ k).charpoly = ((T.charpoly.roots.map fun a => a ^ k).map fun b => X - C b).prod := by
  apply Polynomial.funext
  intro y
  have h1 : Matrix.scalar ι y - T ^ k = -(T ^ k - y • (1 : Matrix ι ι ℂ)) := by
    rw [neg_sub, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  rw [Matrix.eval_charpoly, h1, Matrix.det_neg, det_pow_sub_smul_one T hk y,
    Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map,
    prod_map_neg_of_eq T.charpoly.roots (fun a => a ^ k - y)
      ((Polynomial.eval y ∘ fun b => X - C b) ∘ fun a => a ^ k) (fun a => by simp),
    card_roots_charpoly]

/-- The trace of `T^k` is the sum of the `k`-th powers of the roots of the characteristic polynomial. -/
theorem trace_pow_eq_sum_roots (T : Matrix ι ι ℂ) {k : ℕ} (hk : 0 < k) :
    (T ^ k).trace = (T.charpoly.roots.map fun a => a ^ k).sum := by
  rw [Matrix.trace_eq_sum_roots_charpoly, charpoly_pow_eq T hk, Polynomial.roots_multiset_prod_X_sub_C]

theorem hasSum_multiset_sum {s : Multiset ℂ} {g : ℕ → ℂ → ℂ} {h : ℂ → ℂ}
    (hg : ∀ a ∈ s, HasSum (fun k => g k a) (h a)) :
    HasSum (fun k => (s.map (g k)).sum) ((s.map h).sum) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (hg a (Multiset.mem_cons.mpr (Or.inl rfl))).add
      (ih fun b hb => hg b (Multiset.mem_cons.mpr (Or.inr hb)))

theorem exp_neg_sum_neg_log (s : Multiset ℂ) (z : ℂ) (h : ∀ a ∈ s, 1 - z * a ≠ 0) :
    Complex.exp (-(s.map fun a => -Complex.log (1 - z * a)).sum) = (s.map fun a => 1 - z * a).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, neg_add, neg_neg,
      Complex.exp_add]
    rw [Complex.exp_log (h a (Multiset.mem_cons.mpr (Or.inl rfl))),
      ih (fun b hb => h b (Multiset.mem_cons.mpr (Or.inr hb)))]

theorem norm_le_sum_norm (s : Multiset ℂ) :
    0 ≤ (s.map fun b => ‖b‖).sum ∧ ∀ a ∈ s, ‖a‖ ≤ (s.map fun b => ‖b‖).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.mem_cons]
    refine ⟨by linarith [norm_nonneg b, ih.1], ?_⟩
    rintro a (rfl | ha)
    · linarith [ih.1]
    · linarith [ih.2 a ha, norm_nonneg b]

/-- Near `z = 0`, the determinant of the kernel is the exponential of minus the series of the traces
of the powers: `det (1 - z T) = exp (-∑ₖ z^(k+1) tr (T^(k+1)) / (k+1))`. -/
theorem det_kernel_trace (T : Matrix ι ι ℂ) :
    ∃ ε > 0, ∀ z : ℂ, ‖z‖ < ε →
      Summable (fun k : ℕ => z ^ (k + 1) * (T ^ (k + 1)).trace / (k + 1)) ∧
      (kernel T z).det = Complex.exp (-∑' k : ℕ, z ^ (k + 1) * (T ^ (k + 1)).trace / (k + 1)) := by
  obtain ⟨hR0, hle⟩ := norm_le_sum_norm T.charpoly.roots
  set R := (T.charpoly.roots.map fun b => ‖b‖).sum with hR
  have h1R : 0 < 1 + R := by linarith
  refine ⟨1 / (1 + R), div_pos one_pos h1R, fun z hz => ?_⟩
  have hz' : ‖z‖ * (1 + R) < 1 := by rwa [lt_div_iff₀ h1R] at hz
  have hsmall : ∀ a ∈ T.charpoly.roots, ‖z * a‖ < 1 := by
    intro a ha
    rw [norm_mul]
    calc ‖z‖ * ‖a‖ ≤ ‖z‖ * (1 + R) :=
          mul_le_mul_of_nonneg_left (by linarith [hle a ha]) (norm_nonneg z)
      _ < 1 := hz'
  have hne : ∀ a ∈ T.charpoly.roots, 1 - z * a ≠ 0 := by
    intro a ha h0
    have h1 : z * a = 1 := (sub_eq_zero.mp h0).symm
    have h2 := hsmall a ha
    rw [h1, norm_one] at h2
    exact lt_irrefl _ h2
  have hterm : ∀ k : ℕ, z ^ (k + 1) * (T ^ (k + 1)).trace / (k + 1) =
      (T.charpoly.roots.map fun a => (z * a) ^ (k + 1) / (k + 1)).sum := by
    intro k
    rw [trace_pow_eq_sum_roots T (k := k + 1) (by omega),
      show z ^ (k + 1) * (T.charpoly.roots.map fun a => a ^ (k + 1)).sum / ((k : ℂ) + 1) =
        z ^ (k + 1) / ((k : ℂ) + 1) * (T.charpoly.roots.map fun a => a ^ (k + 1)).sum by ring,
      ← Multiset.sum_map_mul_left]
    congr 1
    apply Multiset.map_congr rfl
    intro a _
    ring
  have hS := hasSum_multiset_sum (s := T.charpoly.roots)
    (g := fun k a => (z * a) ^ (k + 1) / (k + 1)) (h := fun a => -Complex.log (1 - z * a))
    (fun a ha => Complex.hasSum_taylorSeries_neg_log' (hsmall a ha))
  have hS' : HasSum (fun k : ℕ => z ^ (k + 1) * (T ^ (k + 1)).trace / (k + 1))
      (T.charpoly.roots.map fun a => -Complex.log (1 - z * a)).sum := by
    simpa only [hterm] using hS
  refine ⟨hS'.summable, ?_⟩
  rw [hS'.tsum_eq, det_kernel_eq_prod, exp_neg_sum_neg_log _ z hne]

end Determinant

end ClosedDescription.Kernel
