import Mathlib
import ClosedDescription.Return.RestEnergy

/-!
# A third meeting between two ends

Two ends read each other through the inverse of a kernel. A third meeting that rotates an internal label
changes the kernel at one index; a third source couples to the same field. Both are solved by the same
elimination.

* A rotation at one index. On the indices and the `k` values of an internal label the kernel is
  `1 - z (T ⊗ 1) - z (E_cc ⊗ D)(T ⊗ 1)`: every arrival at the index `c` is rotated by `1 + D`. With
  `G = (1 - z T)⁻¹`, when `1 - (G_cc - 1) D` is invertible the kernel is invertible and the block of its
  inverse between `b` and `a` is `G_ba + G_bc (G - 1)_ca D (1 - (G_cc - 1) D)⁻¹` (`insertion`); with
  `D = 0` it is the kernel without the rotation (`insertion_zero`). For a family `D v` with `D 0 = 0` the
  block has at `v = 0` the slope `G_bc G_ca D'(0)` when `a ≠ c` (`insertion_slope`).
* The read-back `Bᴴ K⁻¹ B` of the two ends changes, under a change of the kernel and of the ends, by
  `B'ᴴ K⁻¹ B + Bᴴ K⁻¹ B' - Bᴴ K⁻¹ K' K⁻¹ B` (`variation` entry by entry, `variation_matrix` for the
  matrix; with `K = c - A` the last term is `+ Bᴴ K⁻¹ A' K⁻¹ B`, `variation_shift`). A unitary change of the representation at every index
  conjugates the read-back in the representation of its own end only (`change_of_names`).
* A third source on the sixteen joint outcomes, `L = 5 - A`. The sources `a = δ_{0,1} - δ_∅`,
  `b = δ_{0,3} - δ_{0,2}`, `c = δ_{0,2} - δ_∅` respond through `(L - s)⁻¹` with `H_ba = 0`,
  `H_bc = -d(s)`, `H_ca = d(s)`, `H_cc = 2 d(s)`, `d(s) = (7 - s)/((4 - s)(8 - s))`
  (`third_source_values`). The inverse is `((7 - s) + A - (2/s) J)/((4 - s)(8 - s))` for `s ≠ 0, 4, 8`
  (`inv_laplacian_sub`); with the conventions of division by zero and of the inverse of a singular
  matrix the four values hold for every `s ≠ 0` (`third_source_values_of_ne_zero`) and fail at `s = 0`
  (`third_source_values_fail_at_zero`).
* A matrix bordered by one row and one column, `[[α, w yᵀ], [w x, N]]`, has the block
  `N⁻¹ + (w²/σ) (N⁻¹ x)(yᵀ N⁻¹)` of its inverse on the old indices, `σ = α - w² yᵀ N⁻¹ x`
  (`added_response`).
* With the third source `c` attached at the level `wo` and with the strength `wF`, the two meetings `b`
  and `a`, which do not respond to each other directly, respond through it with
  `-(wF² d²)/(wo - s - 2 wF² d)`; at a simple zero `s₀` of the denominator this response has the residue
  `wF² d(s₀)²/(1 + 2 wF² d'(s₀))` (`third_source_response`).

Thing: two ends that read each other through the inverse of a kernel; a third meeting that rotates an internal label at one index; a third source on the sixteen joint outcomes.
Unknown: the block of the inverse between the two ends, its change, and the response between two meetings through a third source.
Uses: `Problem.Graph.G`, `Problem.Graph.Vtx`, `Problem.Graph.vEmpty`; `RestEnergy.adj_sq_int`; `RestEnergy.laplacian`, `RestEnergy.source`, `RestEnergy.response`, `RestEnergy.response_eq`.
Gives: `insertion`, `insertion_slope`, `variation`, `change_of_names`, `third_source_values`, `added_response`, `third_source_response`.
-/

namespace ClosedDescription.ThirdMeeting

open Filter Topology
open scoped Matrix Kronecker

/-! ## Entrywise derivatives of products and inverses of matrices -/

section Derivatives

/-- The product rule, entry by entry. -/
theorem hasDerivAt_mul_entries {l m n : Type*} [Fintype m] {A : ℝ → Matrix l m ℂ}
    {B : ℝ → Matrix m n ℂ} {A' : Matrix l m ℂ} {B' : Matrix m n ℂ} {x : ℝ}
    (hA : ∀ i j, HasDerivAt (fun v => A v i j) (A' i j) x)
    (hB : ∀ i j, HasDerivAt (fun v => B v i j) (B' i j) x) (i : l) (j : n) :
    HasDerivAt (fun v => (A v * B v) i j) ((A' * B x + A x * B') i j) x := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun r _ => (hA i r).mul (hB r j))
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact h

/-- The conjugate transpose, entry by entry (the parameter is real). -/
theorem hasDerivAt_conjTranspose_entries {m n : Type*} {A : ℝ → Matrix m n ℂ} {A' : Matrix m n ℂ}
    {x : ℝ} (hA : ∀ i j, HasDerivAt (fun v => A v i j) (A' i j) x) (i : n) (j : m) :
    HasDerivAt (fun v => (A v)ᴴ i j) (A'ᴴ i j) x := by
  simp only [Matrix.conjTranspose_apply]
  exact (hA j i).star

/-- The derivative of the inverse, entry by entry: `(K⁻¹)' = -K⁻¹ K' K⁻¹` where `K` is invertible. -/
theorem hasDerivAt_inv_entries {n : Type*} [Fintype n] [DecidableEq n] {K : ℝ → Matrix n n ℂ}
    {K' : Matrix n n ℂ} {x : ℝ} (hK : ∀ i j, HasDerivAt (fun v => K v i j) (K' i j) x)
    (hu : IsUnit (K x)) (i j : n) :
    HasDerivAt (fun v => (K v)⁻¹ i j) ((-((K x)⁻¹ * K' * (K x)⁻¹)) i j) x := by
  have hdet : IsUnit (K x).det := (Matrix.isUnit_iff_isUnit_det _).1 hu
  have hcont : ContinuousAt K x :=
    continuousAt_pi.2 fun p => continuousAt_pi.2 fun q => (hK p q).continuousAt
  -- the inverse is continuous at `K x`
  have hinv : ContinuousAt (fun v => (K v)⁻¹) x := by
    have h0 : ContinuousAt Ring.inverse (K x).det := by
      rw [Ring.inverse_eq_inv']
      exact tendsto_inv₀ hdet.ne_zero
    exact (continuousAt_matrix_inv (K x) h0).comp hcont
  -- near `x` the matrix stays invertible
  have hev : ∀ᶠ v in 𝓝 x, IsUnit (K v).det := by
    have hdc : ContinuousAt (fun v => (K v).det) x :=
      (continuous_id.matrix_det).continuousAt.comp hcont
    filter_upwards [hdc.eventually_ne hdet.ne_zero] with v hv
    exact isUnit_iff_ne_zero.2 hv
  -- the slopes of the entries of `K`
  have hS : Tendsto (fun v => (v - x)⁻¹ • (K v - K x)) (𝓝[≠] x) (𝓝 K') := by
    refine tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun q => ?_
    exact hasDerivAt_iff_tendsto_slope.1 (hK p q)
  have hT : Tendsto (fun v => -((K v)⁻¹ * ((v - x)⁻¹ • (K v - K x)) * (K x)⁻¹)) (𝓝[≠] x)
      (𝓝 (-((K x)⁻¹ * K' * (K x)⁻¹))) :=
    (((hinv.tendsto.mono_left nhdsWithin_le_nhds).mul hS).mul tendsto_const_nhds).neg
  have hTij := ((continuous_id.matrix_elem i j).tendsto _).comp hT
  rw [hasDerivAt_iff_tendsto_slope]
  refine hTij.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hev] with v hv
  -- `K(v)⁻¹ - K(x)⁻¹ = -K(v)⁻¹ (K v - K x) K(x)⁻¹`
  have hres : (K v)⁻¹ - (K x)⁻¹ = -((K v)⁻¹ * (K v - K x) * (K x)⁻¹) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ hv, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one, neg_sub]
  have hmat : (v - x)⁻¹ • ((K v)⁻¹ - (K x)⁻¹) =
      -((K v)⁻¹ * ((v - x)⁻¹ • (K v - K x)) * (K x)⁻¹) := by
    rw [hres, Matrix.mul_smul, Matrix.smul_mul, smul_neg]
  have h1 : slope (fun v => (K v)⁻¹ i j) x v = ((v - x)⁻¹ • ((K v)⁻¹ - (K x)⁻¹)) i j := rfl
  rw [h1, hmat]
  rfl

end Derivatives

/-! ## A rotation of an internal label at one index -/

section Rotation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- The kernel `1 - z T` on the indices together with the `k` values of an internal label, in which every
arrival at the index `c` is rotated by `1 + D`. -/
noncomputable def insertionKernel (T : Matrix ι ι ℂ) (z : ℂ) (c : ι) (D : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (ι × Fin k) (ι × Fin k) ℂ :=
  1 - z • Matrix.kroneckerMap (· * ·) T 1 -
    z • (Matrix.kroneckerMap (· * ·) (Matrix.single c c 1) D * Matrix.kroneckerMap (· * ·) T 1)

/-- The Kronecker product is additive in its first factor. -/
theorem sub_kronecker_left {l m n p : Type*} (A B : Matrix l m ℂ) (C : Matrix n p ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨i, i'⟩ ⟨j, j'⟩
  simp only [Matrix.kronecker_apply, Matrix.sub_apply, sub_mul]

/-- The kernel in the form of Kronecker products. -/
theorem insertionKernel_eq (T : Matrix ι ι ℂ) (z : ℂ) (c : ι) (D : Matrix (Fin k) (Fin k) ℂ) :
    insertionKernel T z c D =
      (1 - z • T) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) - (z • (Matrix.single c c 1 * T)) ⊗ₖ D := by
  rw [insertionKernel, sub_kronecker_left, Matrix.one_kronecker_one, Matrix.smul_kronecker,
    Matrix.smul_kronecker, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- `E M E = M_cc E` for the elementary matrix `E` at `(c, c)`. -/
theorem single_mul_mul_single (c : ι) (M : Matrix ι ι ℂ) :
    Matrix.single c c (1 : ℂ) * M * Matrix.single c c 1 = M c c • Matrix.single c c 1 := by
  ext i j
  by_cases hi : i = c
  · subst hi
    by_cases hj : j = i
    · subst hj
      simp [Matrix.mul_apply, Matrix.single]
    · simp [Matrix.mul_apply, Matrix.single, Ne.symm hj]
  · simp [Matrix.mul_apply, Matrix.single, Ne.symm hi]

/-- `(A E M)_ba = A_bc M_ca` for the elementary matrix `E` at `(c, c)`. -/
theorem mul_single_mul_apply (c b a : ι) (A M : Matrix ι ι ℂ) :
    (A * Matrix.single c c (1 : ℂ) * M) b a = A b c * M c a := by
  have h : A * Matrix.single c c (1 : ℂ) = Matrix.of fun i j => if j = c then A i c else 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    by_cases hj : j = c
    · subst hj
      simp
    · simp [hj, Ne.symm hj]
  rw [h, Matrix.mul_apply]
  simp

/-- `(1 - λ D)⁻¹ D` solves `Q = D + λ D Q`. -/
theorem inv_mul_solves (D : Matrix (Fin k) (Fin k) ℂ) (lam : ℂ) (h : IsUnit (1 - lam • D)) :
    (1 - lam • D)⁻¹ * D - D - lam • (D * ((1 - lam • D)⁻¹ * D)) = 0 := by
  have hUU : (1 - lam • D) * (1 - lam • D)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 h)
  have h1 : (1 - lam • D) * ((1 - lam • D)⁻¹ * D) = D := by
    rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul] at h1
  rw [sub_right_comm, h1, sub_self]

/-- `D` commutes with `(1 - λ D)⁻¹`. -/
theorem inv_mul_comm_self (D : Matrix (Fin k) (Fin k) ℂ) (lam : ℂ) (h : IsUnit (1 - lam • D)) :
    (1 - lam • D)⁻¹ * D = D * (1 - lam • D)⁻¹ := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 h
  have hc : D * (1 - lam • D) = (1 - lam • D) * D := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul]
  calc (1 - lam • D)⁻¹ * D = (1 - lam • D)⁻¹ * D * ((1 - lam • D) * (1 - lam • D)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hd, Matrix.mul_one]
    _ = (1 - lam • D)⁻¹ * (D * (1 - lam • D)) * (1 - lam • D)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = (1 - lam • D)⁻¹ * ((1 - lam • D) * D) * (1 - lam • D)⁻¹ := by rw [hc]
    _ = D * (1 - lam • D)⁻¹ := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.one_mul]

/-- The candidate inverse of the kernel with the rotation is a right inverse. -/
theorem insertionKernel_mul (T : Matrix ι ι ℂ) (z : ℂ) (c : ι) (D : Matrix (Fin k) (Fin k) ℂ)
    (hK : IsUnit (1 - z • T)) (hD : IsUnit (1 - ((1 - z • T)⁻¹ c c - 1) • D)) :
    insertionKernel T z c D *
        ((1 - z • T)⁻¹ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) +
          ((1 - z • T)⁻¹ * Matrix.single c c 1 * ((1 - z • T)⁻¹ - 1)) ⊗ₖ
            ((1 - ((1 - z • T)⁻¹ c c - 1) • D)⁻¹ * D)) = 1 := by
  have hG1 : (1 - z • T) * (1 - z • T)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hK)
  have hQ := inv_mul_solves D ((1 - z • T)⁻¹ c c - 1) hD
  rw [insertionKernel_eq]
  generalize (1 - z • T)⁻¹ = G at hG1 hQ ⊢
  generalize (1 - (G c c - 1) • D)⁻¹ * D = Q at hQ ⊢
  -- `z T G = G - 1`
  have hzTG : z • T * G = G - 1 := by
    have h := hG1
    rw [Matrix.sub_mul, Matrix.one_mul] at h
    calc z • T * G = G - (G - z • T * G) := by abel
      _ = G - 1 := by rw [h]
  have hEzTG : z • (Matrix.single c c 1 * T) * G = Matrix.single c c 1 * (G - 1) := by
    rw [Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_smul, ← Matrix.smul_mul, hzTG]
  have t2 : (1 - z • T) * (G * Matrix.single c c 1 * (G - 1)) = Matrix.single c c 1 * (G - 1) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hG1, Matrix.one_mul]
  have t4 : z • (Matrix.single c c 1 * T) * (G * Matrix.single c c 1 * (G - 1)) =
      (G c c - 1) • (Matrix.single c c 1 * (G - 1)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hEzTG, single_mul_mul_single, Matrix.smul_mul,
      Matrix.sub_apply, Matrix.one_apply_eq]
  rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hG1, t2, hEzTG,
    t4, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_kronecker_one]
  ext ⟨p, i⟩ ⟨q, j⟩
  have hQij := congrFun (congrFun hQ i) j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hQij
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination ((Matrix.single c c (1 : ℂ) * (G - 1) : Matrix ι ι ℂ) p q) * hQij

/-- **A rotation at one index.** If `1 - (G_cc - 1) D` is invertible, `G = (1 - z T)⁻¹`, the kernel with
every arrival at `c` rotated by `1 + D` is invertible, and the block of its inverse between `b` and `a`
is `G_ba + G_bc (G - 1)_ca D (1 - (G_cc - 1) D)⁻¹`. -/
theorem insertion (T : Matrix ι ι ℂ) (z : ℂ) (c : ι) (D : Matrix (Fin k) (Fin k) ℂ)
    (hK : IsUnit (1 - z • T)) (hD : IsUnit (1 - ((1 - z • T)⁻¹ c c - 1) • D)) :
    IsUnit (insertionKernel T z c D) ∧
      ∀ (b a : ι) (i j : Fin k),
        (insertionKernel T z c D)⁻¹ (b, i) (a, j) =
          (1 - z • T)⁻¹ b a * (if i = j then 1 else 0) +
            (1 - z • T)⁻¹ b c * ((1 - z • T)⁻¹ - 1) c a *
              (D * (1 - ((1 - z • T)⁻¹ c c - 1) • D)⁻¹) i j := by
  have h := insertionKernel_mul T z c D hK hD
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse h),
    fun b a i j => ?_⟩
  rw [Matrix.inv_eq_right_inv h, Matrix.add_apply, Matrix.kronecker_apply, Matrix.kronecker_apply,
    Matrix.one_apply, mul_single_mul_apply, inv_mul_comm_self D _ hD]

/-- For `a ≠ c` the factor `(G - 1)_ca` is `G_ca`. -/
theorem insertion_factor (T : Matrix ι ι ℂ) (z : ℂ) {c a : ι} (hac : a ≠ c) :
    ((1 - z • T)⁻¹ - 1) c a = (1 - z • T)⁻¹ c a := by
  rw [Matrix.sub_apply, Matrix.one_apply_ne (Ne.symm hac), sub_zero]

/-- The control: with no rotation the kernel is the kernel without insertion, and the block of its
inverse is `G_ba`. -/
theorem insertion_zero (T : Matrix ι ι ℂ) (z : ℂ) (c : ι) (hK : IsUnit (1 - z • T)) :
    insertionKernel T z c (0 : Matrix (Fin k) (Fin k) ℂ) = 1 - z • Matrix.kroneckerMap (· * ·) T 1 ∧
      ∀ (b a : ι) (i j : Fin k),
        (insertionKernel T z c (0 : Matrix (Fin k) (Fin k) ℂ))⁻¹ (b, i) (a, j) =
          (1 - z • T)⁻¹ b a * (if i = j then 1 else 0) := by
  refine ⟨?_, fun b a i j => ?_⟩
  · rw [insertionKernel]
    have h0 : Matrix.kroneckerMap (· * ·) (Matrix.single c c (1 : ℂ))
        (0 : Matrix (Fin k) (Fin k) ℂ) = 0 := Matrix.kronecker_zero _
    rw [h0, Matrix.zero_mul, smul_zero, sub_zero]
  · have hD : IsUnit (1 - ((1 - z • T)⁻¹ c c - 1) • (0 : Matrix (Fin k) (Fin k) ℂ)) := by
      rw [smul_zero, sub_zero]
      exact isUnit_one
    rw [(insertion T z c 0 hK hD).2 b a i j, Matrix.zero_mul, Matrix.zero_apply, mul_zero, add_zero]

/-- **The slope at no rotation.** For a family `D v` of rotations less one with `D 0 = 0` and the
derivative `X` at `0`, and `a ≠ c`, the block of the inverse between `b` and `a` has at `v = 0` the
derivative `G_bc G_ca X`. -/
theorem insertion_slope (T : Matrix ι ι ℂ) (z : ℂ) (c : ι) (D : ℝ → Matrix (Fin k) (Fin k) ℂ)
    (X : Matrix (Fin k) (Fin k) ℂ) (hK : IsUnit (1 - z • T)) (hD0 : D 0 = 0)
    (hD : ∀ i j, HasDerivAt (fun v => D v i j) (X i j) 0) (b a : ι) (hac : a ≠ c) (i j : Fin k) :
    HasDerivAt (fun v => (insertionKernel T z c (D v))⁻¹ (b, i) (a, j))
      ((1 - z • T)⁻¹ b c * (1 - z • T)⁻¹ c a * X i j) 0 := by
  -- the kernel, entry by entry, has the derivative `-z (E ⊗ X)(T ⊗ 1)`
  have hP : ∀ p q, HasDerivAt (fun v => (Matrix.single c c (1 : ℂ) ⊗ₖ D v) p q)
      ((Matrix.single c c (1 : ℂ) ⊗ₖ X) p q) 0 := fun p q => by
    simp only [Matrix.kroneckerMap_apply]
    exact (hD p.2 q.2).const_mul _
  have hT : ∀ p q, HasDerivAt (fun _ : ℝ => (T ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) p q)
      ((0 : Matrix (ι × Fin k) (ι × Fin k) ℂ) p q) 0 := fun p q => hasDerivAt_const _ _
  have hKd : ∀ p q, HasDerivAt (fun v => insertionKernel T z c (D v) p q)
      ((-(z • ((Matrix.single c c (1 : ℂ) ⊗ₖ X) * (T ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))))) p q) 0 := by
    intro p q
    have h := (hasDerivAt_mul_entries hP hT p q).const_mul z
    have h2 := (hasDerivAt_const (0 : ℝ) ((1 - z • (T ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))) p q)).sub h
    convert h2 using 1
    · funext v
      simp only [Pi.sub_apply, insertionKernel, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    · simp [Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply]
  -- the kernel at no rotation and its inverse
  have hG1 : (1 - z • T) * (1 - z • T)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hK)
  have hK0 : insertionKernel T z c (D 0) = (1 - z • T) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) := by
    rw [hD0, insertionKernel_eq, Matrix.kronecker_zero, sub_zero]
  have hR : (1 - z • T) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) * ((1 - z • T)⁻¹ ⊗ₖ 1) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hG1, Matrix.one_mul, Matrix.one_kronecker_one]
  have hu0 : IsUnit (insertionKernel T z c (D 0)) := by
    rw [hK0]
    exact (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse hR)
  have hinv0 : (insertionKernel T z c (D 0))⁻¹ = (1 - z • T)⁻¹ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) := by
    rw [hK0]
    exact Matrix.inv_eq_right_inv hR
  have h := hasDerivAt_inv_entries hKd hu0 (b, i) (a, j)
  have hm : (1 - z • T)⁻¹ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) *
        ((Matrix.single c c (1 : ℂ) ⊗ₖ X) * (T ⊗ₖ 1)) * ((1 - z • T)⁻¹ ⊗ₖ 1) =
      ((1 - z • T)⁻¹ * Matrix.single c c 1 * (T * (1 - z • T)⁻¹)) ⊗ₖ X := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  -- `z (T G)_ca = G_ca` for `a ≠ c`
  have hzTG : z * (T * (1 - z • T)⁻¹) c a = (1 - z • T)⁻¹ c a := by
    have e1 : z • T * (1 - z • T)⁻¹ = (1 - z • T)⁻¹ - 1 := by
      have h' := hG1
      rw [Matrix.sub_mul, Matrix.one_mul] at h'
      calc z • T * (1 - z • T)⁻¹ = (1 - z • T)⁻¹ - ((1 - z • T)⁻¹ - z • T * (1 - z • T)⁻¹) := by
            abel
        _ = (1 - z • T)⁻¹ - 1 := by rw [h']
    have e2 := congrFun (congrFun e1 c) a
    rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
      Matrix.one_apply_ne (Ne.symm hac), sub_zero] at e2
    exact e2
  have hval : (-((insertionKernel T z c (D 0))⁻¹ *
      (-(z • ((Matrix.single c c (1 : ℂ) ⊗ₖ X) * (T ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))))) *
        (insertionKernel T z c (D 0))⁻¹)) (b, i) (a, j) =
      (1 - z • T)⁻¹ b c * (1 - z • T)⁻¹ c a * X i j := by
    rw [hinv0, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_smul, Matrix.smul_mul, hm,
      Matrix.smul_apply, Matrix.kronecker_apply, mul_single_mul_apply, smul_eq_mul, ← hzTG]
    ring
  rw [← hval]
  exact h

end Rotation

/-! ## The change of a read-back -/

section ReadBack

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- **The change of a read-back.** For `H v = (B v)ᴴ (K v)⁻¹ B v`, with `K` and `B` differentiable at `0`
entry by entry and `K 0` invertible, each entry of `H` has at `0` the derivative given by
`B'ᴴ K⁻¹ B + Bᴴ K⁻¹ B' - Bᴴ K⁻¹ K' K⁻¹ B`. -/
theorem variation (K : ℝ → Matrix ι ι ℂ) (B : ℝ → Matrix ι κ ℂ) (K' : Matrix ι ι ℂ)
    (B' : Matrix ι κ ℂ) (hK : ∀ i j, HasDerivAt (fun v => K v i j) (K' i j) 0)
    (hB : ∀ i j, HasDerivAt (fun v => B v i j) (B' i j) 0) (hK0 : IsUnit (K 0)) (p q : κ) :
    HasDerivAt (fun v => ((B v)ᴴ * (K v)⁻¹ * B v) p q)
      (((B')ᴴ * (K 0)⁻¹ * B 0 + (B 0)ᴴ * (K 0)⁻¹ * B' -
        (B 0)ᴴ * (K 0)⁻¹ * K' * (K 0)⁻¹ * B 0) p q) 0 := by
  have h1 := hasDerivAt_conjTranspose_entries hB
  have h2 := hasDerivAt_inv_entries hK hK0
  have h12 := hasDerivAt_mul_entries h1 h2
  have h := hasDerivAt_mul_entries h12 hB p q
  have e : (B')ᴴ * (K 0)⁻¹ * B 0 + (B 0)ᴴ * (K 0)⁻¹ * B' - (B 0)ᴴ * (K 0)⁻¹ * K' * (K 0)⁻¹ * B 0 =
      ((B')ᴴ * (K 0)⁻¹ + (B 0)ᴴ * -((K 0)⁻¹ * K' * (K 0)⁻¹)) * B 0 + (B 0)ᴴ * (K 0)⁻¹ * B' := by
    simp only [Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  rw [e]
  exact h

section MatrixNorm

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- The change of a read-back as the derivative of the matrix `H` itself, matrices carrying the norm of
their largest entry: the same statement as `variation`. -/
theorem variation_matrix [Fintype κ] (K : ℝ → Matrix ι ι ℂ) (B : ℝ → Matrix ι κ ℂ)
    (K' : Matrix ι ι ℂ) (B' : Matrix ι κ ℂ) (hK : ∀ i j, HasDerivAt (fun v => K v i j) (K' i j) 0)
    (hB : ∀ i j, HasDerivAt (fun v => B v i j) (B' i j) 0) (hK0 : IsUnit (K 0)) :
    HasDerivAt (fun v => (B v)ᴴ * (K v)⁻¹ * B v)
      ((B')ᴴ * (K 0)⁻¹ * B 0 + (B 0)ᴴ * (K 0)⁻¹ * B' -
        (B 0)ᴴ * (K 0)⁻¹ * K' * (K 0)⁻¹ * B 0) 0 :=
  hasDerivAt_pi.2 fun p => hasDerivAt_pi.2 fun q => variation K B K' B' hK hB hK0 p q

end MatrixNorm

/-- With `K = c - A` the last term of the change is `+ Bᴴ K⁻¹ A' K⁻¹ B`. -/
theorem variation_shift (c : ℂ) (A : ℝ → Matrix ι ι ℂ) (B : ℝ → Matrix ι κ ℂ) (A' : Matrix ι ι ℂ)
    (B' : Matrix ι κ ℂ) (hA : ∀ i j, HasDerivAt (fun v => A v i j) (A' i j) 0)
    (hB : ∀ i j, HasDerivAt (fun v => B v i j) (B' i j) 0) (hK0 : IsUnit (c • 1 - A 0)) (p q : κ) :
    HasDerivAt (fun v => ((B v)ᴴ * (c • 1 - A v)⁻¹ * B v) p q)
      (((B')ᴴ * (c • 1 - A 0)⁻¹ * B 0 + (B 0)ᴴ * (c • 1 - A 0)⁻¹ * B' +
        (B 0)ᴴ * (c • 1 - A 0)⁻¹ * A' * (c • 1 - A 0)⁻¹ * B 0) p q) 0 := by
  have hK : ∀ i j, HasDerivAt (fun v => (c • (1 : Matrix ι ι ℂ) - A v) i j) ((-A') i j) 0 := by
    intro i j
    have h := (hasDerivAt_const (0 : ℝ) ((c • (1 : Matrix ι ι ℂ)) i j)).sub (hA i j)
    convert h using 1
    · funext v
      simp only [Pi.sub_apply, Matrix.sub_apply]
    · simp only [Matrix.neg_apply, zero_sub]
  have h := variation (fun v => c • 1 - A v) B (-A') B' hK hB hK0 p q
  convert h using 1
  simp only [Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add]

/-- **A change of names.** A unitary change `g` of the representation at every index and `u` at the end
conjugates the read-back in the representation of its own end only. -/
theorem change_of_names [Fintype κ] [DecidableEq κ] (g : Matrix ι ι ℂ) (u : Matrix κ κ ℂ)
    (hg1 : gᴴ * g = 1) (hg2 : g * gᴴ = 1) (hu1 : uᴴ * u = 1) (hu2 : u * uᴴ = 1)
    (K : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (hK : IsUnit K) :
    (g * B * uᴴ)ᴴ * (g * K * gᴴ)⁻¹ * (g * B * uᴴ) = u * (Bᴴ * K⁻¹ * B) * uᴴ := by
  have hKK : K * K⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hK)
  have hinv : (g * K * gᴴ)⁻¹ = g * K⁻¹ * gᴴ := by
    apply Matrix.inv_eq_right_inv
    calc g * K * gᴴ * (g * K⁻¹ * gᴴ) = g * K * (gᴴ * g) * K⁻¹ * gᴴ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hg1, Matrix.mul_one, Matrix.mul_assoc g K K⁻¹, hKK, Matrix.mul_one, hg2]
  rw [hinv, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hgg : ∀ X : Matrix ι κ ℂ, gᴴ * (g * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hg1, Matrix.one_mul]
  simp only [Matrix.mul_assoc, hgg]

/-- The change of names holds also when `K` is not invertible: both sides are then zero. -/
theorem change_of_names_of_not_isUnit [Fintype κ] [DecidableEq κ] (g : Matrix ι ι ℂ)
    (u : Matrix κ κ ℂ) (hg1 : gᴴ * g = 1) (K : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (hK : ¬ IsUnit K) :
    (g * B * uᴴ)ᴴ * (g * K * gᴴ)⁻¹ * (g * B * uᴴ) = u * (Bᴴ * K⁻¹ * B) * uᴴ := by
  have hdet : ¬ IsUnit (g * K * gᴴ).det := by
    intro h
    apply hK
    rw [Matrix.isUnit_iff_isUnit_det]
    have h' : (g * K * gᴴ).det = K.det * (gᴴ * g).det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
      ring
    rw [h', hg1, Matrix.det_one, mul_one] at h
    exact h
  have hK' : ¬ IsUnit K.det := fun h => hK ((Matrix.isUnit_iff_isUnit_det _).2 h)
  rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet, Matrix.nonsing_inv_apply_not_isUnit _ hK']
  simp

end ReadBack

/-! ## A matrix bordered by one row and one column -/

section Bordered

variable {𝕜 : Type*} [Field 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The candidate inverse of the bordered matrix is a right inverse (the corners written with
`Matrix.of`). -/
theorem bordered_mul (N : Matrix ι ι 𝕜) (hN : IsUnit N) (x y : ι → 𝕜) (α w σ : 𝕜) (hσ : σ ≠ 0)
    (hσdef : σ = α - w ^ 2 * (y ⬝ᵥ (N⁻¹ *ᵥ x))) :
    Matrix.fromBlocks (Matrix.of fun _ _ : Unit => α) (Matrix.replicateRow Unit (w • y))
        (Matrix.replicateCol Unit (w • x)) N *
      Matrix.fromBlocks (Matrix.of fun _ _ : Unit => σ⁻¹)
        (Matrix.replicateRow Unit (-(w / σ) • (y ᵥ* N⁻¹)))
        (Matrix.replicateCol Unit (-(w / σ) • (N⁻¹ *ᵥ x)))
        (N⁻¹ + (w ^ 2 / σ) • Matrix.vecMulVec (N⁻¹ *ᵥ x) (y ᵥ* N⁻¹)) = 1 := by
  have hd : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det _).1 hN
  have hNN : N * N⁻¹ = 1 := Matrix.mul_nonsing_inv _ hd
  have sNx : ∀ i, ∑ l, N i l * (N⁻¹ *ᵥ x) l = x i := fun i => by
    have h := congrFun (show N *ᵥ (N⁻¹ *ᵥ x) = x by
      rw [Matrix.mulVec_mulVec, hNN, Matrix.one_mulVec]) i
    exact h
  have sNN : ∀ i j, ∑ l, N i l * N⁻¹ l j = (1 : Matrix ι ι 𝕜) i j := fun i j => by
    rw [← Matrix.mul_apply, hNN]
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨⟩ ⟨⟩
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.replicateRow_apply,
      Matrix.replicateCol_apply, Pi.smul_apply, smul_eq_mul, Matrix.one_apply_eq, Matrix.of_apply,
      Finset.univ_unique, Finset.sum_singleton]
    have hs : ∑ l, w * y l * (-(w / σ) * (N⁻¹ *ᵥ x) l) = -(w ^ 2 / σ) * (y ⬝ᵥ (N⁻¹ *ᵥ x)) := by
      calc ∑ l, w * y l * (-(w / σ) * (N⁻¹ *ᵥ x) l)
          = ∑ l, -(w ^ 2 / σ) * (y l * (N⁻¹ *ᵥ x) l) :=
            Finset.sum_congr rfl fun l _ => by ring
        _ = -(w ^ 2 / σ) * (y ⬝ᵥ (N⁻¹ *ᵥ x)) := by rw [← Finset.mul_sum]; rfl
    rw [hs]
    calc α * σ⁻¹ + -(w ^ 2 / σ) * (y ⬝ᵥ (N⁻¹ *ᵥ x)) = (α - w ^ 2 * (y ⬝ᵥ (N⁻¹ *ᵥ x))) * σ⁻¹ := by
          ring
      _ = 1 := by rw [← hσdef, mul_inv_cancel₀ hσ]
  · ext ⟨⟩ j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.replicateRow_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply, Matrix.of_apply,
      Finset.univ_unique, Finset.sum_singleton]
    have hs : ∑ l, w * y l * (N⁻¹ l j + w ^ 2 / σ * ((N⁻¹ *ᵥ x) l * (y ᵥ* N⁻¹) j)) =
        w * (y ᵥ* N⁻¹) j + w ^ 3 / σ * (y ᵥ* N⁻¹) j * (y ⬝ᵥ (N⁻¹ *ᵥ x)) := by
      calc ∑ l, w * y l * (N⁻¹ l j + w ^ 2 / σ * ((N⁻¹ *ᵥ x) l * (y ᵥ* N⁻¹) j))
          = ∑ l, (w * (y l * N⁻¹ l j) + w ^ 3 / σ * (y ᵥ* N⁻¹) j * (y l * (N⁻¹ *ᵥ x) l)) :=
            Finset.sum_congr rfl fun l _ => by ring
        _ = w * ∑ l, y l * N⁻¹ l j + w ^ 3 / σ * (y ᵥ* N⁻¹) j * ∑ l, y l * (N⁻¹ *ᵥ x) l := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ = w * (y ᵥ* N⁻¹) j + w ^ 3 / σ * (y ᵥ* N⁻¹) j * (y ⬝ᵥ (N⁻¹ *ᵥ x)) := rfl
    rw [hs]
    calc α * (-(w / σ) * (y ᵥ* N⁻¹) j) +
          (w * (y ᵥ* N⁻¹) j + w ^ 3 / σ * (y ᵥ* N⁻¹) j * (y ⬝ᵥ (N⁻¹ *ᵥ x)))
        = w * (y ᵥ* N⁻¹) j * (1 - (α - w ^ 2 * (y ⬝ᵥ (N⁻¹ *ᵥ x))) * σ⁻¹) := by ring
      _ = 0 := by rw [← hσdef, mul_inv_cancel₀ hσ, sub_self, mul_zero]
  · ext i ⟨⟩
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.replicateCol_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.zero_apply, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton]
    have hs : ∑ l, N i l * (-(w / σ) * (N⁻¹ *ᵥ x) l) = -(w / σ) * x i := by
      calc ∑ l, N i l * (-(w / σ) * (N⁻¹ *ᵥ x) l) = ∑ l, -(w / σ) * (N i l * (N⁻¹ *ᵥ x) l) :=
            Finset.sum_congr rfl fun l _ => by ring
        _ = -(w / σ) * x i := by rw [← Finset.mul_sum, sNx]
    rw [hs]
    ring
  · ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Finset.univ_unique, Finset.sum_singleton]
    have hs : ∑ l, N i l * (N⁻¹ l j + w ^ 2 / σ * ((N⁻¹ *ᵥ x) l * (y ᵥ* N⁻¹) j)) =
        (1 : Matrix ι ι 𝕜) i j + w ^ 2 / σ * (y ᵥ* N⁻¹) j * x i := by
      calc ∑ l, N i l * (N⁻¹ l j + w ^ 2 / σ * ((N⁻¹ *ᵥ x) l * (y ᵥ* N⁻¹) j))
          = ∑ l, (N i l * N⁻¹ l j + w ^ 2 / σ * (y ᵥ* N⁻¹) j * (N i l * (N⁻¹ *ᵥ x) l)) :=
            Finset.sum_congr rfl fun l _ => by ring
        _ = ∑ l, N i l * N⁻¹ l j + w ^ 2 / σ * (y ᵥ* N⁻¹) j * ∑ l, N i l * (N⁻¹ *ᵥ x) l := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ = (1 : Matrix ι ι 𝕜) i j + w ^ 2 / σ * (y ᵥ* N⁻¹) j * x i := by rw [sNN, sNx]
    rw [hs]
    ring

/-- The bordered matrix over any field: it is invertible, and the block of its inverse on the old
indices is `N⁻¹ + (w²/σ) (N⁻¹ x)(y N⁻¹)`, `σ = α - w² y N⁻¹ x`. -/
theorem added_response_field (N : Matrix ι ι 𝕜) (hN : IsUnit N) (x y : ι → 𝕜) (α w : 𝕜)
    (hσ : α - w ^ 2 * (y ⬝ᵥ (N⁻¹ *ᵥ x)) ≠ 0) :
    IsUnit (Matrix.fromBlocks (fun _ _ : Unit => α) (Matrix.replicateRow Unit (w • y))
        (Matrix.replicateCol Unit (w • x)) N) ∧
      (Matrix.fromBlocks (fun _ _ : Unit => α) (Matrix.replicateRow Unit (w • y))
          (Matrix.replicateCol Unit (w • x)) N)⁻¹.toBlocks₂₂ =
        N⁻¹ + (w ^ 2 / (α - w ^ 2 * (y ⬝ᵥ (N⁻¹ *ᵥ x)))) •
          Matrix.vecMulVec (N⁻¹ *ᵥ x) (y ᵥ* N⁻¹) := by
  have h := bordered_mul N hN x y α w _ hσ rfl
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse h),
    congrArg Matrix.toBlocks₂₂ (Matrix.inv_eq_right_inv h)⟩

end Bordered

/-- **The added response.** For an invertible `N` and `σ = α - w² y N⁻¹ x ≠ 0`, the matrix bordered by
the row `w y` and the column `w x` with the corner `α` is invertible, and the block of its inverse on
the old indices is `N⁻¹ + (w²/σ) (N⁻¹ x)(y N⁻¹)`. -/
theorem added_response {ι : Type*} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι ℂ) (hN : IsUnit N)
    (x y : ι → ℂ) (α w : ℂ) (hσ : α - w ^ 2 * (y ⬝ᵥ (N⁻¹ *ᵥ x)) ≠ 0) :
    IsUnit (Matrix.fromBlocks (fun _ _ : Unit => α) (Matrix.replicateRow Unit (w • y))
        (Matrix.replicateCol Unit (w • x)) N) ∧
      (Matrix.fromBlocks (fun _ _ : Unit => α) (Matrix.replicateRow Unit (w • y))
          (Matrix.replicateCol Unit (w • x)) N)⁻¹.toBlocks₂₂ =
        N⁻¹ + (w ^ 2 / (α - w ^ 2 * (y ⬝ᵥ (N⁻¹ *ᵥ x)))) •
          Matrix.vecMulVec (N⁻¹ *ᵥ x) (y ᵥ* N⁻¹) :=
  added_response_field N hN x y α w hσ

/-! ## A third source on the sixteen joint outcomes -/

section ThirdSource

open Problem.Graph

/-- The Laplacian of the graph of the sixteen joint outcomes over the reals, `L = 5 - A`. -/
noncomputable def laplacian : Matrix Vtx Vtx ℝ := (5 : ℝ) • (1 : Matrix Vtx Vtx ℝ) - G.adjMatrix ℝ

/-- It is the Laplacian of the rest energy, read in the reals. -/
theorem laplacian_eq_map : laplacian = RestEnergy.laplacian.map (fun q : ℚ => (q : ℝ)) := by
  ext S T
  simp only [laplacian, RestEnergy.laplacian, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, SimpleGraph.adjMatrix_apply, smul_eq_mul]
  split_ifs <;> norm_num

theorem adjMatrix_real (S T : Vtx) : G.adjMatrix ℝ S T = ((G.adjMatrix ℤ S T : ℤ) : ℝ) := by
  rw [SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

/-- `A² = 3 - 2 A + 2 J` over the reals (`RestEnergy.adj_sq_int`). -/
theorem adj_sq_real (S U : Vtx) :
    ∑ T, G.adjMatrix ℝ S T * G.adjMatrix ℝ T U =
      3 * (if S = U then 1 else 0) - 2 * G.adjMatrix ℝ S U + 2 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (RestEnergy.adj_sq_int S U)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_ofNat, Int.cast_ite,
    Int.cast_one, Int.cast_zero, ← adjMatrix_real] at h
  exact h

/-- Five lines at each joint outcome. -/
theorem adj_row_sum_int : ∀ S : Vtx, ∑ T, G.adjMatrix ℤ S T = 5 := by
  decide +kernel

theorem adj_row_sum (S : Vtx) : ∑ T, G.adjMatrix ℝ S T = 5 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (adj_row_sum_int S)
  simp only [Int.cast_sum, Int.cast_ofNat, ← adjMatrix_real] at h
  exact h

/-- The matrix with every entry one. -/
noncomputable def ones : Matrix Vtx Vtx ℝ := Matrix.of fun _ _ => 1

theorem adj_mul_adj : G.adjMatrix ℝ * G.adjMatrix ℝ =
    (3 : ℝ) • (1 : Matrix Vtx Vtx ℝ) - (2 : ℝ) • G.adjMatrix ℝ + (2 : ℝ) • ones := by
  ext S U
  rw [Matrix.mul_apply, adj_sq_real]
  simp only [ones, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.of_apply, smul_eq_mul, mul_one]

theorem adj_mul_ones : G.adjMatrix ℝ * ones = (5 : ℝ) • ones := by
  ext S U
  simp only [Matrix.mul_apply, ones, Matrix.of_apply, mul_one, Matrix.smul_apply, smul_eq_mul]
  exact adj_row_sum S

theorem ones_mulVec_of_sum_zero (y : Vtx → ℝ) (hy : ∑ S, y S = 0) : ones *ᵥ y = 0 := by
  funext S
  simp only [ones, Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul, Pi.zero_apply]
  exact hy

theorem laplacian_sub_eq (s : ℝ) :
    laplacian - s • (1 : Matrix Vtx Vtx ℝ) = (5 - s) • (1 : Matrix Vtx Vtx ℝ) - G.adjMatrix ℝ := by
  rw [laplacian, sub_smul]
  abel

/-- The inverse of `L - s` in closed form. -/
noncomputable def resolvent (s : ℝ) : Matrix Vtx Vtx ℝ :=
  ((4 - s) * (8 - s))⁻¹ • ((7 - s) • (1 : Matrix Vtx Vtx ℝ) + G.adjMatrix ℝ - (2 / s) • ones)

theorem laplacian_sub_mul_resolvent (s : ℝ) (h0 : s ≠ 0) (h4 : s ≠ 4) (h8 : s ≠ 8) :
    (laplacian - s • (1 : Matrix Vtx Vtx ℝ)) * resolvent s = 1 := by
  have h4' : (4 : ℝ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm h4)
  have h8' : (8 : ℝ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm h8)
  rw [laplacian_sub_eq, resolvent, Matrix.mul_smul]
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, adj_mul_adj, adj_mul_ones]
  ext S U
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, ones,
    Matrix.of_apply, smul_eq_mul]
  split_ifs <;> field_simp <;> ring

/-- **The inverse of `L - s`**: `((7 - s) + A - (2/s) J)/((4 - s)(8 - s))` for `s ≠ 0, 4, 8`. -/
theorem inv_laplacian_sub (s : ℝ) (h0 : s ≠ 0) (h4 : s ≠ 4) (h8 : s ≠ 8) :
    (laplacian - s • (1 : Matrix Vtx Vtx ℝ))⁻¹ = resolvent s :=
  Matrix.inv_eq_right_inv (laplacian_sub_mul_resolvent s h0 h4 h8)

/-- On the vectors of sum zero, `(L - s)⁻¹ y = ((7 - s) y + A y)/((4 - s)(8 - s))`. -/
theorem inv_mulVec_of_sum_zero (s : ℝ) (h0 : s ≠ 0) (h4 : s ≠ 4) (h8 : s ≠ 8) (y : Vtx → ℝ)
    (hy : ∑ S, y S = 0) :
    (laplacian - s • (1 : Matrix Vtx Vtx ℝ))⁻¹ *ᵥ y =
      ((4 - s) * (8 - s))⁻¹ • ((7 - s) • y + G.adjMatrix ℝ *ᵥ y) := by
  rw [inv_laplacian_sub s h0 h4 h8, resolvent, Matrix.smul_mulVec, Matrix.sub_mulVec,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    ones_mulVec_of_sum_zero y hy, smul_zero, sub_zero]

/-- On a vector of sum zero, `(L - s)((7 - s) y + A y) = (4 - s)(8 - s) y` for every real `s`: the field of
a source (`RestEnergy.resolvent_source`). -/
theorem laplacian_resolvent_identity (s : ℝ) (y : Vtx → ℝ) (hy : ∑ S, y S = 0) :
    (laplacian - s • (1 : Matrix Vtx Vtx ℝ)) *ᵥ ((7 - s) • y + G.adjMatrix ℝ *ᵥ y) =
      ((4 - s) * (8 - s)) • y := by
  have hA2 : G.adjMatrix ℝ *ᵥ (G.adjMatrix ℝ *ᵥ y) =
      (3 : ℝ) • y - (2 : ℝ) • (G.adjMatrix ℝ *ᵥ y) := by
    rw [Matrix.mulVec_mulVec, adj_mul_adj, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ones_mulVec_of_sum_zero y hy,
      smul_zero, add_zero]
  rw [laplacian_sub_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_smul, hA2]
  funext S
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The response between two sources: `H x y = x · (L - s)⁻¹ y`. -/
noncomputable def response (x y : Vtx → ℝ) (s : ℝ) : ℝ :=
  x ⬝ᵥ ((laplacian - s • (1 : Matrix Vtx Vtx ℝ))⁻¹ *ᵥ y)

/-- The response between two sources that share one end, `d(s) = (7 - s)/((4 - s)(8 - s))`. -/
noncomputable def sharedResponse (s : ℝ) : ℝ := (7 - s) / ((4 - s) * (8 - s))

/-- Twice the shared response is the response `H_b` of the rest energy. -/
theorem two_sharedResponse (s : ℝ) (h4 : s ≠ 4) (h8 : s ≠ 8) :
    2 * sharedResponse s = RestEnergy.response s := by
  rw [RestEnergy.response_eq s h4 h8, sharedResponse]
  ring

theorem response_of_sum_zero (x y : Vtx → ℝ) (s : ℝ) (h0 : s ≠ 0) (h4 : s ≠ 4) (h8 : s ≠ 8)
    (hy : ∑ S, y S = 0) :
    response x y s = ((7 - s) * (x ⬝ᵥ y) + x ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)) / ((4 - s) * (8 - s)) := by
  rw [response, inv_mulVec_of_sum_zero s h0 h4 h8 y hy, dotProduct_smul, dotProduct_add,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, div_eq_inv_mul]

/-- The joint outcome on the lines `0` and `1`. -/
def v01 : Vtx := ⟨{0, 1}, by decide⟩

/-- The joint outcome on the lines `0` and `2`. -/
def v02 : Vtx := ⟨{0, 2}, by decide⟩

/-- The joint outcome on the lines `0` and `3`. -/
def v03 : Vtx := ⟨{0, 3}, by decide⟩

/-- The first meeting, `a = δ_{0,1} - δ_∅`. -/
noncomputable def sourceA : Vtx → ℝ := Pi.single v01 1 - Pi.single vEmpty 1

/-- The second meeting, `b = δ_{0,3} - δ_{0,2}`. -/
noncomputable def sourceB : Vtx → ℝ := Pi.single v03 1 - Pi.single v02 1

/-- The third source, `c = δ_{0,2} - δ_∅`. -/
noncomputable def sourceC : Vtx → ℝ := Pi.single v02 1 - Pi.single vEmpty 1

/-- The first meeting and the third source are sources of the rest energy, read in the reals. -/
theorem sources_eq :
    sourceA = (fun S => ((RestEnergy.source v01 S : ℚ) : ℝ)) ∧
      sourceC = (fun S => ((RestEnergy.source v02 S : ℚ) : ℝ)) := by
  constructor <;>
  · funext S
    simp only [sourceA, sourceC, RestEnergy.source, Pi.sub_apply, Pi.single_apply]
    split_ifs <;> norm_num

theorem sum_sourceA : ∑ S, sourceA S = 0 := by
  simp [sourceA, Finset.sum_sub_distrib]

theorem sum_sourceC : ∑ S, sourceC S = 0 := by
  simp [sourceC, Finset.sum_sub_distrib]

/-- The four outcomes `∅, {0,1}, {0,2}, {0,3}` are distinct and pairwise not joined. -/
theorem outcome_facts :
    v01 ≠ vEmpty ∧ v02 ≠ vEmpty ∧ v03 ≠ vEmpty ∧ v01 ≠ v02 ∧ v01 ≠ v03 ∧ v02 ≠ v03 ∧
      ¬ G.Adj v03 v01 ∧ ¬ G.Adj v03 vEmpty ∧ ¬ G.Adj v02 v01 ∧ ¬ G.Adj v02 vEmpty ∧
      ¬ G.Adj v03 v02 ∧ ¬ G.Adj v02 v02 ∧ ¬ G.Adj vEmpty v01 ∧ ¬ G.Adj vEmpty vEmpty ∧
      ¬ G.Adj vEmpty v02 := by
  decide +kernel

theorem delta_dot (P Q R S : Vtx) :
    (Pi.single P 1 - Pi.single Q 1 : Vtx → ℝ) ⬝ᵥ (Pi.single R 1 - Pi.single S 1) =
      ((Pi.single R 1 : Vtx → ℝ) P - (Pi.single S 1 : Vtx → ℝ) P) -
        ((Pi.single R 1 : Vtx → ℝ) Q - (Pi.single S 1 : Vtx → ℝ) Q) := by
  rw [sub_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul]
  simp only [Pi.sub_apply]

theorem delta_dot_adj (P Q R S : Vtx) :
    (Pi.single P 1 - Pi.single Q 1 : Vtx → ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (Pi.single R 1 - Pi.single S 1)) =
      (G.adjMatrix ℝ P R - G.adjMatrix ℝ P S) - (G.adjMatrix ℝ Q R - G.adjMatrix ℝ Q S) := by
  rw [sub_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul, Matrix.mulVec_sub]
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct_single, mul_one]

theorem dot_values :
    sourceB ⬝ᵥ sourceA = 0 ∧ sourceB ⬝ᵥ sourceC = -1 ∧ sourceC ⬝ᵥ sourceA = 1 ∧
      sourceC ⬝ᵥ sourceC = 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := outcome_facts
  simp only [sourceA, sourceB, sourceC, delta_dot, Pi.single_apply]
  simp [h1, h2, h3, h4, h5, h6, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm]
  norm_num

theorem dot_adj_values :
    sourceB ⬝ᵥ (G.adjMatrix ℝ *ᵥ sourceA) = 0 ∧ sourceB ⬝ᵥ (G.adjMatrix ℝ *ᵥ sourceC) = 0 ∧
      sourceC ⬝ᵥ (G.adjMatrix ℝ *ᵥ sourceA) = 0 ∧ sourceC ⬝ᵥ (G.adjMatrix ℝ *ᵥ sourceC) = 0 := by
  obtain ⟨-, -, -, -, -, -, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := outcome_facts
  simp only [sourceA, sourceB, sourceC, delta_dot_adj, SimpleGraph.adjMatrix_apply]
  simp [a1, a2, a3, a4, a5, a6, a7, a8, a9]

/-- **The four responses between the three sources.** For `s ≠ 0, 4, 8`:
`H_ba = 0`, `H_bc = -d`, `H_ca = d`, `H_cc = 2 d`. -/
theorem third_source_values (s : ℝ) (h0 : s ≠ 0) (h4 : s ≠ 4) (h8 : s ≠ 8) :
    response sourceB sourceA s = 0 ∧ response sourceB sourceC s = -sharedResponse s ∧
      response sourceC sourceA s = sharedResponse s ∧
      response sourceC sourceC s = 2 * sharedResponse s := by
  obtain ⟨d1, d2, d3, d4⟩ := dot_values
  obtain ⟨e1, e2, e3, e4⟩ := dot_adj_values
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [response_of_sum_zero _ _ s h0 h4 h8 sum_sourceA, d1, e1]
    simp
  · rw [response_of_sum_zero _ _ s h0 h4 h8 sum_sourceC, d2, e2, sharedResponse]
    ring
  · rw [response_of_sum_zero _ _ s h0 h4 h8 sum_sourceA, d3, e3, sharedResponse]
    ring
  · rw [response_of_sum_zero _ _ s h0 h4 h8 sum_sourceC, d4, e4, sharedResponse]
    ring

/-- `L - s` is singular at `s = 0, 4, 8`, and its inverse is then zero. -/
theorem inv_laplacian_sub_singular (s : ℝ) (hs : s = 0 ∨ s = 4 ∨ s = 8) :
    (laplacian - s • (1 : Matrix Vtx Vtx ℝ))⁻¹ = 0 := by
  apply Matrix.nonsing_inv_apply_not_isUnit
  rw [isUnit_iff_ne_zero, ne_eq, not_not, ← Matrix.exists_mulVec_eq_zero_iff]
  obtain ⟨-, h2, -, -, -, -, -, -, -, -, -, a6, -, -, -⟩ := outcome_facts
  have hc2 : sourceC v02 = 1 := by simp [sourceC, Pi.single_apply, h2]
  have hAc2 : (G.adjMatrix ℝ *ᵥ sourceC) v02 = 0 := by
    have := (outcome_facts).2.2.2.2.2.2.2.2.2.1
    simp [sourceC, Matrix.mulVec_sub, Matrix.mulVec, dotProduct_single, SimpleGraph.adjMatrix_apply,
      a6, this]
  rcases hs with rfl | rfl | rfl
  · -- the constant vector
    refine ⟨fun _ => 1, fun h => by simpa using congrFun h vEmpty, ?_⟩
    funext S
    simp only [laplacian, zero_smul, sub_zero, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    simp only [Matrix.mulVec, dotProduct, mul_one]
    rw [adj_row_sum]
    norm_num
  · refine ⟨(7 - 4 : ℝ) • sourceC + G.adjMatrix ℝ *ᵥ sourceC, fun h => ?_, ?_⟩
    · have := congrFun h v02
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc2, hAc2, Pi.zero_apply] at this
      norm_num at this
    · rw [laplacian_resolvent_identity 4 sourceC sum_sourceC]
      norm_num
  · refine ⟨(7 - 8 : ℝ) • sourceC + G.adjMatrix ℝ *ᵥ sourceC, fun h => ?_, ?_⟩
    · have := congrFun h v02
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc2, hAc2, Pi.zero_apply] at this
      norm_num at this
    · rw [laplacian_resolvent_identity 8 sourceC sum_sourceC]
      norm_num

/-- The four values hold for every `s ≠ 0`: at `s = 4` and `s = 8` both sides are zero (the inverse of a
singular matrix and a division by zero are zero). -/
theorem third_source_values_of_ne_zero (s : ℝ) (h0 : s ≠ 0) :
    response sourceB sourceA s = 0 ∧ response sourceB sourceC s = -sharedResponse s ∧
      response sourceC sourceA s = sharedResponse s ∧
      response sourceC sourceC s = 2 * sharedResponse s := by
  by_cases h4 : s = 4
  · subst h4
    have hz := inv_laplacian_sub_singular 4 (Or.inr (Or.inl rfl))
    simp only [response, hz, Matrix.zero_mulVec, dotProduct_zero]
    norm_num [sharedResponse]
  by_cases h8 : s = 8
  · subst h8
    have hz := inv_laplacian_sub_singular 8 (Or.inr (Or.inr rfl))
    simp only [response, hz, Matrix.zero_mulVec, dotProduct_zero]
    norm_num [sharedResponse]
  exact third_source_values s h0 h4 h8

/-- At `s = 0` the values fail: the inverse of the singular `L` is zero while `d(0) = 7/32`. -/
theorem third_source_values_fail_at_zero :
    response sourceB sourceC 0 = 0 ∧ sharedResponse 0 = 7 / 32 ∧
      response sourceB sourceC 0 ≠ -sharedResponse 0 := by
  have hz := inv_laplacian_sub_singular 0 (Or.inl rfl)
  have h1 : response sourceB sourceC 0 = 0 := by
    simp only [response, hz, Matrix.zero_mulVec, dotProduct_zero]
  have h2 : sharedResponse 0 = 7 / 32 := by norm_num [sharedResponse]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

/-- The kernel of the sixteen joint outcomes with the third source `c` attached at the level `wo` and with
the strength `wF`: the matrix bordered by the row and the column `wF c`. -/
noncomputable def borderedKernel (wo wF s : ℝ) : Matrix (Unit ⊕ Vtx) (Unit ⊕ Vtx) ℝ :=
  Matrix.fromBlocks (fun _ _ : Unit => wo - s) (Matrix.replicateRow Unit (wF • sourceC))
    (Matrix.replicateCol Unit (wF • sourceC)) (laplacian - s • (1 : Matrix Vtx Vtx ℝ))

/-- The response between the two meetings `b` and `a` through the third source: `b` against the block of
the inverse of the bordered kernel on the sixteen outcomes, applied to `a`. -/
noncomputable def responseThrough (wo wF s : ℝ) : ℝ :=
  sourceB ⬝ᵥ ((borderedKernel wo wF s)⁻¹.toBlocks₂₂ *ᵥ sourceA)

theorem vecMulVec_mulVec_eq (u v a : Vtx → ℝ) : Matrix.vecMulVec u v *ᵥ a = (v ⬝ᵥ a) • u := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The response through the third source, for `s ≠ 0, 4, 8` and a denominator that is not zero. -/
theorem third_source_value (wo wF s : ℝ) (h0 : s ≠ 0) (h4 : s ≠ 4) (h8 : s ≠ 8)
    (hσ : wo - s - 2 * wF ^ 2 * sharedResponse s ≠ 0) :
    responseThrough wo wF s =
      -(wF ^ 2 * sharedResponse s ^ 2) / (wo - s - 2 * wF ^ 2 * sharedResponse s) := by
  obtain ⟨v1, v2, v3, v4⟩ := third_source_values s h0 h4 h8
  have hN : IsUnit (laplacian - s • (1 : Matrix Vtx Vtx ℝ)) :=
    (Matrix.isUnit_iff_isUnit_det _).2
      (Matrix.isUnit_det_of_right_inverse (laplacian_sub_mul_resolvent s h0 h4 h8))
  simp only [response] at v1 v2 v3 v4
  have hσ' : (wo - s) - wF ^ 2 *
      (sourceC ⬝ᵥ ((laplacian - s • (1 : Matrix Vtx Vtx ℝ))⁻¹ *ᵥ sourceC)) ≠ 0 := by
    rw [v4]
    convert hσ using 1
    ring
  have hblk := (added_response_field _ hN sourceC sourceC (wo - s) wF hσ').2
  rw [responseThrough, borderedKernel, hblk, v4, Matrix.add_mulVec, Matrix.smul_mulVec,
    vecMulVec_mulVec_eq, dotProduct_add, dotProduct_smul, dotProduct_smul,
    ← Matrix.dotProduct_mulVec, v1, v2, v3, smul_eq_mul, smul_eq_mul]
  rw [show wo - s - wF ^ 2 * (2 * sharedResponse s) = wo - s - 2 * wF ^ 2 * sharedResponse s by ring]
  ring

/-- At a simple zero `s₀` of the denominator the response through the third source has the residue
`wF² d(s₀)²/(1 + 2 wF² d'(s₀))`. -/
theorem third_source_residue (wo wF s₀ : ℝ) (hσ0 : wo - s₀ - 2 * wF ^ 2 * sharedResponse s₀ = 0)
    (hσ' : deriv (fun s => wo - s - 2 * wF ^ 2 * sharedResponse s) s₀ ≠ 0) :
    Tendsto (fun s => (s - s₀) * responseThrough wo wF s) (𝓝[≠] s₀)
      (𝓝 (wF ^ 2 * sharedResponse s₀ ^ 2 / (1 + 2 * wF ^ 2 * deriv sharedResponse s₀))) := by
  set σ : ℝ → ℝ := fun s => wo - s - 2 * wF ^ 2 * sharedResponse s with hσdef
  have hσs₀ : σ s₀ = 0 := hσ0
  have hσd : HasDerivAt σ (deriv σ s₀) s₀ := (differentiableAt_of_deriv_ne_zero hσ').hasDerivAt
  -- the slope of the denominator at `s₀`
  have hsl : Tendsto (fun s => (s - s₀)⁻¹ * σ s) (𝓝[≠] s₀) (𝓝 (deriv σ s₀)) := by
    refine (hasDerivAt_iff_tendsto_slope.1 hσd).congr' (Eventually.of_forall fun s => ?_)
    simp only [slope_def_module, hσs₀, sub_zero, smul_eq_mul]
  have hne : ∀ᶠ s in 𝓝[≠] s₀, σ s ≠ 0 := by
    filter_upwards [hsl.eventually_ne hσ'] with s hs h
    exact hs (by rw [h, mul_zero])
  have hp : ∀ p : ℝ, ∀ᶠ s in 𝓝[≠] s₀, s ≠ p := by
    intro p
    by_cases hp : s₀ = p
    · rw [← hp]
      exact eventually_mem_nhdsWithin.mono fun s hs => Set.mem_compl_singleton_iff.mp hs
    · exact eventually_ne_nhdsWithin hp
  -- near `s₀` the response is `-(wF² d²) (s - s₀)/σ`
  have heq : ∀ᶠ s in 𝓝[≠] s₀, (s - s₀) * responseThrough wo wF s =
      -(wF ^ 2 * sharedResponse s ^ 2) * ((s - s₀)⁻¹ * σ s)⁻¹ := by
    filter_upwards [hne, hp 0, hp 4, hp 8] with s h1 h2 h3 h4
    rw [third_source_value wo wF s h2 h3 h4 h1, mul_inv, inv_inv]
    simp only [hσdef]
    ring
  by_cases hw : wF = 0
  · have hval : wF ^ 2 * sharedResponse s₀ ^ 2 / (1 + 2 * wF ^ 2 * deriv sharedResponse s₀) = 0 := by
      rw [hw]
      simp
    rw [hval]
    refine tendsto_const_nhds.congr' (heq.mono fun s hs => ?_)
    show (0 : ℝ) = (s - s₀) * responseThrough wo wF s
    rw [hs, hw]
    simp
  · have hw2 : (2 : ℝ) * wF ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hw)
    have hd2 : sharedResponse = fun s => (wo - s - σ s) / (2 * wF ^ 2) := by
      funext s
      simp only [hσdef]
      field_simp
      ring
    have hdσ : HasDerivAt sharedResponse ((-1 - deriv σ s₀) / (2 * wF ^ 2)) s₀ := by
      rw [hd2]
      exact (((hasDerivAt_id' (x := s₀)).const_sub wo).sub hσd).div_const (2 * wF ^ 2)
    have hden : 1 + 2 * wF ^ 2 * deriv sharedResponse s₀ = -deriv σ s₀ := by
      rw [hdσ.deriv]
      field_simp
      ring
    have hcont : Tendsto sharedResponse (𝓝[≠] s₀) (𝓝 (sharedResponse s₀)) :=
      hdσ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun s => -(wF ^ 2 * sharedResponse s ^ 2) * ((s - s₀)⁻¹ * σ s)⁻¹)
        (𝓝[≠] s₀) (𝓝 (-(wF ^ 2 * sharedResponse s₀ ^ 2) * (deriv σ s₀)⁻¹)) :=
      ((tendsto_const_nhds.mul (hcont.pow 2)).neg).mul (hsl.inv₀ hσ')
    have hval : wF ^ 2 * sharedResponse s₀ ^ 2 / (1 + 2 * wF ^ 2 * deriv sharedResponse s₀) =
        -(wF ^ 2 * sharedResponse s₀ ^ 2) * (deriv σ s₀)⁻¹ := by
      rw [hden]
      ring
    rw [hval]
    exact hlim.congr' (heq.mono fun s hs => hs.symm)

/-- **The response between two meetings through a third source.** With the third source `c` attached
(`N = L - s`, `x = y = c`, `α = wo - s`, `w = wF`): for `s ≠ 0, 4, 8` and a denominator
`σ(s) = wo - s - 2 wF² d(s)` that is not zero, the meetings `b` and `a`, which do not respond to each
other directly, respond through the third source with `-(wF² d²)/σ`; at a simple zero `s₀` of `σ` the
product `(s - s₀)` times this response tends to `wF² d(s₀)²/(1 + 2 wF² d'(s₀))`. -/
theorem third_source_response (wo wF : ℝ) :
    (∀ s : ℝ, s ≠ 0 → s ≠ 4 → s ≠ 8 → wo - s - 2 * wF ^ 2 * sharedResponse s ≠ 0 →
        response sourceB sourceA s = 0 ∧
          responseThrough wo wF s =
            -(wF ^ 2 * sharedResponse s ^ 2) / (wo - s - 2 * wF ^ 2 * sharedResponse s)) ∧
      ∀ s₀ : ℝ, wo - s₀ - 2 * wF ^ 2 * sharedResponse s₀ = 0 →
        deriv (fun s => wo - s - 2 * wF ^ 2 * sharedResponse s) s₀ ≠ 0 →
        Tendsto (fun s => (s - s₀) * responseThrough wo wF s) (𝓝[≠] s₀)
          (𝓝 (wF ^ 2 * sharedResponse s₀ ^ 2 / (1 + 2 * wF ^ 2 * deriv sharedResponse s₀))) :=
  ⟨fun s h0 h4 h8 hσ => ⟨(third_source_values s h0 h4 h8).1, third_source_value wo wF s h0 h4 h8 hσ⟩,
    fun s₀ hσ0 hσ' => third_source_residue wo wF s₀ hσ0 hσ'⟩

end ThirdSource

end ClosedDescription.ThirdMeeting
