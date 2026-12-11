import Mathlib
import Problem.OneSpace

/-!
# The shared observables: five anticommuting observables

After `ClosedDescription.SharedMeasurement` a system has four amplitudes and the pairing of two systems
is `Θ w = J w̄` with `J` unitary and antisymmetric (`IsPairing`). The two answers of the smallest shared
measurement of a state `v` are the plane `P_v` of `v` and its partner, and its complement. Coding them
`+1` and `-1` gives the observable `2 P_v - 1`.

A *shared observable* is a Hermitian matrix of trace zero that commutes with the pairing
(`IsSharedObservable`). This module proves:

* `IsPairing.normal_form`: every pairing is the standard one in suitable matched bases;
* `IsSharedObservable.sq`, `IsSharedObservable.anticomm`: the square of a shared observable is a
  multiple of the identity, and `X Y + Y X = ½ Tr(X Y)`;
* `finrank_sharedObservables`: the shared observables are a real vector space of five dimensions;
* `exists_frame`: five anticommuting shared observables of square one;
* `answer_difference`, `exists_plane_of_sq_one`: the shared observables of square one are exactly the
  differences `2 P_v - 1` of the two answers of a smallest shared measurement;
* `frame_product`: the product of five anticommuting shared observables of square one is `1` or `-1`.

Thing: a pair of systems, each the other's detector, in which every pure state has a binary shared test with both answers indivisible and one certain.
Unknown: the number of amplitudes and the pairing.
Uses: the pairing `J = 2B`.
Gives: `IsPairing`, `IsSharedObservable`; `finrank_sharedObservables` (five); `exists_frame`, `frame_spans`, `frame_product` (`±1`).
-/

namespace ClosedDescription

open Matrix
open scoped ComplexOrder
open Problem.OneSpace (Theta)

/-- The standard pairing of four amplitudes, `1₂ ⊗ [[0, 1], [-1, 0]]`. -/
def standardPairing : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]

/-- A pairing of four amplitudes: a unitary antisymmetric matrix `J`, with `Θ w = J w̄`. -/
structure IsPairing (J : Matrix (Fin 4) (Fin 4) ℂ) : Prop where
  unitary : J ∈ Matrix.unitaryGroup (Fin 4) ℂ
  antisymm : Jᵀ = -J

/-! ## The standard pairing -/

/-- The columns of `X J₀`. -/
theorem mul_standardPairing_apply (X : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) :
    (X * standardPairing) i 0 = -X i 1 ∧ (X * standardPairing) i 1 = X i 0 ∧
      (X * standardPairing) i 2 = -X i 3 ∧ (X * standardPairing) i 3 = X i 2 := by
  simp [Matrix.mul_apply, Fin.sum_univ_four, standardPairing]

/-- The rows of `J₀ Y`. -/
theorem standardPairing_mul_apply (Y : Matrix (Fin 4) (Fin 4) ℂ) (j : Fin 4) :
    (standardPairing * Y) 0 j = Y 1 j ∧ (standardPairing * Y) 1 j = -Y 0 j ∧
      (standardPairing * Y) 2 j = Y 3 j ∧ (standardPairing * Y) 3 j = -Y 2 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_four, standardPairing]

theorem standardPairing_isPairing : IsPairing standardPairing := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, standardPairing, Matrix.star_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [standardPairing]

/-! ## The antiunitary map `Θ` of a pairing -/

section Pairing

variable {J : Matrix (Fin 4) (Fin 4) ℂ}

theorem IsPairing.mul_conjTranspose (hJ : IsPairing J) : J * Jᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.1 hJ.unitary

theorem IsPairing.conjTranspose_mul (hJ : IsPairing J) : Jᴴ * J = 1 :=
  Matrix.mem_unitaryGroup_iff'.1 hJ.unitary

/-- `Θ Θ = -1`. -/
theorem theta_theta (hJ : IsPairing J) (x : Fin 4 → ℂ) : Theta J (Theta J x) = -x :=
  ((Problem.OneSpace.P2 (by norm_num) J hJ.unitary).2.2.1.1 hJ.antisymm) x

/-- `⟨Θ x, x⟩ = 0`. -/
theorem inner_theta_self (hJ : IsPairing J) (x : Fin 4 → ℂ) : star (Theta J x) ⬝ᵥ x = 0 :=
  ((Problem.OneSpace.P2 (by norm_num) J hJ.unitary).2.1.2 hJ.antisymm) x

theorem theta_add (x y : Fin 4 → ℂ) : Theta J (x + y) = Theta J x + Theta J y := by
  unfold Theta
  rw [star_add, Matrix.mulVec_add]

/-- `Θ` is antiunitary: `⟨Θ x, Θ y⟩ = ⟨y, x⟩`. -/
theorem inner_theta_theta (hJ : IsPairing J) (x y : Fin 4 → ℂ) :
    star (Theta J x) ⬝ᵥ Theta J y = star y ⬝ᵥ x := by
  unfold Theta
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hJ.conjTranspose_mul,
    Matrix.one_mulVec, star_star, dotProduct_comm]

/-- `⟨Θ x, y⟩ = -⟨Θ y, x⟩`. -/
theorem inner_theta_swap (hJ : IsPairing J) (x y : Fin 4 → ℂ) :
    star (Theta J x) ⬝ᵥ y = -(star (Theta J y) ⬝ᵥ x) := by
  have h := inner_theta_self hJ (x + y)
  rw [theta_add, star_add, add_dotProduct, dotProduct_add, dotProduct_add, inner_theta_self hJ x,
    inner_theta_self hJ y] at h
  linear_combination h

end Pairing

/-- In four dimensions there is a unit vector orthogonal to any two vectors. -/
theorem exists_unit_orth (a b : Fin 4 → ℂ) :
    ∃ w : Fin 4 → ℂ, star w ⬝ᵥ w = 1 ∧ star a ⬝ᵥ w = 0 ∧ star b ⬝ᵥ w = 0 := by
  let M : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of ![star a, star b, 0, 0]
  have hdet : M.det = 0 := Matrix.det_eq_zero_of_row_eq_zero 2 (fun j => by simp [M])
  obtain ⟨w, hw0, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have ha : star a ⬝ᵥ w = 0 := by simpa [M] using congrFun hMw 0
  have hb : star b ⬝ᵥ w = 0 := by simpa [M] using congrFun hMw 1
  obtain ⟨c, -, hu⟩ := Problem.OneSpace.exists_unit_smul w hw0
  refine ⟨(c : ℂ) • w, hu, ?_, ?_⟩
  · rw [dotProduct_smul, ha, smul_zero]
  · rw [dotProduct_smul, hb, smul_zero]

theorem fin4_forall {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ k, P k := by
  intro k
  fin_cases k <;> assumption

/-- Every pairing is the standard one in suitable matched bases: `J = U J₀ Uᵀ` with `U` unitary. -/
theorem IsPairing.normal_form {J : Matrix (Fin 4) (Fin 4) ℂ} (hJ : IsPairing J) :
    ∃ U ∈ Matrix.unitaryGroup (Fin 4) ℂ, J = U * standardPairing * Uᵀ := by
  obtain ⟨v, hv⟩ : ∃ v : Fin 4 → ℂ, star v ⬝ᵥ v = 1 :=
    ⟨Pi.single 0 1, Problem.OneSpace.isUnitVec_single 0⟩
  obtain ⟨w, hw, hvw, hTvw⟩ := exists_unit_orth v (Theta J v)
  -- the orthonormal basis `Θ v, v, Θ w, w`
  have n1 : star (Theta J v) ⬝ᵥ Theta J v = 1 := by rw [inner_theta_theta hJ, hv]
  have n3 : star (Theta J w) ⬝ᵥ Theta J w = 1 := by rw [inner_theta_theta hJ, hw]
  have o01 : star (Theta J v) ⬝ᵥ v = 0 := inner_theta_self hJ v
  have o02 : star (Theta J v) ⬝ᵥ Theta J w = 0 := by
    rw [inner_theta_theta hJ, star_dotProduct, hvw, star_zero]
  have o10 : star v ⬝ᵥ Theta J v = 0 := by rw [star_dotProduct, inner_theta_self hJ, star_zero]
  have o12 : star v ⬝ᵥ Theta J w = 0 := by
    rw [star_dotProduct, inner_theta_swap hJ, hTvw, neg_zero, star_zero]
  have o20 : star (Theta J w) ⬝ᵥ Theta J v = 0 := by rw [inner_theta_theta hJ, hvw]
  have o21 : star (Theta J w) ⬝ᵥ v = 0 := by rw [inner_theta_swap hJ, hTvw, neg_zero]
  have o23 : star (Theta J w) ⬝ᵥ w = 0 := inner_theta_self hJ w
  have o30 : star w ⬝ᵥ Theta J v = 0 := by rw [star_dotProduct, hTvw, star_zero]
  have o31 : star w ⬝ᵥ v = 0 := by rw [star_dotProduct, hvw, star_zero]
  have o32 : star w ⬝ᵥ Theta J w = 0 := by rw [star_dotProduct, inner_theta_self hJ, star_zero]
  let u : Fin 4 → Fin 4 → ℂ := ![Theta J v, v, Theta J w, w]
  let U : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i k => u k i
  have hUU : Uᴴ * U = 1 := by
    ext k l
    have e : (Uᴴ * U) k l = star (u k) ⬝ᵥ u l := rfl
    rw [e, Matrix.one_apply]
    fin_cases k <;> fin_cases l <;>
      simp [u, n1, n3, hv, hw, hvw, hTvw, o01, o02, o10, o12, o20, o21, o23, o30, o31, o32]
  have hUnit : U ∈ Matrix.unitaryGroup (Fin 4) ℂ := Matrix.mem_unitaryGroup_iff'.2 hUU
  have hUU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hUnit
  -- `J Ū = U J₀`, column by column: `Θ` maps the basis as `J₀` prescribes
  have hcol : J * Uᴴᵀ = U * standardPairing := by
    ext i k
    have e : (J * Uᴴᵀ) i k = Theta J (u k) i := rfl
    rw [e]
    clear e
    obtain ⟨h0, h1, h2, h3⟩ := mul_standardPairing_apply U i
    revert k
    refine fin4_forall ?_ ?_ ?_ ?_
    · rw [h0]
      show Theta J (Theta J v) i = -(v i)
      rw [theta_theta hJ]
      try rfl
    · rw [h1]
      try rfl
    · rw [h2]
      show Theta J (Theta J w) i = -(w i)
      rw [theta_theta hJ]
      try rfl
    · rw [h3]
      try rfl
  have hUT : Uᴴᵀ * Uᵀ = 1 := by rw [← Matrix.transpose_mul, hUU', Matrix.transpose_one]
  refine ⟨U, hUnit, ?_⟩
  calc J = J * (Uᴴᵀ * Uᵀ) := by rw [hUT, Matrix.mul_one]
    _ = J * Uᴴᵀ * Uᵀ := (Matrix.mul_assoc _ _ _).symm
    _ = U * standardPairing * Uᵀ := by rw [hcol]

/-! ## Shared observables and a change of matched bases -/

/-- A shared observable of the pairing `J`: Hermitian, of trace zero, commuting with `Θ`
(`X J = J X̄`). -/
def IsSharedObservable (J X : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  Xᴴ = X ∧ X.trace = 0 ∧ X * J = J * X.map star

/-- The entrywise conjugate is the transpose of the adjoint. -/
theorem map_star_eq (M : Matrix (Fin 4) (Fin 4) ℂ) : M.map star = Mᴴᵀ := by
  ext i j
  rfl

theorem map_star_mul (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    (A * B).map star = A.map star * B.map star := by
  rw [map_star_eq, map_star_eq, map_star_eq, Matrix.conjTranspose_mul, Matrix.transpose_mul]

/-- A change of matched bases carries the shared observables of `U J Uᵀ` to those of `J`. -/
theorem isSharedObservable_conj {J U X : Matrix (Fin 4) (Fin 4) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 4) ℂ) :
    IsSharedObservable (U * J * Uᵀ) X ↔ IsSharedObservable J (Uᴴ * X * U) := by
  have h1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hU
  have h2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
  have h3 : Uᴴᵀ * Uᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  have h4 : Uᵀ * Uᴴᵀ = 1 := by rw [← Matrix.transpose_mul, h2, Matrix.transpose_one]
  have hback : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, U * (Uᴴ * M * U) * Uᴴ = M := by
    intro M
    calc U * (Uᴴ * M * U) * Uᴴ = U * Uᴴ * M * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  have hherm : (Uᴴ * X * U)ᴴ = Uᴴ * Xᴴ * U := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have htr : (Uᴴ * X * U).trace = X.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hconj : (Uᴴ * X * U)ᴴᵀ = Uᵀ * Xᴴᵀ * Uᴴᵀ := by
    rw [hherm]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have key1 : Uᴴ * (X * (U * J * Uᵀ)) * Uᴴᵀ = Uᴴ * X * U * J := by
    simp only [Matrix.mul_assoc]
    rw [h4, Matrix.mul_one]
  have key2 : Uᴴ * (U * J * Uᵀ * Xᴴᵀ) * Uᴴᵀ = J * (Uᵀ * Xᴴᵀ * Uᴴᵀ) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, h2, Matrix.one_mul]
  have hinj : ∀ A B : Matrix (Fin 4) (Fin 4) ℂ, Uᴴ * A * Uᴴᵀ = Uᴴ * B * Uᴴᵀ → A = B := by
    intro A B h
    have hA : U * (Uᴴ * A * Uᴴᵀ) * Uᵀ = A := by
      calc U * (Uᴴ * A * Uᴴᵀ) * Uᵀ = U * Uᴴ * A * (Uᴴᵀ * Uᵀ) := by simp only [Matrix.mul_assoc]
        _ = A := by rw [h1, h3, Matrix.one_mul, Matrix.mul_one]
    have hB : U * (Uᴴ * B * Uᴴᵀ) * Uᵀ = B := by
      calc U * (Uᴴ * B * Uᴴᵀ) * Uᵀ = U * Uᴴ * B * (Uᴴᵀ * Uᵀ) := by simp only [Matrix.mul_assoc]
        _ = B := by rw [h1, h3, Matrix.one_mul, Matrix.mul_one]
    rw [← hA, h, hB]
  unfold IsSharedObservable
  rw [map_star_eq, map_star_eq, hconj, htr, hherm]
  constructor
  · rintro ⟨e1, e2, e3⟩
    refine ⟨by rw [e1], e2, ?_⟩
    rw [← key1, e3, key2]
  · rintro ⟨e1, e2, e3⟩
    refine ⟨?_, e2, ?_⟩
    · rw [← hback Xᴴ, e1, hback X]
    · apply hinj
      rw [key1, key2, e3]

/-! ## Conjugation by a unitary matrix -/

section Conj

variable {U : Matrix (Fin 4) (Fin 4) ℂ}

theorem conj_sandwich (h2 : Uᴴ * U = 1) (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    U * A * Uᴴ * (U * B * Uᴴ) = U * (A * B) * Uᴴ := by
  calc U * A * Uᴴ * (U * B * Uᴴ) = U * A * (Uᴴ * U) * B * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (A * B) * Uᴴ := by rw [h2, Matrix.mul_one, Matrix.mul_assoc U A B]

theorem conj_back (h2 : Uᴴ * U = 1) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    Uᴴ * (U * A * Uᴴ) * U = A := by
  calc Uᴴ * (U * A * Uᴴ) * U = Uᴴ * U * A * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
    _ = A := by rw [h2, Matrix.one_mul, Matrix.mul_one]

theorem conj_unfold (h1 : U * Uᴴ = 1) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A = U * (Uᴴ * A * U) * Uᴴ := by
  calc A = U * Uᴴ * A * (U * Uᴴ) := by rw [h1, Matrix.one_mul, Matrix.mul_one]
    _ = U * (Uᴴ * A * U) * Uᴴ := by simp only [Matrix.mul_assoc]

theorem conj_add (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    U * A * Uᴴ + U * B * Uᴴ = U * (A + B) * Uᴴ := by
  rw [Matrix.mul_add, Matrix.add_mul]

theorem conj_smul_one (h1 : U * Uᴴ = 1) (c : ℂ) : U * (c • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * Uᴴ = c • 1 := by
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h1]

theorem trace_conj (h2 : Uᴴ * U = 1) (A : Matrix (Fin 4) (Fin 4) ℂ) : (U * A * Uᴴ).trace = A.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h2, Matrix.one_mul]

theorem conj_sum (c : Fin 5 → ℂ) (A : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) :
    U * (∑ s, c s • A s) * Uᴴ = ∑ s, c s • (U * A s * Uᴴ) := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

end Conj

/-! ## Sums and real multiples of shared observables -/

section Closure

variable {J : Matrix (Fin 4) (Fin 4) ℂ}

theorem isSharedObservable_add {X Y : Matrix (Fin 4) (Fin 4) ℂ} (hX : IsSharedObservable J X)
    (hY : IsSharedObservable J Y) : IsSharedObservable J (X + Y) := by
  obtain ⟨hX1, hX2, hX3⟩ := hX
  obtain ⟨hY1, hY2, hY3⟩ := hY
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_add, hX1, hY1]
  · rw [Matrix.trace_add, hX2, hY2, add_zero]
  · rw [map_star_eq, Matrix.conjTranspose_add, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add,
      hX3, hY3, map_star_eq, map_star_eq]

theorem isSharedObservable_zero : IsSharedObservable J 0 := by
  refine ⟨by simp, by simp, ?_⟩
  rw [map_star_eq, Matrix.conjTranspose_zero, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero]

theorem isSharedObservable_smul {X : Matrix (Fin 4) (Fin 4) ℂ} (c : ℝ) (hX : IsSharedObservable J X) :
    IsSharedObservable J (c • X) := by
  obtain ⟨hX1, hX2, hX3⟩ := hX
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_smul, star_trivial, hX1]
  · rw [Matrix.trace_smul, hX2, smul_zero]
  · rw [map_star_eq, Matrix.conjTranspose_smul, star_trivial, Matrix.transpose_smul, Matrix.smul_mul,
      hX3, Matrix.mul_smul, map_star_eq]

theorem isSharedObservable_neg {X : Matrix (Fin 4) (Fin 4) ℂ} (hX : IsSharedObservable J X) :
    IsSharedObservable J (-X) := by
  have h := isSharedObservable_smul (-1) hX
  rwa [neg_one_smul] at h

theorem isSharedObservable_sub {X Y : Matrix (Fin 4) (Fin 4) ℂ} (hX : IsSharedObservable J X)
    (hY : IsSharedObservable J Y) : IsSharedObservable J (X - Y) := by
  rw [sub_eq_add_neg]
  exact isSharedObservable_add hX (isSharedObservable_neg hY)

end Closure

/-! ## The shared observables of the standard pairing -/

/-- The shared observable of the standard pairing with the real number `r` and the complex numbers
`a`, `b`. -/
def stdObs (r : ℝ) (a b : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(r : ℂ), 0, a, b; 0, (r : ℂ), -star b, star a; star a, -b, -(r : ℂ), 0; star b, a, 0, -(r : ℂ)]

theorem stdObs_isSharedObservable (r : ℝ) (a b : ℂ) :
    IsSharedObservable standardPairing (stdObs r a b) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [stdObs]
  · have h : (stdObs r a b).trace = (r : ℂ) + r + -r + -r := by
      simp [stdObs, Matrix.trace, Fin.sum_univ_four]
    rw [h]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [stdObs, standardPairing, Matrix.mul_apply, Fin.sum_univ_four]

/-- `X Y + Y X` for two shared observables of the standard pairing. -/
theorem stdObs_anticomm (r r' : ℝ) (a b a' b' : ℂ) :
    stdObs r a b * stdObs r' a' b' + stdObs r' a' b' * stdObs r a b =
      (2 * (r : ℂ) * r' + (a * star a' + a' * star a) + (b * star b' + b' * star b)) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stdObs] <;> ring

theorem eq_trace_smul_one {M : Matrix (Fin 4) (Fin 4) ℂ} {d : ℂ} (h : M = d • 1) :
    M = (M.trace / 4) • 1 := by
  have ht : M.trace / 4 = d := by
    rw [h, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    push_cast
    ring
  rw [ht]
  exact h

theorem stdObs_sq (r : ℝ) (a b : ℂ) :
    stdObs r a b * stdObs r a b = ((stdObs r a b * stdObs r a b).trace / 4) • 1 := by
  apply eq_trace_smul_one (d := (1 / 2 : ℂ) *
    (2 * (r : ℂ) * r + (a * star a + a * star a) + (b * star b + b * star b)))
  have h := stdObs_anticomm r r a b a b
  rw [← two_smul ℂ (stdObs r a b * stdObs r a b)] at h
  calc stdObs r a b * stdObs r a b
      = (1 / 2 : ℂ) • ((2 : ℂ) • (stdObs r a b * stdObs r a b)) := by
        rw [smul_smul]
        norm_num
    _ = _ := by rw [h, smul_smul]

/-- Every shared observable of the standard pairing is one of the `stdObs r a b`. -/
theorem eq_stdObs {X : Matrix (Fin 4) (Fin 4) ℂ} (hX : IsSharedObservable standardPairing X) :
    X = stdObs (X 0 0).re (X 0 2) (X 0 3) := by
  obtain ⟨h1, h2, h3⟩ := hX
  have H : ∀ i j, star (X j i) = X i j := fun i j => congrFun (congrFun h1 i) j
  have C : ∀ i j, (X * standardPairing) i j = (standardPairing * X.map star) i j :=
    fun i j => by rw [h3]
  have T : X 0 0 + X 1 1 + X 2 2 + X 3 3 = 0 := by
    rw [← h2]
    simp [Matrix.trace, Fin.sum_univ_four]
  have c00 : -X 0 1 = star (X 1 0) := by
    have h := C 0 0
    rw [(mul_standardPairing_apply X 0).1, (standardPairing_mul_apply _ 0).1] at h
    exact h
  have c10 : -X 1 1 = -star (X 0 0) := by
    have h := C 1 0
    rw [(mul_standardPairing_apply X 1).1, (standardPairing_mul_apply _ 0).2.1] at h
    exact h
  have c12 : -X 1 3 = -star (X 0 2) := by
    have h := C 1 2
    rw [(mul_standardPairing_apply X 1).2.2.1, (standardPairing_mul_apply _ 2).2.1] at h
    exact h
  have c13 : X 1 2 = -star (X 0 3) := by
    have h := C 1 3
    rw [(mul_standardPairing_apply X 1).2.2.2, (standardPairing_mul_apply _ 3).2.1] at h
    exact h
  have c22 : -X 2 3 = star (X 3 2) := by
    have h := C 2 2
    rw [(mul_standardPairing_apply X 2).2.2.1, (standardPairing_mul_apply _ 2).2.2.1] at h
    exact h
  have c23 : X 2 2 = star (X 3 3) := by
    have h := C 2 3
    rw [(mul_standardPairing_apply X 2).2.2.2, (standardPairing_mul_apply _ 3).2.2.1] at h
    exact h
  have e01 : X 0 1 = 0 := by linear_combination (-1 / 2 : ℂ) * c00 + (-1 / 2 : ℂ) * H 0 1
  have e10 : X 1 0 = 0 := by rw [← H 1 0, e01, star_zero]
  have e11 : X 1 1 = X 0 0 := by linear_combination -c10 + H 0 0
  have e13 : X 1 3 = star (X 0 2) := by linear_combination -c12
  have e12 : X 1 2 = -star (X 0 3) := c13
  have e20 : X 2 0 = star (X 0 2) := (H 2 0).symm
  have e21 : X 2 1 = -X 0 3 := by rw [← H 2 1, e12, star_neg, star_star]
  have e23 : X 2 3 = 0 := by linear_combination (-1 / 2 : ℂ) * c22 + (-1 / 2 : ℂ) * H 2 3
  have e33' : X 2 2 = X 3 3 := by rw [c23, H 3 3]
  have e22 : X 2 2 = -X 0 0 := by
    linear_combination (1 / 2 : ℂ) * T - (1 / 2 : ℂ) * e11 + (1 / 2 : ℂ) * e33'
  have e33 : X 3 3 = -X 0 0 := by rw [← e33', e22]
  have e30 : X 3 0 = star (X 0 3) := (H 3 0).symm
  have e31 : X 3 1 = X 0 2 := by rw [← H 3 1, e13, star_star]
  have e32 : X 3 2 = 0 := by rw [← H 3 2, e23, star_zero]
  have e00 : ((X 0 0).re : ℂ) = X 0 0 :=
    Complex.conj_eq_iff_re.1 (by rw [starRingEnd_apply]; exact H 0 0)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stdObs, e00, e01, e10, e11, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33]

/-! ## The square of a shared observable -/

/-- The square of a shared observable is a multiple of the identity. -/
theorem IsSharedObservable.sq {J X : Matrix (Fin 4) (Fin 4) ℂ} (hJ : IsPairing J)
    (hX : IsSharedObservable J X) :
    X * X = ((X * X).trace / 4) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  obtain ⟨U, hU, rfl⟩ := hJ.normal_form
  have h1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hU
  have h2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
  have hY := (isSharedObservable_conj hU).1 hX
  have hYsq := stdObs_sq ((Uᴴ * X * U) 0 0).re ((Uᴴ * X * U) 0 2) ((Uᴴ * X * U) 0 3)
  rw [← eq_stdObs hY] at hYsq
  have key : U * ((Uᴴ * X * U) * (Uᴴ * X * U)) * Uᴴ =
      (((Uᴴ * X * U) * (Uᴴ * X * U)).trace / 4) • 1 := by
    conv_lhs => rw [hYsq]
    exact conj_smul_one h1 _
  rw [conj_unfold h1 X, conj_sandwich h2, trace_conj h2]
  exact key

/-- Two shared observables: `X Y + Y X = ½ Tr(X Y)`. -/
theorem IsSharedObservable.anticomm {J X Y : Matrix (Fin 4) (Fin 4) ℂ} (hJ : IsPairing J)
    (hX : IsSharedObservable J X) (hY : IsSharedObservable J Y) :
    X * Y + Y * X = ((X * Y).trace / 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h1 := IsSharedObservable.sq hJ (isSharedObservable_add hX hY)
  have h2 := IsSharedObservable.sq hJ hX
  have h3 := IsSharedObservable.sq hJ hY
  have e1 : (X + Y) * (X + Y) = X * X + (X * Y + Y * X) + Y * Y := by
    rw [add_mul, mul_add, mul_add]
    abel
  have e2 : ((X + Y) * (X + Y)).trace = (X * X).trace + 2 * (X * Y).trace + (Y * Y).trace := by
    rw [e1, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_mul_comm Y X]
    ring
  calc X * Y + Y * X = (X + Y) * (X + Y) - X * X - Y * Y := by
        rw [e1]
        abel
    _ = (((X + Y) * (X + Y)).trace / 4) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
          ((X * X).trace / 4) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
          ((Y * Y).trace / 4) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
        rw [← h1, ← h2, ← h3]
    _ = ((X * Y).trace / 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
        rw [e2, ← sub_smul, ← sub_smul]
        congr 1
        ring

/-- The shared observables of a pairing, as a real vector space. -/
def sharedObservables (J : Matrix (Fin 4) (Fin 4) ℂ) : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℂ) where
  carrier := {X | IsSharedObservable J X}
  add_mem' := by
    intro X Y hX hY
    exact isSharedObservable_add hX hY
  zero_mem' := by
    exact isSharedObservable_zero
  smul_mem' := by
    intro c X hX
    exact isSharedObservable_smul c hX

/-! ## Five anticommuting observables of the standard pairing -/

theorem two_smul_one : (2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) = 2 := by
  rw [two_smul ℂ, one_add_one_eq_two]

/-- The coordinates `r`, `a`, `b` of the five observables of the standard frame. -/
def frameR : Fin 5 → ℝ := ![1, 0, 0, 0, 0]

def frameA : Fin 5 → ℂ := ![0, 1, Complex.I, 0, 0]

def frameB : Fin 5 → ℂ := ![0, 0, 0, 1, Complex.I]

/-- Five shared observables of the standard pairing: `r = 1`; `a = 1`; `a = i`; `b = 1`; `b = i`. -/
def stdFrame (s : Fin 5) : Matrix (Fin 4) (Fin 4) ℂ :=
  stdObs (frameR s) (frameA s) (frameB s)

theorem stdFrame_isSharedObservable (s : Fin 5) : IsSharedObservable standardPairing (stdFrame s) :=
  stdObs_isSharedObservable _ _ _

theorem stdFrame_rel (s t : Fin 5) :
    stdFrame s * stdFrame t + stdFrame t * stdFrame s = if s = t then 2 else 0 := by
  simp only [stdFrame]
  rw [stdObs_anticomm]
  have hc : (2 * ((frameR s : ℝ) : ℂ) * ((frameR t : ℝ) : ℂ) +
      (frameA s * star (frameA t) + frameA t * star (frameA s)) +
      (frameB s * star (frameB t) + frameB t * star (frameB s))) = if s = t then 2 else 0 := by
    fin_cases s <;> fin_cases t <;> norm_num [frameR, frameA, frameB, Complex.ext_iff]
  rw [hc]
  split_ifs
  · exact two_smul_one
  · exact zero_smul _ _

/-- The coordinates of a shared observable of the standard pairing in the standard frame. -/
def coords (r : ℝ) (a b : ℂ) : Fin 5 → ℝ := ![r, a.re, a.im, b.re, b.im]

theorem stdObs_eq_sum (r : ℝ) (a b : ℂ) :
    stdObs r a b = ∑ s, ((coords r a b s : ℝ) : ℂ) • stdFrame s := by
  ext i j
  simp only [Fin.sum_univ_five, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [stdObs, stdFrame, coords, frameR, frameA, frameB, Complex.ext_iff]

/-- A frame of five anticommuting shared observables of square one that spans the shared
observables. -/
theorem exists_spanning_frame {J : Matrix (Fin 4) (Fin 4) ℂ} (hJ : IsPairing J) :
    ∃ γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ, (∀ s, IsSharedObservable J (γ s)) ∧
      (∀ s t, γ s * γ t + γ t * γ s = if s = t then 2 else 0) ∧
      ∀ X, IsSharedObservable J X → ∃ c : Fin 5 → ℝ, X = ∑ s, (c s : ℂ) • γ s := by
  obtain ⟨U, hU, rfl⟩ := hJ.normal_form
  have h1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hU
  have h2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
  refine ⟨fun s => U * stdFrame s * Uᴴ, fun s => ?_, fun s t => ?_, fun X hX => ?_⟩
  · show IsSharedObservable _ (U * stdFrame s * Uᴴ)
    rw [isSharedObservable_conj hU, conj_back h2]
    exact stdFrame_isSharedObservable s
  · show U * stdFrame s * Uᴴ * (U * stdFrame t * Uᴴ) + U * stdFrame t * Uᴴ * (U * stdFrame s * Uᴴ) = _
    rw [conj_sandwich h2, conj_sandwich h2, conj_add, stdFrame_rel]
    split_ifs
    · rw [← two_smul_one, conj_smul_one h1]
    · rw [Matrix.mul_zero, Matrix.zero_mul]
  · have hY := (isSharedObservable_conj hU).1 hX
    refine ⟨coords ((Uᴴ * X * U) 0 0).re ((Uᴴ * X * U) 0 2) ((Uᴴ * X * U) 0 3), ?_⟩
    calc X = U * (Uᴴ * X * U) * Uᴴ := conj_unfold h1 X
      _ = U * (∑ s, ((coords ((Uᴴ * X * U) 0 0).re ((Uᴴ * X * U) 0 2) ((Uᴴ * X * U) 0 3) s : ℝ) : ℂ) •
            stdFrame s) * Uᴴ := by
          rw [← stdObs_eq_sum, ← eq_stdObs hY]
      _ = _ := conj_sum _ _

/-! ## Frames: trace orthogonality and linear independence -/

theorem trace_mul_of_rel {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (hrel : ∀ s t, γ s * γ t + γ t * γ s = if s = t then 2 else 0) (s t : Fin 5) :
    (γ s * γ t).trace = if s = t then 4 else 0 := by
  have h := congrArg Matrix.trace (hrel s t)
  rw [Matrix.trace_add, Matrix.trace_mul_comm (γ t) (γ s)] at h
  split_ifs at h ⊢ with hst
  · rw [← two_smul_one, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at h
    push_cast at h
    linear_combination h / 2
  · rw [Matrix.trace_zero] at h
    linear_combination h / 2

theorem ofReal_smul_matrix (c : ℝ) (M : Matrix (Fin 4) (Fin 4) ℂ) : (c : ℂ) • M = c • M := by
  ext i j
  simp

theorem frame_linearIndependent {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : ∀ s, IsSharedObservable J (γ s))
    (hrel : ∀ s t, γ s * γ t + γ t * γ s = if s = t then 2 else 0) :
    LinearIndependent ℝ (fun s => (⟨γ s, hγ s⟩ : sharedObservables J)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg t
  have hg' : ∑ s, g s • γ s = 0 := by
    have h := congrArg Subtype.val hg
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] using h
  have h0 : ((∑ s, g s • γ s) * γ t).trace = 0 := by rw [hg', Matrix.zero_mul, Matrix.trace_zero]
  rw [Finset.sum_mul, Matrix.trace_sum] at h0
  simp only [smul_mul_assoc, Matrix.trace_smul] at h0
  rw [Finset.sum_eq_single t] at h0
  · rw [trace_mul_of_rel hrel, ite_eq_left rfl] at h0
    exact (smul_eq_zero.1 h0).resolve_right four_ne_zero
  · intro b _ hb
    rw [trace_mul_of_rel hrel, ite_eq_right hb, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ t) h

/-! ## The dimension -/

/-- The shared observables are a real vector space of five dimensions. -/
theorem finrank_sharedObservables {J : Matrix (Fin 4) (Fin 4) ℂ} (hJ : IsPairing J) :
    Module.finrank ℝ (sharedObservables J) = 5 := by
  obtain ⟨γ, hγ, hrel, hspan⟩ := exists_spanning_frame hJ
  have hli := frame_linearIndependent hγ hrel
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range (fun s => (⟨γ s, hγ s⟩ : sharedObservables J))) := by
    rintro ⟨X, hX⟩ -
    obtain ⟨c, hc⟩ := hspan X hX
    have hx : (⟨X, hX⟩ : sharedObservables J) = ∑ s, c s • (⟨γ s, hγ s⟩ : sharedObservables J) := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul]
      rw [hc]
      simp only [ofReal_smul_matrix]
    rw [hx]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]

/-- There are five anticommuting shared observables of square one. -/
theorem exists_frame {J : Matrix (Fin 4) (Fin 4) ℂ} (hJ : IsPairing J) :
    ∃ γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ, (∀ s, IsSharedObservable J (γ s)) ∧
      ∀ s t, γ s * γ t + γ t * γ s = if s = t then 2 else 0 := by
  obtain ⟨γ, hγ, hrel, -⟩ := exists_spanning_frame hJ
  exact ⟨γ, hγ, hrel⟩

/-- Five anticommuting shared observables of square one span the shared observables. -/
theorem frame_spans {J : Matrix (Fin 4) (Fin 4) ℂ} (hJ : IsPairing J)
    {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (hγ : ∀ s, IsSharedObservable J (γ s))
    (hrel : ∀ s t, γ s * γ t + γ t * γ s = if s = t then 2 else 0)
    {X : Matrix (Fin 4) (Fin 4) ℂ} (hX : IsSharedObservable J X) :
    ∃ c : Fin 5 → ℝ, X = ∑ s, (c s : ℂ) • γ s := by
  have hli := frame_linearIndependent hγ hrel
  have hcard : Fintype.card (Fin 5) = Module.finrank ℝ (sharedObservables J) := by
    rw [finrank_sharedObservables hJ, Fintype.card_fin]
  obtain ⟨B, hB⟩ : ∃ B : Module.Basis (Fin 5) ℝ (sharedObservables J),
      ∀ s, B s = (⟨γ s, hγ s⟩ : sharedObservables J) :=
    ⟨basisOfLinearIndependentOfCardEqFinrank hli hcard,
      fun s => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) s⟩
  refine ⟨fun s => B.repr ⟨X, hX⟩ s, ?_⟩
  have h := congrArg Subtype.val (B.sum_repr ⟨X, hX⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, hB] at h
  simp only [ofReal_smul_matrix]
  exact h.symm

/-! ## The two answers of a smallest shared measurement -/

/-- The plane of a state and its partner: `P_v = v v† + (Θ v)(Θ v)†`. -/
noncomputable def plane (J : Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Problem.OneSpace.Pv J v

theorem vecMulVec_mulVec_eq (a b x : Fin 4 → ℂ) : vecMulVec a b *ᵥ x = (b ⬝ᵥ x) • a := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem map_vecMulVec_star (x y : Fin 4 → ℂ) :
    (vecMulVec x y).map star = vecMulVec (star x) (star y) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_mul']

section Plane

variable {J : Matrix (Fin 4) (Fin 4) ℂ}

theorem vecMul_pairing (hJ : IsPairing J) (v : Fin 4 → ℂ) : star v ᵥ* J = -Theta J v := by
  rw [← Matrix.mulVec_transpose, hJ.antisymm, Matrix.neg_mulVec]
  rfl

theorem vecMul_pairing_theta (hJ : IsPairing J) (v : Fin 4 → ℂ) : star (Theta J v) ᵥ* J = v := by
  unfold Theta
  rw [Matrix.star_mulVec, star_star, Matrix.vecMul_vecMul, hJ.conjTranspose_mul, Matrix.vecMul_one]

/-- `P_v` commutes with `Θ`. -/
theorem plane_comm (hJ : IsPairing J) (v : Fin 4 → ℂ) :
    plane J v * J = J * (plane J v).map star := by
  have e1 : J *ᵥ star v = Theta J v := rfl
  have e2 : J *ᵥ star (Theta J v) = -v := theta_theta hJ v
  unfold plane Problem.OneSpace.Pv
  rw [Matrix.add_mul, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul, vecMul_pairing hJ v,
    vecMul_pairing_theta hJ v, Matrix.map_add star star_add, map_vecMulVec_star, map_vecMulVec_star,
    star_star, star_star, Matrix.mul_add, Matrix.mul_vecMulVec, Matrix.mul_vecMulVec, e1, e2,
    Matrix.vecMulVec_neg, Matrix.neg_vecMulVec]
  abel

end Plane

/-- The difference of the two answers of a smallest shared measurement is a shared observable of
square one. -/
theorem answer_difference {J : Matrix (Fin 4) (Fin 4) ℂ} (hJ : IsPairing J) (v : Fin 4 → ℂ)
    (hv : star v ⬝ᵥ v = 1) :
    IsSharedObservable J ((2 : ℂ) • plane J v - 1) ∧
      ((2 : ℂ) • plane J v - 1) * ((2 : ℂ) • plane J v - 1) = 1 := by
  have hθ : star (Theta J v) ⬝ᵥ Theta J v = 1 := by rw [inner_theta_theta hJ, hv]
  have h1 : star (Theta J v) ⬝ᵥ v = 0 := inner_theta_self hJ v
  have h2 : star v ⬝ᵥ Theta J v = 0 := by rw [star_dotProduct, h1, star_zero]
  have hP := Problem.OneSpace.isOrthProjOnto_of_orthonormal v (Theta J v) hv hθ h2 h1
  have hPh : (plane J v)ᴴ = plane J v := hP.1
  have hPP : plane J v * plane J v = plane J v := hP.2.1
  have htr : (plane J v).trace = 2 := Problem.OneSpace.trace_Pv J hJ.unitary v hv
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hPh, Matrix.conjTranspose_one]
    simp
  · rw [Matrix.trace_sub, Matrix.trace_smul, htr, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    norm_num
  · have hm : ((2 : ℂ) • plane J v - 1).map star = (2 : ℂ) • (plane J v).map star - 1 := by
      rw [map_star_eq, map_star_eq, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
      simp
    rw [hm, sub_mul, smul_mul_assoc, one_mul, plane_comm hJ v, mul_sub, mul_smul_comm, mul_one]
  · simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hPP, mul_one, one_mul]
    module

/-- A nonzero matrix has a nonzero column. -/
theorem exists_mulVec_single_ne_zero {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : M ≠ 0) :
    ∃ k, M *ᵥ Pi.single k 1 ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  apply hM
  ext i k
  have h' := congrFun (h k) i
  simpa [Matrix.mulVec_single_one] using h'

/-- Every shared observable of square one is the difference of the two answers of a smallest shared
measurement. -/
theorem exists_plane_of_sq_one {J X : Matrix (Fin 4) (Fin 4) ℂ} (hJ : IsPairing J)
    (hX : IsSharedObservable J X) (h1 : X * X = 1) :
    ∃ v : Fin 4 → ℂ, star v ⬝ᵥ v = 1 ∧ X = (2 : ℂ) • plane J v - 1 := by
  have hne : (1 + X) ≠ 0 := by
    intro h
    have ht := congrArg Matrix.trace h
    rw [Matrix.trace_add, hX.2.1, Matrix.trace_one, Fintype.card_fin, Matrix.trace_zero] at ht
    norm_num at ht
  obtain ⟨k, hk⟩ := exists_mulVec_single_ne_zero hne
  have hXx : X *ᵥ ((1 + X) *ᵥ Pi.single k 1) = (1 + X) *ᵥ Pi.single k 1 := by
    rw [Matrix.mulVec_mulVec, mul_add, mul_one, h1, add_comm]
  obtain ⟨c, -, hu⟩ := Problem.OneSpace.exists_unit_smul _ hk
  have hXv' : X *ᵥ ((c : ℂ) • ((1 + X) *ᵥ Pi.single k 1)) = (c : ℂ) • ((1 + X) *ᵥ Pi.single k 1) := by
    rw [Matrix.mulVec_smul, hXx]
  generalize (c : ℂ) • ((1 + X) *ᵥ Pi.single k 1) = v at hu hXv'
  have hv : star v ⬝ᵥ v = 1 := hu
  have hXv : X *ᵥ v = v := hXv'
  refine ⟨v, hv, ?_⟩
  obtain ⟨hY, hY1⟩ := answer_difference hJ v hv
  have hPv : plane J v *ᵥ v = v := by
    unfold plane Problem.OneSpace.Pv
    rw [Matrix.add_mulVec, vecMulVec_mulVec_eq, vecMulVec_mulVec_eq, hv, inner_theta_self hJ v,
      one_smul, zero_smul, add_zero]
  have hYv : ((2 : ℂ) • plane J v - 1) *ᵥ v = v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hPv, Matrix.one_mulVec, two_smul ℂ,
      add_sub_cancel_right]
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hv
  generalize hYdef : (2 : ℂ) • plane J v - 1 = Y at hY hY1 hYv ⊢
  have hac := IsSharedObservable.anticomm hJ hX hY
  have e : v + v = ((X * Y).trace / 2) • v := by
    have h := congrArg (fun M => M *ᵥ v) hac
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hYv, hXv, Matrix.smul_mulVec,
      Matrix.one_mulVec] at h
    exact h
  have htXY : (X * Y).trace = 4 := by
    have e2 : ((X * Y).trace / 2 - 2) • v = 0 := by
      rw [sub_smul, ← e, two_smul ℂ, sub_self]
    have e3 := (smul_eq_zero.1 e2).resolve_right hv0
    linear_combination 2 * e3
  have hD := isSharedObservable_sub hX hY
  have hDsq := IsSharedObservable.sq hJ hD
  have htD : ((X - Y) * (X - Y)).trace = 0 := by
    rw [sub_mul, mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, h1, hY1,
      Matrix.trace_mul_comm Y X, htXY, Matrix.trace_one, Fintype.card_fin]
    norm_num
  rw [htD, zero_div, zero_smul] at hDsq
  have h0 : (X - Y)ᴴ * (X - Y) = 0 := by
    rw [hD.1]
    exact hDsq
  exact sub_eq_zero.1 (Matrix.conjTranspose_mul_self_eq_zero.1 h0)

/-! ## The product of the five -/

/-- In a ring, for five anticommuting elements of square one, `ω = g₀ g₁ g₂ g₃ g₄`: the reversed
product is `ω`, `ω` commutes with `g₀` and with `g₄`, and `ω` times the reversed product is `1`. -/
theorem five_product_facts {R : Type*} [Ring R] (g : Fin 5 → R) (hsq : ∀ s, g s * g s = 1)
    (hanti : ∀ s t, s ≠ t → g s * g t = -(g t * g s)) :
    g 4 * g 3 * g 2 * g 1 * g 0 = g 0 * g 1 * g 2 * g 3 * g 4 ∧
      g 0 * (g 0 * g 1 * g 2 * g 3 * g 4) = g 0 * g 1 * g 2 * g 3 * g 4 * g 0 ∧
      g 4 * (g 0 * g 1 * g 2 * g 3 * g 4) = g 0 * g 1 * g 2 * g 3 * g 4 * g 4 ∧
      g 0 * g 1 * g 2 * g 3 * g 4 * (g 4 * g 3 * g 2 * g 1 * g 0) = 1 := by
  have q : ∀ s x, g s * (g s * x) = x := fun s x => by rw [← mul_assoc, hsq, one_mul]
  have a : ∀ s t, s ≠ t → ∀ x, g s * (g t * x) = -(g t * (g s * x)) := fun s t h x => by
    rw [← mul_assoc, hanti s t h, neg_mul, mul_assoc]
  have a40 := hanti 4 0 (by decide)
  have a41 := hanti 4 1 (by decide)
  have a42 := hanti 4 2 (by decide)
  have a43 := hanti 4 3 (by decide)
  have b10 := a 1 0 (by decide)
  have b20 := a 2 0 (by decide)
  have b21 := a 2 1 (by decide)
  have b30 := a 3 0 (by decide)
  have b31 := a 3 1 (by decide)
  have b32 := a 3 2 (by decide)
  have b40 := a 4 0 (by decide)
  have b41 := a 4 1 (by decide)
  have b42 := a 4 2 (by decide)
  have b43 := a 4 3 (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [mul_assoc, mul_neg, neg_mul, neg_neg, mul_one, hsq, q, a40, a41, a42, a43, b10, b20,
      b21, b30, b31, b32, b40, b41, b42, b43]

theorem sq_of_rel {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (hrel : ∀ s t, γ s * γ t + γ t * γ s = if s = t then 2 else 0) (s : Fin 5) : γ s * γ s = 1 := by
  have h := hrel s s
  rw [ite_eq_left rfl, ← two_smul ℂ (γ s * γ s), ← two_smul_one] at h
  calc γ s * γ s = (1 / 2 : ℂ) • ((2 : ℂ) • (γ s * γ s)) := by
        rw [smul_smul]
        norm_num
    _ = (1 / 2 : ℂ) • ((2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by rw [h]
    _ = 1 := by
        rw [smul_smul]
        norm_num

theorem anti_of_rel {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (hrel : ∀ s t, γ s * γ t + γ t * γ s = if s = t then 2 else 0) (s t : Fin 5) (hst : s ≠ t) :
    γ s * γ t = -(γ t * γ s) := by
  have h := hrel s t
  rw [ite_eq_right hst] at h
  exact eq_neg_of_add_eq_zero_left h

theorem theta_comm_mul {J A B : Matrix (Fin 4) (Fin 4) ℂ} (hA : A * J = J * A.map star)
    (hB : B * J = J * B.map star) : A * B * J = J * (A * B).map star := by
  rw [map_star_mul, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]

/-- The product of five anticommuting shared observables of square one is `1` or `-1`. -/
theorem frame_product {J : Matrix (Fin 4) (Fin 4) ℂ} (hJ : IsPairing J)
    {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (hγ : ∀ s, IsSharedObservable J (γ s))
    (hrel : ∀ s t, γ s * γ t + γ t * γ s = if s = t then 2 else 0) :
    γ 0 * γ 1 * γ 2 * γ 3 * γ 4 = 1 ∨ γ 0 * γ 1 * γ 2 * γ 3 * γ 4 = -1 := by
  have hsq : ∀ s, γ s * γ s = 1 := sq_of_rel hrel
  have hanti : ∀ s t, s ≠ t → γ s * γ t = -(γ t * γ s) := anti_of_rel hrel
  obtain ⟨hrev, hc0, hc4, hinv⟩ := five_product_facts γ hsq hanti
  have hΘ : γ 0 * γ 1 * γ 2 * γ 3 * γ 4 * J = J * (γ 0 * γ 1 * γ 2 * γ 3 * γ 4).map star :=
    theta_comm_mul (theta_comm_mul (theta_comm_mul (theta_comm_mul (hγ 0).2.2 (hγ 1).2.2)
      (hγ 2).2.2) (hγ 3).2.2) (hγ 4).2.2
  have hh : ∀ s, (γ s)ᴴ = γ s := fun s => (hγ s).1
  have hherm0 : (γ 0 * γ 1 * γ 2 * γ 3 * γ 4)ᴴ = γ 4 * γ 3 * γ 2 * γ 1 * γ 0 := by
    simp only [Matrix.conjTranspose_mul, hh, Matrix.mul_assoc]
  obtain ⟨ω, hω⟩ : ∃ ω, ω = γ 0 * γ 1 * γ 2 * γ 3 * γ 4 := ⟨_, rfl⟩
  rw [← hω] at hrev hc0 hc4 hinv hΘ hherm0 ⊢
  rw [hrev] at hherm0 hinv
  -- `ω` is Hermitian, `ω ω = 1`, `ω` commutes with `Θ`, `γ₀` and `γ₄`
  have hlam : star (ω.trace / 4) = ω.trace / 4 := by
    have htr : star ω.trace = ω.trace := by rw [← Matrix.trace_conjTranspose, hherm0]
    simp [htr]
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = ω - (ω.trace / 4) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := ⟨_, rfl⟩
  have hY : IsSharedObservable J Y := by
    rw [hYdef]
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hherm0, hlam]
    · rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      push_cast
      ring
    · have hm : (ω - (ω.trace / 4) • (1 : Matrix (Fin 4) (Fin 4) ℂ)).map star =
          ω.map star - (ω.trace / 4) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
        rw [map_star_eq, map_star_eq, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_one, hlam, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
      rw [hm, sub_mul, hΘ, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  have hY0 : Y * γ 0 = γ 0 * Y := by
    rw [hYdef, sub_mul, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, hc0]
  have hY4 : Y * γ 4 = γ 4 * Y := by
    rw [hYdef, sub_mul, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, hc4]
  -- `Y = α γ₀`
  have hac0 := IsSharedObservable.anticomm hJ hY (hγ 0)
  rw [← hY0, ← two_smul ℂ (Y * γ 0)] at hac0
  obtain ⟨α, hα⟩ : ∃ α, α = (Y * γ 0).trace / 4 := ⟨_, rfl⟩
  have hYg : Y * γ 0 = α • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    calc Y * γ 0 = (1 / 2 : ℂ) • ((2 : ℂ) • (Y * γ 0)) := by
          rw [smul_smul]
          norm_num
      _ = (1 / 2 : ℂ) • (((Y * γ 0).trace / 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by rw [hac0]
      _ = α • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
          rw [smul_smul, hα]
          congr 1
          ring
  have hYα : Y = α • γ 0 := by
    calc Y = Y * (γ 0 * γ 0) := by rw [hsq, Matrix.mul_one]
      _ = Y * γ 0 * γ 0 := (Matrix.mul_assoc _ _ _).symm
      _ = α • γ 0 := by rw [hYg, smul_mul_assoc, Matrix.one_mul]
  -- `Y` also commutes with `γ₄`, so `α = 0`
  rw [hYα, smul_mul_assoc, mul_smul_comm, hanti 4 0 (by decide)] at hY4
  have hα0 : α = 0 := by
    have e1 : α • (γ 0 * γ 4) * (γ 4 * γ 0) = α • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      rw [smul_mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (γ 4) (γ 4), hsq, Matrix.one_mul, hsq]
    have e2 : α • -(γ 0 * γ 4) * (γ 4 * γ 0) = -(α • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
      rw [smul_neg, neg_mul, e1]
    rw [hY4, e2] at e1
    have e3 : -α = α := by simpa using congrFun (congrFun e1 0) 0
    linear_combination -e3 / 2
  have hω1 : ω = (ω.trace / 4) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    have h := hYdef
    rw [hYα, hα0, zero_smul] at h
    exact sub_eq_zero.1 h.symm
  obtain ⟨c, hc⟩ : ∃ c : ℂ, ω = c • (1 : Matrix (Fin 4) (Fin 4) ℂ) := ⟨_, hω1⟩
  rw [hc] at hinv ⊢
  have hcc : c * c = 1 := by
    have e : (c * c) • (1 : Matrix (Fin 4) (Fin 4) ℂ) = 1 := by
      calc (c * c) • (1 : Matrix (Fin 4) (Fin 4) ℂ) = c • (1 : Matrix (Fin 4) (Fin 4) ℂ) * c • 1 := by
            rw [smul_mul_assoc, mul_smul_comm, Matrix.one_mul, smul_smul]
        _ = 1 := hinv
    simpa using congrFun (congrFun e 0) 0
  rcases mul_self_eq_one_iff.1 hcc with h | h
  · left
    rw [h, one_smul]
  · right
    rw [h, neg_one_smul]

end ClosedDescription
