import Mathlib
import Problem.Graph

/-!
# Problem 7 (b), the vertex part: `det((1 + 4u²) I − u A)` with the eigenvalues of 5 (a)

Seat LC5. Over `ℤ[u]` (`u = X`), with `A` the adjacency matrix of `G` and the eigenvector matrix `P`
of `Problem.Graph`: `det((1 + 4u²) I − u A) = (1 − u)(1 − 4u)(1 − u + 4u²)¹⁰(1 + 3u + 4u²)⁵`.
This is the factor of order sixteen in `det(I − uB) = (1 − u²)²⁴ det((1 + 4u²) I − u A)`; that
reduction (the Ihara–Bass identity for `G`) is not formalized here.
-/

namespace Problem.VertexDet

open Problem.Graph Polynomial
open scoped Matrix

noncomputable section

/-- The constants `ℤ → ℤ[u]`. -/
abbrev cZ : ℤ →+* ℤ[X] := Polynomial.C

/-- The variable `u`. -/
abbrev uX : ℤ[X] := Polynomial.X

/-- `A` over `ℤ[u]`. -/
def AX : Matrix Vtx Vtx ℤ[X] := (G.adjMatrix ℤ).map cZ

/-- The eigenvector matrix over `ℤ[u]`. -/
def PX : Matrix Vtx Vtx ℤ[X] := P.map cZ

/-- `(1 + 4u²) I − u A`. -/
def MX : Matrix Vtx Vtx ℤ[X] := (1 + 4 * uX ^ 2) • (1 : Matrix Vtx Vtx ℤ[X]) - uX • AX

/-- The diagonal entries `1 + 4u² − u λ_Q`. -/
def dX (Q : Vtx) : ℤ[X] := 1 + 4 * uX ^ 2 - uX * cZ (eig Q)

/-- The eigenvalues over `ℤ[u]`. -/
def eX (Q : Vtx) : ℤ[X] := cZ (eig Q)

theorem AX_mul_PX : AX * PX = PX * Matrix.diagonal eX := by
  unfold AX PX eX
  rw [← Matrix.map_mul, adj_mul_P, Matrix.map_mul, Matrix.diagonal_map (map_zero cZ)]

theorem diag_dX :
    Matrix.diagonal dX = (1 + 4 * uX ^ 2) • (1 : Matrix Vtx Vtx ℤ[X]) - uX • Matrix.diagonal eX := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [dX, eX]
  · simp [h]

theorem MX_mul_PX : MX * PX = PX * Matrix.diagonal dX := by
  unfold MX
  rw [diag_dX]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, AX_mul_PX]

theorem det_PX : PX.det = cZ P.det := by
  unfold PX
  rw [RingHom.map_det, RingHom.mapMatrix_apply]

theorem det_PX_ne_zero : PX.det ≠ 0 := by
  rw [det_PX]
  exact Polynomial.C_ne_zero.2 det_P_ne_zero

theorem det_MX : MX.det = ∏ Q : Vtx, dX Q := by
  have h := congrArg Matrix.det MX_mul_PX
  have hd : (Matrix.diagonal dX).det = ∏ Q : Vtx, dX Q := Matrix.det_diagonal
  rw [Matrix.det_mul MX PX, Matrix.det_mul PX (Matrix.diagonal dX), hd,
    mul_comm MX.det PX.det] at h
  exact mul_left_cancel₀ det_PX_ne_zero h

/-- **Problem 7 (b)**, the factor of order sixteen: `det((1 + 4u²) I − u A) =
(1 − u)(1 − 4u)(1 − u + 4u²)¹⁰(1 + 3u + 4u²)⁵`, from the eigenvalues `5, 1, −3` (multiplicities
`1, 10, 5`) of Problem 5 (a). -/
theorem P7b_vertex_factor :
    MX.det = (1 - uX) * (1 - 4 * uX) * (1 - uX + 4 * uX ^ 2) ^ 10 *
      (1 + 3 * uX + 4 * uX ^ 2) ^ 5 := by
  rw [det_MX]
  have key : ∏ Q : Vtx, dX Q =
      ∏ b ∈ (Finset.univ : Finset Vtx).image eig,
        (1 + 4 * uX ^ 2 - uX * cZ b) ^ (Finset.univ.filter fun a : Vtx => eig a = b).card :=
    Finset.prod_comp (fun b : ℤ => 1 + 4 * uX ^ 2 - uX * cZ b) eig
  obtain ⟨h5, h1, h3⟩ := eig_mult
  have n5 : (5 : ℤ) ∉ ({1, -3} : Finset ℤ) := by decide +kernel
  have n1 : (1 : ℤ) ∉ ({-3} : Finset ℤ) := by decide +kernel
  rw [key, image_eig, Finset.prod_insert n5, Finset.prod_insert n1, Finset.prod_singleton,
    h5, h1, h3]
  have c5 : cZ 5 = 5 := map_ofNat cZ 5
  have c1 : cZ 1 = 1 := map_one cZ
  have c3 : cZ (-3) = -3 := by rw [map_neg, map_ofNat]
  rw [c5, c1, c3]
  ring

end

end Problem.VertexDet
