import Mathlib
import Problem.Det80a

/-!
# Theorem 3: the whole determinant of order eighty

Seat LC6. `B` is the first seat's matrix `Problem.Graph.B` on the eighty flags. Over `ℤ[u]` (`u = X`):

  `det (1 − u B) = (1 − u²)²⁴ (1 − u) (1 − 4u) (1 − u + 4u²)¹⁰ (1 + 3u + 4u²)⁵`   (`det80`),

assembled from `Problem.Det80a`: `det(1 − uB) = det(1 − u Mm)` (characters), `E (1 − u Mm) =
(1 − u²) − Â B̂` with `det E = (1 − u²)⁴⁰`, and Sylvester's identity for rectangular matrices
(`sylvester_gen`, from `Matrix.charpoly_mul_comm'`), which reduces the rank-sixteen correction to the
diagonal matrix of order sixteen with entries `1 − σ_Q u + 4u²`. The zeros (`quarter_simple`,
`roots_modulus`, `least_zero`) are in `Problem.Det80a`; `det80_map` identifies the polynomial there.
-/

namespace Problem.Det80

open Problem.Graph Polynomial
open scoped Matrix

noncomputable section

/-- Sylvester's identity for rectangular matrices (`Matrix.charpoly_mul_comm'`), evaluated at a
scalar `c`: `c^{|n|} det(c − AB) = c^{|m|} det(c − BA)`. -/
theorem sylvester_gen {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℤ[X]) (B : Matrix n m ℤ[X]) (c : ℤ[X]) :
    c ^ Fintype.card n * (Matrix.scalar m c - A * B).det =
      c ^ Fintype.card m * (Matrix.scalar n c - B * A).det := by
  have h2 := congrArg (Polynomial.eval c) (Matrix.charpoly_mul_comm' A B)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Matrix.eval_charpoly] at h2
  exact h2

/-- `det E = e` and `E N = S` give `e det N = det S`. -/
theorem det_step {n : Type*} [Fintype n] [DecidableEq n] {E N S : Matrix n n ℤ[X]} {e : ℤ[X]}
    (hE : E.det = e) (h : E * N = S) : e * N.det = S.det := by
  rw [← hE, ← Matrix.det_mul, h]

theorem step_E :
    cX ^ 40 * (1 - (X : ℤ[X]) • MX).det = (Matrix.scalar Flag cX - AX * BhX).det :=
  det_step det_EX EX_mul

theorem det_one_sub_MX :
    (1 - (X : ℤ[X]) • MX).det =
      cX ^ 24 * ∏ Q : Vtx, (1 + 4 * X ^ 2 - X * ((eig Q : ℤ) : ℤ[X])) := by
  apply cancel_lemma'
  rw [step_E, sylvester_gen AX BhX cX, det_vertex]

/-- **Theorem 3, the law: the whole determinant of order eighty.**
`det(1 − uB) = (1 − u²)²⁴ (1 − u)(1 − 4u)(1 − u + 4u²)¹⁰(1 + 3u + 4u²)⁵` in `ℤ[u]`, for the first
seat's `B` (entries `0` and `1` on the eighty flags). -/
theorem det80 :
    (1 - (X : ℤ[X]) • BX).det =
      (1 - X ^ 2) ^ 24 * (1 - X) * (1 - 4 * X) * (1 - X + 4 * X ^ 2) ^ 10 *
        (1 + 3 * X + 4 * X ^ 2) ^ 5 := by
  rw [det_one_sub_BX, det_one_sub_MX, prod_vertex, cX,
    show (1 + 4 * X ^ 2 - X * ((5 : ℤ) : ℤ[X])) = (1 - X) * (1 - 4 * X) by push_cast; ring,
    show (1 + 4 * X ^ 2 - X * ((1 : ℤ) : ℤ[X])) = 1 - X + 4 * X ^ 2 by push_cast; ring,
    show (1 + 4 * X ^ 2 - X * ((-3 : ℤ) : ℤ[X])) = 1 + 3 * X + 4 * X ^ 2 by push_cast; ring]
  simp only [mul_assoc]

/-- The determinant over `ℂ` is the polynomial `PC` whose zeros are described in `Problem.Det80a`. -/
theorem det80_map : ((1 - (X : ℤ[X]) • BX).det).map (Int.castRingHom ℂ) = PC := by
  rw [det80]
  simp [PC]

/-- **Theorem 3, the zeros**: `u = 1/4` is a simple zero of `det(1 − uB)`, every other zero has modulus
`1/2` or `1`, and so `1/4` is the zero of least modulus. -/
theorem det80_zeros :
    let P := ((1 - (X : ℤ[X]) • BX).det).map (Int.castRingHom ℂ)
    P.IsRoot (1 / 4) ∧ P.rootMultiplicity (1 / 4) = 1 ∧
      (∀ z : ℂ, P.IsRoot z → z = 1 / 4 ∨ ‖z‖ = 1 / 2 ∨ ‖z‖ = 1) ∧
      (∀ z : ℂ, P.IsRoot z → z ≠ 1 / 4 → 1 / 4 < ‖z‖) := by
  intro P
  have hP : P = PC := det80_map
  rw [hP]
  exact ⟨quarter_root, quarter_simple, roots_modulus, least_zero⟩

end

end Problem.Det80
