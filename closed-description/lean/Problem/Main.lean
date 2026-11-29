import Problem.OneSpace
import Problem.Tables
import Problem.Graph
import Problem.Fixed
import Problem.VertexDet
import Problem.FirstSteps
import Problem.PairDefs
import Problem.Pair
import Problem.Phases
import Problem.LineStates
import Problem.System

/-!
# `Problem.main`: the one problem of `ONE_PROBLEM.tex`

Seat LC5. The hypotheses of `Problem.main` are exactly (G1) and (G2) of `ONE_PROBLEM.tex`, for an
arbitrary `n ≥ 2` and an arbitrary unitary `J` with `Θ v = J v̄` (`OneSpace.Theta`), `P_v` the orthogonal
projector on `span {v, Θ v}` (`OneSpace.IsOrthProjOnto`, unique by `OneSpace.IsOrthProjOnto.unique`).
The conclusion `Problem.Answer n J` bundles the parts of the answer to (F1)–(F5) that are proved:

* from (G1), (G2): `n = 4`, `Jᵀ = -J`, `Θ² = -I`, `⟨Θ v, v⟩ = 0` (F1, the numbers and the relation);
* for the explicit frame of `Problem.Pair` (`J = I₂ ⊗ [[0,1],[-1,0]]` over `ℤ[i]`): the Clifford
  relations and the product of the five `γ_s` (F1, the relations), the sixteen points as joint
  eigenvectors, orthonormal and complete, the odd sign patterns empty and the even ones lines, the phases
  of the labels and their squares (F2);
* the graph `G` on the sixteen points: 16 vertices, 40 edges, five at each vertex, one label per edge,
  no triangle, two common neighbours, connected, not bipartite, the eigenvectors and the characteristic
  polynomial; the closed subsets (F2);
* the two tables for every `k ≥ 2` (F3);
* the matrix of order eighty: row and column sums four, and every fixed vector `ψ ≥ 0` is constant (F4,
  the fixed vectors);
* the factor of order sixteen of `det(I − zB)`: `det((1 + 4z²) I − zA)` (F4, partial);
* the algebraic part of (S): its data `M_* = 296`, `C_h = 60`, `C_s = 59`, `f_* = 9/250`,
  `s_* = 1/13`, `o = 1/72`; the equation of the five marks has exactly the solutions `x = 19`,
  `x = −16` with the same ten distances; the weights are selected at `(5, 10)` and `(3, 8)`
  (`A₂ = 9/250`, `A₃ = 1/72`); `F(1) = 1`, `F'(1) = 16`, `Φ(1) = −1/19` (F4, F5).

What is not in `main` is listed in `LEAN_STATUS.md` under "Not yet in the main theorem".
-/

namespace Problem

open Matrix
open scoped Kronecker

/-- The proved part of the answer to (F1)–(F5) for given `n`, `J`. -/
structure Answer (n : ℕ) (J : Matrix (Fin n) (Fin n) ℂ) : Prop where
  /-- (F1) `n = 4`. -/
  n_eq_four : n = 4
  /-- (F1) `Jᵀ = -J`. -/
  J_antisymm : J.transpose = -J
  /-- (F1) `Θ² = -I`. -/
  Theta_sq : ∀ v : Fin n → ℂ, OneSpace.Theta J (OneSpace.Theta J v) = -v
  /-- (F1) `⟨Θ v, v⟩ = 0` for every `v`. -/
  inner_Theta_zero : ∀ v : Fin n → ℂ, star (OneSpace.Theta J v) ⬝ᵥ v = 0
  /-- (F1) the explicit frame: `J` real antisymmetric unitary, the `γ_s` in `V₄`. -/
  frame_J : Pair.J.transpose = -Pair.J ∧ Pair.J * Pair.J.conjTranspose = 1 ∧ Pair.J * Pair.J = -1
  frame_in_V4 : ∀ s : Fin 5, (Pair.γ s).conjTranspose = Pair.γ s ∧
    Pair.γ s * Pair.J = Pair.J * (Pair.γ s).map star ∧ (Pair.γ s).trace = 0
  /-- (F1) the relations `γ_s γ_t + γ_t γ_s = 2 δ_{st}` and the product `γ₁⋯γ₅ = -I`. -/
  frame_relations : ∀ s t : Fin 5, Pair.γ s * Pair.γ t + Pair.γ t * Pair.γ s = if s = t then 2 else 0
  frame_product : Pair.γ 0 * Pair.γ 1 * Pair.γ 2 * Pair.γ 3 * Pair.γ 4 = -1
  /-- (F2) the `T_s = γ_s ⊗ γ_s`: commuting Hermitian involutions with product `I`. -/
  T_facts : (∀ s t : Fin 5, Pair.T s * Pair.T t = Pair.T t * Pair.T s) ∧
    (∀ s, (Pair.T s).conjTranspose = Pair.T s) ∧ (∀ s, Pair.T s * Pair.T s = 1) ∧
    Pair.T 0 * Pair.T 1 * Pair.T 2 * Pair.T 3 * Pair.T 4 = 1
  /-- (F2) the sixteen points: joint eigenvectors, orthogonal, complete. -/
  points_eigen : ∀ S : Finset (Fin 5), Even S.card → ∀ s : Fin 5,
    Pair.T s *ᵥ Pair.u S = Pair.sgn s S • Pair.u S
  points_orthogonal : ∀ S S' : Finset (Fin 5), Even S.card → Even S'.card →
    star (Pair.u S) ⬝ᵥ Pair.u S' = if S = S' then 4 else 0
  points_complete : ∀ p q : Fin 4 × Fin 4,
    ∑ S ∈ Pair.evens, Pair.u S p * star (Pair.u S q) = if p = q then 4 else 0
  /-- (F2) the number of points: the joint eigenspaces over `ℂ` are zero for odd sign patterns and
  lines for even ones. -/
  points_odd : ∀ S : Finset (Fin 5), Odd S.card → ∀ Φ, Pair.JointEigen S Φ → Φ = 0
  points_even : ∀ S : Finset (Fin 5), Even S.card → ∀ Φ, (Pair.JointEigen S Φ ↔ ∃ c : ℂ, Φ = c • Pair.uC S)
  /-- (F2) the labels move the points: `L_t |S⟩ = a_t(S) |S △ g_t⟩`, `|a_t(S)| = 1`, and the product of
  the phases around every square `s, t, s, t` (`s ≠ t`) is `−1`. -/
  phases : ∀ S : Finset (Fin 5), Even S.card → ∀ t : Fin 5,
    Pair.L t *ᵥ Pair.u S = Pair.ph t S • Pair.u (symmDiff S (Pair.g t)) ∧
      Pair.ph t S * star (Pair.ph t S) = 1
  phase_squares : ∀ S : Finset (Fin 5), Even S.card → ∀ s t : Fin 5, s ≠ t →
    Pair.ph s S * Pair.ph t (symmDiff S (Pair.g s)) *
      Pair.ph s (symmDiff (symmDiff S (Pair.g s)) (Pair.g t)) * Pair.ph t (symmDiff S (Pair.g t)) = -1
  /-- (F2) the line states: `⟨Ω|ρ_v ⊗ ρ_w|Ω⟩ = ¼ Tr(ρ_v ρ_w) = (1 + v·w)/16` for `v, w ∈ {±e_s}`
  (unnormalized, see `Problem.LineStates`). -/
  line_states : ∀ s t : Fin 5, ∀ a b : Fin 2,
    star Pair.Om ⬝ᵥ (((1 + Pair.pm a • Pair.γ s) ⊗ₖ (1 + Pair.pm b • Pair.γ t)) *ᵥ Pair.Om) =
        4 * (1 + Pair.pm a * Pair.pm b * if s = t then 1 else 0) ∧
      ((1 + Pair.pm a • Pair.γ s) * (1 + Pair.pm b • Pair.γ t)).trace =
        4 * (1 + Pair.pm a * Pair.pm b * if s = t then 1 else 0)
  /-- (F2) the graph on the points (Problem 5 (a)). -/
  graph : Fintype.card Graph.Vtx = 16 ∧ Graph.G.edgeFinset.card = 40 ∧ (∀ S, Graph.G.degree S = 5) ∧
    (∀ S T : Graph.Vtx, Graph.G.Adj S T → ∃! t : Fin 5, T.1 = symmDiff S.1 (Graph.g t)) ∧
    Graph.G.CliqueFree 3 ∧
    (∀ S T : Graph.Vtx, S ≠ T → ¬ Graph.G.Adj S T →
      (Graph.G.neighborFinset S ∩ Graph.G.neighborFinset T).card = 2) ∧
    Graph.G.Connected ∧ ¬ Graph.G.IsBipartite ∧
    (∀ Q : Graph.Vtx, Graph.G.adjMatrix ℤ *ᵥ Graph.chi Q = (5 - 2 * (Q.1.card : ℤ)) • Graph.chi Q) ∧
    (∀ Q Q' : Graph.Vtx, ∑ S, Graph.chi Q S * Graph.chi Q' S = if Q = Q' then 16 else 0) ∧
    ((Finset.univ.filter fun Q : Graph.Vtx => Graph.eig Q = 5).card = 1 ∧
      (Finset.univ.filter fun Q : Graph.Vtx => Graph.eig Q = 1).card = 10 ∧
      (Finset.univ.filter fun Q : Graph.Vtx => Graph.eig Q = -3).card = 5) ∧
    (Graph.G.adjMatrix ℤ).charpoly =
      (Polynomial.X - Polynomial.C 5) * (Polynomial.X - Polynomial.C 1) ^ 10 *
        (Polynomial.X - Polynomial.C (-3)) ^ 5
  /-- (F2) the only subsets closed under the five labels are `∅` and everything (Problem 5 (d)). -/
  closed_subsets : ∀ X : Set Graph.Vtx,
    (∀ S ∈ X, ∀ t : Fin 5, Graph.step S t ∈ X) ↔ X = ∅ ∨ X = Set.univ
  /-- (F3) the two tables, for every `k ≥ 2`. -/
  table_Xi : ∀ k : ℕ, 2 ≤ k → ∀ Ξ : Matrix (Fin k) (Fin k) ℂ, Tables.CommutesPerm Ξ →
    Ξ.conjTranspose * Ξ = 1 → Tables.IsScalar (Ξ * Ξ) → ¬ Tables.IsScalar Ξ →
    ∃ φ : ℝ, Ξ = Complex.exp ((φ : ℂ) * Complex.I) • ((2 / (k : ℂ)) • Tables.ones k ℂ - 1)
  table_X : ∀ k : ℕ, 2 ≤ k → ∀ X : Matrix (Fin k) (Fin k) ℝ, (∀ i j, 0 ≤ X i j) →
    (∀ i, X i i = 0) → Tables.CommutesPerm X → (∀ i, ∑ j, X i j = 1) →
    X = (1 / ((k : ℝ) - 1)) • (Tables.ones k ℝ - 1) ∧ ∀ j, ∑ i, X i j = 1
  /-- (F4) the matrix of order eighty: rows and columns add up to four. -/
  B_sums : (∀ x : Graph.Flag, ∑ y, Graph.B x y = 4) ∧ (∀ y : Graph.Flag, ∑ x, Graph.B x y = 4)
  /-- (F4) every vector `ψ ≥ 0`, `ψ ≠ 0` with `ψ = u B ψ`, `u > 0`, has `u = 1/4` and is constant. -/
  fixed_vectors : ∀ (ψ : Graph.Flag → ℝ), (∀ x, 0 ≤ ψ x) → ψ ≠ 0 → ∀ u : ℝ, 0 < u →
    (∀ x, ψ x = u * ∑ y, (Graph.B x y : ℝ) * ψ y) → u = 1 / 4 ∧ ∃ c : ℝ, ∀ x, ψ x = c
  /-- (F5) the equation of the five marks: exactly `x = 19`, `x = −16`, with the same distances. -/
  marks : (∀ x : ℝ, (System.dists x).sum / 10 = 16 / 2 ↔ x = 19 ∨ x = -16) ∧
    System.dists 19 = System.dists (-16)
  /-- (F5) the weights: selected at `(m', n) = (5, 10)` and `(3, 8)`. -/
  weights : (∀ w : Fin 5 × Fin 5 → ℝ, ∑ j, w j = 1 → (∀ j, (System.aw j - 9 / 250) * w j = 0) →
      w = fun j => if j = (4, 4) then 1 else 0) ∧
    (∀ w : Fin 5 × Fin 5 → ℝ, ∑ j, w j = 1 → (∀ j, (System.aw j - 1 / 72) * w j = 0) →
      w = fun j => if j = (2, 3) then 1 else 0)
  /-- (F4) `F(1) = 1`, `F'(1) = 16`, `Φ(1) = −1/19`. -/
  F_Phi : System.Fz 1 = 1 ∧ HasDerivAt System.Fz 16 1 ∧ System.Phiz 1 = -1 / 19
  /-- (F4) the factor of order sixteen of `det(I − zB)`:
  `det((1 + 4z²) I − z A) = (1 − z)(1 − 4z)(1 − z + 4z²)¹⁰(1 + 3z + 4z²)⁵`. -/
  vertex_factor : VertexDet.MX.det = (1 - VertexDet.uX) * (1 - 4 * VertexDet.uX) *
    (1 - VertexDet.uX + 4 * VertexDet.uX ^ 2) ^ 10 * (1 + 3 * VertexDet.uX + 4 * VertexDet.uX ^ 2) ^ 5
  /-- (S), data: `M_* = 296` first steps, `C_h = 60`, `C_s = 59` (`s ≠ h`), for every label `h`. -/
  data_M_C : ∀ h : Fin 5, (FirstSteps.K h).card = 74 ∧ (FirstSteps.firstSteps h).card = 296 ∧
    ∀ s : Fin 5, ((FirstSteps.firstSteps h).filter fun q => q.2 = s).card =
      if s = h then 60 else 59
  /-- (S), data: `f_* = 9/250 = 10 (12/200)²` (the masses arriving at the ten two-sets). -/
  data_f : ∑ y ∈ Finset.univ.filter (fun y : Graph.Vtx => y.1.card = 2),
      (∑ s : Fin 5, ∑ x ∈ System.over2, (1 / 4 : ℚ) * (Graph.B (y, s) x : ℚ) * (1 / 50)) ^ 2 =
        9 / 250 ∧ (9 / 250 : ℚ) = 10 * (12 / 200) ^ 2
  /-- (S), data: `s_* = −Φ(χ³) = 1/13` for `χ = ±i`; `o = 1/72`; `A₂ = 9/250`, `A₃ = 1/72`. -/
  data_s_o_A : (∀ χ : ℂ, (χ = Complex.I ∨ χ = -Complex.I) → -System.PhiC (χ ^ 3) = 1 / 13) ∧
    (∀ o : ℝ, 6 * (1 - 1 / 13) * o = 1 / 13 ↔ o = 1 / 72) ∧
    (∑ j, System.aw j * (if j = ((4, 4) : Fin 5 × Fin 5) then 1 else 0) = 9 / 250 ∧
      ∑ j, System.aw j * (if j = ((2, 3) : Fin 5 × Fin 5) then 1 else 0) = 1 / 72 ∧
      (1 / 72 : ℝ) = 8 * (1 / 24) ^ 2)

/-- **The main theorem.** For `n ≥ 2` and unitary `J`, (G1) and (G2) of `ONE_PROBLEM.tex` imply the
proved part `Answer n J` of the answer. -/
theorem main (n : ℕ) (hn : 2 ≤ n) (J : Matrix (Fin n) (Fin n) ℂ)
    (hJ : J ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (G1 : ∃ c : ℝ, ∀ v : Fin n → ℂ, OneSpace.IsUnitVec v →
      ‖star (OneSpace.Theta J v) ⬝ᵥ v‖ = c)
    (G2 : ∀ v : Fin n → ℂ, OneSpace.IsUnitVec v → ∃ v' : Fin n → ℂ, OneSpace.IsUnitVec v' ∧
      ∃ P P' : Matrix (Fin n) (Fin n) ℂ, OneSpace.IsOrthProjOnto P v (OneSpace.Theta J v) ∧
        OneSpace.IsOrthProjOnto P' v' (OneSpace.Theta J v') ∧ P + P' = 1) :
    Answer n J := by
  obtain ⟨hT, hTT, h0, _heven, h4⟩ := OneSpace.given_conditions hn J hJ G1 G2
  refine
    { n_eq_four := h4
      J_antisymm := hT
      Theta_sq := hTT
      inner_Theta_zero := h0
      frame_J := Pair.J_facts
      frame_in_V4 := Pair.P3c_frame_in_V4
      frame_relations := Pair.P3c_relations
      frame_product := Pair.P3c_product
      T_facts := Pair.P4a
      points_eigen := Pair.P4b_eigen
      points_orthogonal := Pair.P4b_orthogonal
      points_complete := Pair.P4b_complete
      points_odd := Pair.P4b_odd_zero
      points_even := Pair.P4b_even_line
      phases := Pair.P4c_phases
      phase_squares := Pair.P4c_square
      line_states := Pair.P4f_line_states
      graph := Graph.P5a
      closed_subsets := Graph.P5d_closed_subsets
      table_Xi := fun k hk Ξ hc hu hs hns => Tables.P6a_reflection hk Ξ hc hu hs hns
      table_X := ?_
      B_sums := Graph.P7a_row_column_sums
      fixed_vectors := fun ψ hψ hne u hu h => Fixed.P7d_fixed_vectors ψ hψ hne u hu h
      marks := ⟨System.P13_marks, System.P13_same_distances⟩
      weights := ⟨System.P13_weights_two, System.P13_weights_three⟩
      F_Phi := ⟨System.F_one, System.F_hasDerivAt_one, System.Phi_one⟩
      vertex_factor := VertexDet.P7b_vertex_factor
      data_M_C := FirstSteps.P12a_counts
      data_f := System.P12b_first
      data_s_o_A := ⟨System.P12b_second, System.P13_o, System.P13_A⟩ }
  intro k hk X hn0 hz hc hrow
  obtain ⟨u, _, hX, hiff, hcol⟩ := Tables.P6b_stochastic hk X hn0 hz hc
  have hu : u = 1 / ((k : ℝ) - 1) := hiff.1 hrow
  refine ⟨?_, hcol hrow⟩
  rw [← hu]
  exact hX

end Problem
