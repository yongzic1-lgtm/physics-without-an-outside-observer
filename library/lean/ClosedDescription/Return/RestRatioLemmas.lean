import Mathlib
import Problem.Graph
import ClosedDescription.Return.RestEnergy
import ClosedDescription.Source.TurnMarks
import ClosedDescription.Weights.LabelSet

/-!
# Lemmas for the ratio of the rest energies

Facts of the figure and of finite matrices that the chapter `RestRatio` uses.

* The graph of the sixteen joint outcomes read in the real numbers: five lines at every outcome
  (`adj_row_real`, `adj_mul_ones`) and `A² = 3 - 2A + 2J` (`adj_sq_real`, `adj_mul_adj`); the Laplacian of the
  library is the number of the lines at an outcome less the adjacency, `5 - A` (`laplacian_real`,
  `laplacian_real_degree`).
* The resolvent: for `s` outside `0, 4, 8`, `(L - s)⁻¹ = ((7 - s) + A - (2/s) J)/((4 - s)(8 - s))`
  (`laplacian_sub_mul_resolvent`, `inv_laplacian_sub`, `isUnit_det_laplacian_sub`); for a unit source at an
  outcome with two lines against a unit sink at the origin, `b · (L - s)⁻¹ b = 2 (7 - s)/((4 - s)(8 - s))`
  (`source_resolvent_source`).
* A matrix with one entry `c` on three indices: `det (1 - C) = 1 - 3c` (`det_one_sub_const`); on `n` indices
  the trace of its powers is `(n c)^m` (`pow_const_succ`, `trace_pow_const_succ`).
* The turn: from the origin along the line in and then along the line out, the outcome `{h, k}`
  (`step_step_vEmpty`); the three other lines are the complement of `{h, k}` (`others_eq_sdiff`,
  `card_others_type`); six of the ten labels avoid a given line (`card_labels_avoiding`).
* A sum against the mean numbers of the occurrences between two occurrences of a turn
  (`sum_erase_mul_of_eq_one`).

Thing: the sixteen joint outcomes with their five lines (`Problem.Graph`), the Laplacian and the unit source of the library (`RestEnergy`), the three other lines of a turn (`TurnMarks`) and the labels (`LabelSet`).
Unknown: the resolvent of the Laplacian, the determinant and the traces of a matrix with one entry, the far end of a turn.
Uses: `Problem.Graph` (`Vtx`, `G`, `step`, `vEmpty`, `degree_eq_five`); `RestEnergy` (`laplacian`, `source`, `adj_sq_int`, `two_set_facts`); `TurnMarks` (`others`, `card_others`); `LabelSet.twoLine`; Mathlib.
Gives: `laplacian_real`, `laplacian_real_degree`, `inv_laplacian_sub`, `isUnit_det_laplacian_sub`, `source_resolvent_source`, `det_one_sub_const`, `trace_pow_const_succ`, `step_step_vEmpty`, `others_eq_sdiff`, `card_others_type`, `card_labels_avoiding`, `sum_erase_mul_of_eq_one`.
-/

namespace ClosedDescription.RestRatio

open Problem.Graph
open scoped Matrix

noncomputable section

/-! ## The graph of the sixteen outcomes in the real numbers -/

/-- An entry of the adjacency matrix in the reals is its integer entry. -/
theorem adjMatrix_real (S T : Vtx) : G.adjMatrix ℝ S T = ((G.adjMatrix ℤ S T : ℤ) : ℝ) := by
  rw [SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

/-- Five lines at every outcome: every row of the adjacency matrix adds up to five. -/
theorem adj_row_int : ∀ S : Vtx, ∑ T, G.adjMatrix ℤ S T = 5 := by
  decide +kernel

theorem adj_row_real (S : Vtx) : ∑ T, G.adjMatrix ℝ S T = 5 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (adj_row_int S)
  simp only [Int.cast_sum, Int.cast_ofNat, ← adjMatrix_real] at h
  exact h

/-- `A² = 3 - 2A + 2J` in the reals (`RestEnergy.adj_sq_int`). -/
theorem adj_sq_real (S U : Vtx) :
    ∑ T, G.adjMatrix ℝ S T * G.adjMatrix ℝ T U =
      3 * (if S = U then 1 else 0) - 2 * G.adjMatrix ℝ S U + 2 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (RestEnergy.adj_sq_int S U)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_ofNat, Int.cast_ite,
    Int.cast_one, Int.cast_zero, ← adjMatrix_real] at h
  exact h

/-- `A² = 3 - 2A + 2J`, as matrices. -/
theorem adj_mul_adj :
    G.adjMatrix ℝ * G.adjMatrix ℝ = (3 : ℝ) • (1 : Matrix Vtx Vtx ℝ) - (2 : ℝ) • G.adjMatrix ℝ +
      (2 : ℝ) • Matrix.of (fun _ _ : Vtx => (1 : ℝ)) := by
  ext S U
  rw [Matrix.mul_apply, adj_sq_real S U]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
    smul_eq_mul, mul_one]

/-- `A J = 5 J`: five lines at every outcome. -/
theorem adj_mul_ones :
    G.adjMatrix ℝ * Matrix.of (fun _ _ : Vtx => (1 : ℝ)) =
      (5 : ℝ) • Matrix.of (fun _ _ : Vtx => (1 : ℝ)) := by
  ext S U
  simp only [Matrix.mul_apply, Matrix.of_apply, mul_one, Matrix.smul_apply, smul_eq_mul, adj_row_real]

/-- **The Laplacian of the library read in the reals** is `5 - A`. -/
theorem laplacian_real :
    RestEnergy.laplacian.map (fun q : ℚ => (q : ℝ)) =
      (5 : ℝ) • (1 : Matrix Vtx Vtx ℝ) - G.adjMatrix ℝ := by
  ext S T
  simp only [RestEnergy.laplacian, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    SimpleGraph.adjMatrix_apply, smul_eq_mul]
  split_ifs <;> norm_num

/-- **The Laplacian is the number of the lines at an outcome less the adjacency**: the `5` of the library is the
degree of every outcome. -/
theorem laplacian_real_degree :
    RestEnergy.laplacian.map (fun q : ℚ => (q : ℝ)) =
      Matrix.diagonal (fun S => (G.degree S : ℝ)) - G.adjMatrix ℝ := by
  rw [laplacian_real]
  ext S T
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, degree_eq_five,
    smul_eq_mul]
  split_ifs <;> norm_num

/-! ## The resolvent of the Laplacian -/

/-- **The resolvent**: outside `0, 4, 8`, `(L - s) ((7 - s) + A - (2/s) J)/((4 - s)(8 - s)) = 1`. -/
theorem laplacian_sub_mul_resolvent (s : ℝ) (h0 : s ≠ 0) (h4 : s ≠ 4) (h8 : s ≠ 8) :
    (RestEnergy.laplacian.map (fun q : ℚ => (q : ℝ)) - s • (1 : Matrix Vtx Vtx ℝ)) *
      (((4 - s) * (8 - s))⁻¹ • ((7 - s) • (1 : Matrix Vtx Vtx ℝ) + G.adjMatrix ℝ -
        (2 / s) • Matrix.of (fun _ _ : Vtx => (1 : ℝ)))) = 1 := by
  have hM : RestEnergy.laplacian.map (fun q : ℚ => (q : ℝ)) - s • (1 : Matrix Vtx Vtx ℝ) =
      (5 - s) • (1 : Matrix Vtx Vtx ℝ) - G.adjMatrix ℝ := by
    rw [laplacian_real]
    module
  have hMA : ((5 - s) • (1 : Matrix Vtx Vtx ℝ) - G.adjMatrix ℝ) * G.adjMatrix ℝ =
      (5 - s) • G.adjMatrix ℝ - ((3 : ℝ) • (1 : Matrix Vtx Vtx ℝ) - (2 : ℝ) • G.adjMatrix ℝ +
        (2 : ℝ) • Matrix.of (fun _ _ : Vtx => (1 : ℝ))) := by
    rw [sub_mul, Matrix.smul_mul, one_mul, adj_mul_adj]
  have hMJ : ((5 - s) • (1 : Matrix Vtx Vtx ℝ) - G.adjMatrix ℝ) * Matrix.of (fun _ _ : Vtx => (1 : ℝ)) =
      (-s) • Matrix.of (fun _ _ : Vtx => (1 : ℝ)) := by
    rw [sub_mul, Matrix.smul_mul, one_mul, adj_mul_ones]
    module
  have h2s : (2 / s) * (-s) = -2 := by
    rw [mul_neg, div_mul_cancel₀ (2 : ℝ) h0]
  have key : ((5 - s) • (1 : Matrix Vtx Vtx ℝ) - G.adjMatrix ℝ) *
      ((7 - s) • (1 : Matrix Vtx Vtx ℝ) + G.adjMatrix ℝ - (2 / s) • Matrix.of (fun _ _ : Vtx => (1 : ℝ))) =
      ((4 - s) * (8 - s)) • (1 : Matrix Vtx Vtx ℝ) := by
    rw [mul_sub, mul_add, Matrix.mul_smul, Matrix.mul_smul, mul_one, hMA, hMJ, smul_smul, h2s]
    module
  have hc : ((4 - s) * (8 - s))⁻¹ * ((4 - s) * (8 - s)) = 1 :=
    inv_mul_cancel₀ (mul_ne_zero (sub_ne_zero.2 (Ne.symm h4)) (sub_ne_zero.2 (Ne.symm h8)))
  rw [hM, Matrix.mul_smul, key, smul_smul, hc, one_smul]

/-- The inverse of `L - s` outside `0, 4, 8`. -/
theorem inv_laplacian_sub (s : ℝ) (h0 : s ≠ 0) (h4 : s ≠ 4) (h8 : s ≠ 8) :
    (RestEnergy.laplacian.map (fun q : ℚ => (q : ℝ)) - s • (1 : Matrix Vtx Vtx ℝ))⁻¹ =
      ((4 - s) * (8 - s))⁻¹ • ((7 - s) • (1 : Matrix Vtx Vtx ℝ) + G.adjMatrix ℝ -
        (2 / s) • Matrix.of (fun _ _ : Vtx => (1 : ℝ))) :=
  Matrix.inv_eq_right_inv (laplacian_sub_mul_resolvent s h0 h4 h8)

/-- `L - s` is invertible outside `0, 4, 8`. -/
theorem isUnit_det_laplacian_sub (s : ℝ) (h0 : s ≠ 0) (h4 : s ≠ 4) (h8 : s ≠ 8) :
    IsUnit (RestEnergy.laplacian.map (fun q : ℚ => (q : ℝ)) - s • (1 : Matrix Vtx Vtx ℝ)).det :=
  Matrix.isUnit_det_of_right_inverse (laplacian_sub_mul_resolvent s h0 h4 h8)

/-! ## The unit source of the library in the real numbers -/

/-- The source `δ_F - δ_o` read in the reals. -/
theorem source_real_apply (F S : Vtx) :
    ((RestEnergy.source F S : ℚ) : ℝ) = (if S = F then 1 else 0) - (if S = vEmpty then 1 else 0) := by
  simp only [RestEnergy.source, Pi.sub_apply, Pi.single_apply]
  split_ifs <;> norm_num

/-- The source against a vector: the difference of its values at the two ends. -/
theorem dot_source_real (F : Vtx) (w : Vtx → ℝ) :
    (fun S => ((RestEnergy.source F S : ℚ) : ℝ)) ⬝ᵥ w = w F - w vEmpty := by
  simp only [dotProduct, source_real_apply, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- A matrix applied to the source: the difference of two of its columns. -/
theorem mulVec_source_real (M : Matrix Vtx Vtx ℝ) (F S : Vtx) :
    (M *ᵥ fun T => ((RestEnergy.source F T : ℚ) : ℝ)) S = M S F - M S vEmpty := by
  simp only [Matrix.mulVec, dotProduct, source_real_apply, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **The source against its field**: for an outcome `F` with two lines, the unit source at `F` against the unit
sink at the origin, taken against the resolvent applied to it, is `2 (7 - s)/((4 - s)(8 - s))`. -/
theorem source_resolvent_source (F : Vtx) (hF : F.1.card = 2) (s : ℝ) :
    (fun S => ((RestEnergy.source F S : ℚ) : ℝ)) ⬝ᵥ
      ((((4 - s) * (8 - s))⁻¹ • ((7 - s) • (1 : Matrix Vtx Vtx ℝ) + G.adjMatrix ℝ -
        (2 / s) • Matrix.of (fun _ _ : Vtx => (1 : ℝ)))) *ᵥ fun S => ((RestEnergy.source F S : ℚ) : ℝ)) =
      2 * (7 - s) / ((4 - s) * (8 - s)) := by
  obtain ⟨hFo, hadj⟩ := RestEnergy.two_set_facts F hF
  have hadj' : ¬ G.Adj vEmpty F := fun h => hadj h.symm
  rw [dot_source_real, mulVec_source_real, mulVec_source_real]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
    SimpleGraph.adjMatrix_apply, smul_eq_mul, hFo, Ne.symm hFo, hadj, hadj', SimpleGraph.irrefl, ↓reduceIte]
  ring

/-! ## A matrix with one entry -/

/-- **The determinant of one less a matrix with one entry `c` on three indices**: `1 - 3c`. -/
theorem det_one_sub_const {ι : Type*} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι = 3) (c : ℝ) :
    (1 - Matrix.of fun (_ : ι) (_ : ι) => c).det = 1 - 3 * c := by
  rw [← Matrix.det_reindex_self (Fintype.equivFinOfCardEq hι)]
  have hre : Matrix.reindex (Fintype.equivFinOfCardEq hι) (Fintype.equivFinOfCardEq hι)
      (1 - Matrix.of fun (_ : ι) (_ : ι) => c) = 1 - Matrix.of fun (_ : Fin 3) (_ : Fin 3) => c := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.of_apply, EmbeddingLike.apply_eq_iff_eq]
  rw [hre, Matrix.det_fin_three]
  norm_num [Matrix.one_apply]
  ring

/-- The powers of a matrix with one entry `c` on `n` indices: the entry of the `(m+1)`-th power is
`n^m c^(m+1)`. -/
theorem pow_const_succ {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ) (m : ℕ) :
    (Matrix.of fun (_ : ι) (_ : ι) => c) ^ (m + 1) =
      Matrix.of fun (_ : ι) (_ : ι) => (Fintype.card ι : ℝ) ^ m * c ^ (m + 1) := by
  induction m with
  | zero =>
    ext i j
    simp
  | succ m ih =>
    rw [pow_succ (Matrix.of fun (_ : ι) (_ : ι) => c) (m + 1), ih]
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

/-- **The trace of the powers** of a matrix with one entry `c` on `n` indices: `(n c)^(m+1)`. -/
theorem trace_pow_const_succ {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ) (m : ℕ) :
    ((Matrix.of fun (_ : ι) (_ : ι) => c) ^ (m + 1)).trace = ((Fintype.card ι : ℝ) * c) ^ (m + 1) := by
  rw [pow_const_succ, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.of_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-! ## The turn -/

/-- **The far end of a turn**: from the origin along the line in `k` and then along the line out `h ≠ k`, the
outcome `{h, k}`. -/
theorem step_step_vEmpty : ∀ h k : Fin 5, h ≠ k → (step (step vEmpty k) h).1 = {h, k} := by
  decide +kernel

/-- The three other lines are the complement of the line out and the line in. -/
theorem others_eq_sdiff : ∀ h k : Fin 5, TurnMarks.others h k = Finset.univ \ {h, k} := by
  decide +kernel

/-- Three other lines, as a type. -/
theorem card_others_type {h k : Fin 5} (hhk : h ≠ k) : Fintype.card (TurnMarks.others h k) = 3 := by
  rw [Fintype.card_coe, TurnMarks.card_others hhk]

/-- **Six labels avoid a line**: of the ten outcomes with two lines, six do not hold a given line. -/
theorem card_labels_avoiding : ∀ h : Fin 5, (LabelSet.twoLine.filter fun y : Vtx => h ∉ y.1).card = 6 := by
  decide +kernel

/-! ## Mean numbers of occurrences -/

/-- With the mean numbers `v = 1` of the occurrences away from a turn `e`, a sum against them, `e` counted
once, is the plain sum. -/
theorem sum_erase_mul_of_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] (f v : ι → ℚ) (e : ι)
    (hv : ∀ τ, τ ≠ e → v τ = 1) :
    ∑ τ ∈ Finset.univ.erase e, f τ * v τ + f e = ∑ τ, f τ := by
  have h1 : ∑ τ ∈ Finset.univ.erase e, f τ * v τ = ∑ τ ∈ Finset.univ.erase e, f τ :=
    Finset.sum_congr rfl fun τ hτ => by rw [hv τ (Finset.ne_of_mem_erase hτ), mul_one]
  rw [h1]
  exact Finset.sum_erase_add _ _ (Finset.mem_univ e)

end

end ClosedDescription.RestRatio
