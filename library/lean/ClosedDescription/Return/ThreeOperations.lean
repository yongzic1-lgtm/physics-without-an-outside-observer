import Mathlib
import ClosedDescription.Return.RestEnergy
import ClosedDescription.Return.CompleteReturn
import ClosedDescription.Return.Reading
import ClosedDescription.Return.RecurrencePhase

/-!
# The three operations of one return

The amplitude of one recurrence of a transition, `RecurrencePhase.amplitude`, is a product of three factors:
the characteristic function of the count of the detections, the value at the origin of the transmission at the
phase `v`, and `e^{-ivs}`. The last two are one thing: the endpoint amplitude, between the two ends `o` and `F`
of the turn, of the evolution of the turn coupled to its own field taken on its level, followed by the
transmission at the origin between two records of the origin; divided by the same amplitude at the phase zero.

* **One identity** (`endpoint_factorization`). The record at the origin `Po` is a projector of rank one,
  `Po X Po = X_oo Po`; hence `Ps E = c Ps` gives `(Ps E Po X Po)_{F o} = c Ps_{F o} X_oo`.
* **The level is an eigenvalue of the turn coupled to its field.** `H = [[wo, wF bᵀ], [wF b, L]]` on `Unit ⊕ Vtx`
  (`coupled`), with the Laplacian `L`, the source `b = δ_F - δ_o` and the two couplings `wo = (-a)⁵`,
  `wF = (-a)³` of the level equation, `a = 5/38`, is symmetric (`coupledTurn_transpose`). The field of the
  source, `x = ((7 - t) b + A b)/((4 - t)(8 - t))`, solves `(L - t) x = b`, with `b·x = H_b(t)`,
  `x_F = -x_o = H_b(t)/2` and `x·x = H_b'(t)` (`field_of_source`). At the level `s`, `ψ = (1, -wF x)` is an
  eigenvector (`level_eigenvector`), and `s` is the only negative eigenvalue (`negative_eigenvalue_iff`): for
  `t < 0` the matrix `L - t` is strictly diagonally dominant, and `CompleteReturn.coupled_eigen_iff` with
  `RestEnergy.level_unique` decides. The level is simple (`level_eigenspace`), so the projector `Ps` on `ψ` is
  the spectral projector of the level; its residue between the two ends is `-(a³ H_b(s)/2)²/(1 + a⁶ x·x) < 0`
  (`residue_between_ends`).
* **The evolution on the level** (`evolution_on_level`): `Ps Hⁿ = sⁿ Ps`, and over `ℂ`
  `Pc e^{-ivH} = e^{-ivs} Pc`, from `P X = c P ⟹ P e^X = e^c P` in a complete normed algebra
  (`mul_exp_eq_of_mul_eq`), matrices carrying the operator norm of `ℓ^∞`.
* **The transmission at the origin at the phase `v`** (`transmission_at_origin`): `T_v = (1 - P) + (2/5)^{iv} P`,
  `P` the projector on the channel, has `T_0 = 1`, `T_v T_v' = T_{v+v'}`, the entry
  `RecurrencePhase.atOrigin (x ↦ x^{iv})` at the origin, and `T_v = exp (iv ln (2/5) P)`.
* **The three operations** (`three_operations_ratio`, `amplitude_eq_three_operations`):
  `(Pc E_v Po T_v Po)_{F o} / Pc_{F o} = e^{-ivs} atOrigin (x ↦ x^{iv})`; the amplitude of a recurrence at the
  level is the characteristic function of its detections times this one endpoint amplitude. The division has a
  meaning because the residue is not zero.

`three_operations` gathers the eigenvector, the uniqueness of the negative eigenvalue, the residue that is not
zero, and the amplitude as three operations.

Thing: one return of a transition: its detections, the transmission at the origin, the turn coupled to its own field.
Unknown: the amplitude of the return at a phase.
Uses: `RestEnergy.laplacian`, `source`, `adj_sq_int`, `two_set_facts`, `response`, `response_eq`, `channelProjector`, `transmission_spectrum`, `levelEquation`, `level`, `level_neg`, `level_root`, `level_unique`; `CompleteReturn.levelEquation_eq`, `coupled_eigen_iff`; `RecurrencePhase.originWeight`, `originWeight_eq`, `atOrigin`, `amplitude`; `Reading.returnPMF`, `detectionsOf`; `Problem.Graph.G`, `vEmpty`; Mathlib (block matrices, the matrix exponential and its series, Gershgorin's theorem, derivatives).
Gives: `coupled`, `endpoint_factorization` (1), `coupledTurn_transpose` (2), `field_of_source` (3), `level_eigenvector` (4), `negative_eigenvalue_iff` (5), `level_eigenspace`, `residue_between_ends` (6), `evolution_on_level`, `mul_exp_eq_of_mul_eq` (7), `transmission_at_origin` (8), `three_operations_ratio`, `amplitude_eq_three_operations` (9), `three_operations` (10).
-/

namespace ClosedDescription.ThreeOperations

open Problem.Graph MeasureTheory
open scoped Matrix

noncomputable section

/-! ## One identity -/

/-- **One identity.** The record at the origin is a projector of rank one, `Po X Po = X_oo Po`; hence, when
`Ps E = c Ps`, the endpoint amplitude `(Ps E Po X Po)_{F o}` is `c Ps_{F o} X_oo`. -/
theorem endpoint_factorization {𝕜 ι : Type*} [CommRing 𝕜] [Fintype ι] [DecidableEq ι]
    (Ps E X : Matrix ι ι 𝕜) (c : 𝕜) (hE : Ps * E = c • Ps) (o F : ι) :
    Matrix.single o o (1 : 𝕜) * X * Matrix.single o o 1 = X o o • Matrix.single o o (1 : 𝕜) ∧
      (Ps * E * Matrix.single o o 1 * X * Matrix.single o o 1 : Matrix ι ι 𝕜) F o = c * Ps F o * X o o := by
  have h1 : Matrix.single o o (1 : 𝕜) * X * Matrix.single o o 1 = X o o • Matrix.single o o (1 : 𝕜) := by
    rw [Matrix.single_mul_mul_single, one_mul, mul_one, Matrix.smul_single, smul_eq_mul, mul_one]
  refine ⟨h1, ?_⟩
  have h2 : (Ps * E * Matrix.single o o 1 * X * Matrix.single o o 1 : Matrix ι ι 𝕜) =
      (c * X o o) • (Ps * Matrix.single o o (1 : 𝕜)) := by
    rw [hE, Matrix.mul_assoc (c • Ps * Matrix.single o o 1) X, Matrix.mul_assoc (c • Ps),
      ← Matrix.mul_assoc (Matrix.single o o 1) X, h1, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      mul_comm (X o o) c]
  rw [h2, Matrix.smul_apply, Matrix.mul_single_apply_same, smul_eq_mul, mul_one]
  ring

/-! ## The turn coupled to its field -/

/-- The turn coupled to its field: the turn (the index `Sum.inl ()`) returns directly with `wo`, emits and
receives its field with `wF` at the difference `b` of its two endpoints, and the field (the indices
`Sum.inr S`) propagates by `L`. -/
def coupled {n : Type*} {𝕜 : Type*} [Mul 𝕜] (L : Matrix n n 𝕜) (b : n → 𝕜) (wo wF : 𝕜) :
    Matrix (Unit ⊕ n) (Unit ⊕ n) 𝕜 :=
  Matrix.fromBlocks (fun _ _ => wo) (fun _ j => wF * b j) (fun i _ => wF * b i) L

/-- An entry of a matrix applied to a vector. -/
theorem mulVec_apply_sum {m n 𝕜 : Type*} [Fintype n] [NonUnitalNonAssocSemiring 𝕜]
    (M : Matrix m n 𝕜) (v : n → 𝕜) (i : m) : M.mulVec v i = ∑ j, M i j * v j := rfl

/-- The coupled pair is symmetric when the propagation is. -/
theorem coupled_transpose {n : Type*} {𝕜 : Type*} [Mul 𝕜] (L : Matrix n n 𝕜) (b : n → 𝕜) (wo wF : 𝕜)
    (hL : Lᵀ = L) : (coupled L b wo wF)ᵀ = coupled L b wo wF := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · rfl
  · rfl
  · exact congrFun (congrFun hL i) j

/-- The four blocks of the coupled pair, entry by entry. -/
theorem coupled_inl_inl {n : Type*} {𝕜 : Type*} [Mul 𝕜] (L : Matrix n n 𝕜) (b : n → 𝕜) (wo wF : 𝕜)
    (u u' : Unit) : coupled L b wo wF (Sum.inl u) (Sum.inl u') = wo := rfl

theorem coupled_inl_inr {n : Type*} {𝕜 : Type*} [Mul 𝕜] (L : Matrix n n 𝕜) (b : n → 𝕜) (wo wF : 𝕜)
    (u : Unit) (j : n) : coupled L b wo wF (Sum.inl u) (Sum.inr j) = wF * b j := rfl

theorem coupled_inr_inl {n : Type*} {𝕜 : Type*} [Mul 𝕜] (L : Matrix n n 𝕜) (b : n → 𝕜) (wo wF : 𝕜)
    (i : n) (u : Unit) : coupled L b wo wF (Sum.inr i) (Sum.inl u) = wF * b i := rfl

theorem coupled_inr_inr {n : Type*} {𝕜 : Type*} [Mul 𝕜] (L : Matrix n n 𝕜) (b : n → 𝕜) (wo wF : 𝕜)
    (i j : n) : coupled L b wo wF (Sum.inr i) (Sum.inr j) = L i j := rfl

/-- The row of the turn: `wo η + wF (b · ζ)`. -/
theorem coupled_mulVec_inl {n : Type*} [Fintype n] {𝕜 : Type*} [CommRing 𝕜] (L : Matrix n n 𝕜)
    (b : n → 𝕜) (wo wF : 𝕜) (φ : Unit ⊕ n → 𝕜) :
    (coupled L b wo wF).mulVec φ (Sum.inl ()) =
      wo * φ (Sum.inl ()) + wF * (b ⬝ᵥ fun j => φ (Sum.inr j)) := by
  rw [mulVec_apply_sum, Fintype.sum_sum_type,
    Fintype.sum_eq_single () (fun x hx => absurd (Subsingleton.elim x ()) hx)]
  simp only [coupled_inl_inl, coupled_inl_inr, dotProduct, Finset.mul_sum, mul_assoc]

/-- The rows of the field: `wF η b_i + (L ζ)_i`. -/
theorem coupled_mulVec_inr {n : Type*} [Fintype n] {𝕜 : Type*} [CommRing 𝕜] (L : Matrix n n 𝕜)
    (b : n → 𝕜) (wo wF : 𝕜) (φ : Unit ⊕ n → 𝕜) (i : n) :
    (coupled L b wo wF).mulVec φ (Sum.inr i) =
      wF * b i * φ (Sum.inl ()) + L.mulVec (fun j => φ (Sum.inr j)) i := by
  rw [mulVec_apply_sum, Fintype.sum_sum_type,
    Fintype.sum_eq_single () (fun x hx => absurd (Subsingleton.elim x ()) hx), mulVec_apply_sum]
  simp only [coupled_inr_inl, coupled_inr_inr]

/-! ## The setting over the reals -/

/-- The Laplacian `L = 5 - A` of the graph of the joint outcomes, with its entries in `ℝ`. -/
def laplacianR : Matrix Vtx Vtx ℝ := RestEnergy.laplacian.map (fun q : ℚ => (q : ℝ))

/-- The source `b = δ_F - δ_o` of the turn, with its entries in `ℝ`. -/
def sourceR (F : Vtx) : Vtx → ℝ := fun S => (RestEnergy.source F S : ℝ)

/-- The direct return of the turn, `wo = (-a)⁵`, `a = 5/38`. -/
def directReturn : ℝ := (-(5 / 38)) ^ 5

/-- The emission and the reception of the field of the turn, `wF = (-a)³` each. -/
def fieldCoupling : ℝ := (-(5 / 38)) ^ 3

/-- The turn coupled to its field, `H = [[wo, wF bᵀ], [wF b, L]]`. -/
def coupledTurn (F : Vtx) : Matrix (Unit ⊕ Vtx) (Unit ⊕ Vtx) ℝ :=
  coupled laplacianR (sourceR F) directReturn fieldCoupling

theorem adjMatrix_real (S T : Vtx) : G.adjMatrix ℝ S T = ((G.adjMatrix ℤ S T : ℤ) : ℝ) := by
  rw [SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

/-- `A² = 3 - 2 A + 2 J` over the reals. -/
theorem adj_sq_real (S U : Vtx) :
    ∑ T, G.adjMatrix ℝ S T * G.adjMatrix ℝ T U =
      3 * (if S = U then 1 else 0) - 2 * G.adjMatrix ℝ S U + 2 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (RestEnergy.adj_sq_int S U)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_ofNat, Int.cast_ite,
    Int.cast_one, Int.cast_zero, ← adjMatrix_real] at h
  exact h

/-- Five lines at every joint outcome. -/
theorem adj_row_sum_int : ∀ S : Vtx, ∑ T, G.adjMatrix ℤ S T = 5 := by
  decide +kernel

theorem adj_row_sum (S : Vtx) : ∑ T, G.adjMatrix ℝ S T = 5 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (adj_row_sum_int S)
  simp only [Int.cast_sum, Int.cast_ofNat, ← adjMatrix_real] at h
  exact h

theorem adj_self (S : Vtx) : G.adjMatrix ℝ S S = 0 := by
  simp [SimpleGraph.adjMatrix_apply]

theorem laplacianR_eq : laplacianR = (5 : ℝ) • (1 : Matrix Vtx Vtx ℝ) - G.adjMatrix ℝ := by
  ext S T
  simp only [laplacianR, RestEnergy.laplacian, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, SimpleGraph.adjMatrix_apply, smul_eq_mul]
  split_ifs <;> norm_num

theorem laplacianR_transpose : laplacianRᵀ = laplacianR := by
  rw [laplacianR_eq]
  ext S T
  have hA : G.adjMatrix ℝ T S = G.adjMatrix ℝ S T := by
    have h := congrFun (congrFun (SimpleGraph.transpose_adjMatrix (α := ℝ) G) S) T
    rwa [Matrix.transpose_apply] at h
  have h1 : (1 : Matrix Vtx Vtx ℝ) T S = (1 : Matrix Vtx Vtx ℝ) S T := by
    by_cases h : S = T
    · rw [h]
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]
  rw [Matrix.transpose_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, hA,
    h1]

theorem sourceR_eq (F : Vtx) : sourceR F = Pi.single F (1 : ℝ) - Pi.single vEmpty 1 := by
  funext S
  simp only [sourceR, RestEnergy.source, Pi.sub_apply, Pi.single_apply]
  split_ifs <;> norm_num

/-- The source against a vector: the difference of its values at the two ends. -/
theorem sourceR_dotProduct (F : Vtx) (v : Vtx → ℝ) : sourceR F ⬝ᵥ v = v F - v vEmpty := by
  rw [sourceR_eq]
  simp only [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A matrix applied to the source: the difference of two of its columns. -/
theorem mulVec_sourceR (M : Matrix Vtx Vtx ℝ) (F S : Vtx) :
    M.mulVec (sourceR F) S = M S F - M S vEmpty := by
  rw [mulVec_apply_sum, sourceR_eq]
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem sourceR_apply_self (F : Vtx) (hF : F.1.card = 2) : sourceR F F = 1 := by
  have hFo := (RestEnergy.two_set_facts F hF).1
  rw [sourceR_eq]
  simp [hFo]

theorem sourceR_apply_origin (F : Vtx) (hF : F.1.card = 2) : sourceR F vEmpty = -1 := by
  have hFo := (RestEnergy.two_set_facts F hF).1
  rw [sourceR_eq]
  simp [Ne.symm hFo]

theorem adj_sourceR_self (F : Vtx) (hF : F.1.card = 2) : (G.adjMatrix ℝ).mulVec (sourceR F) F = 0 := by
  obtain ⟨-, hadj⟩ := RestEnergy.two_set_facts F hF
  rw [mulVec_sourceR]
  simp [SimpleGraph.adjMatrix_apply, hadj]

theorem adj_sourceR_origin (F : Vtx) (hF : F.1.card = 2) :
    (G.adjMatrix ℝ).mulVec (sourceR F) vEmpty = 0 := by
  obtain ⟨-, hadj⟩ := RestEnergy.two_set_facts F hF
  have hadj' : ¬ G.Adj vEmpty F := fun h => hadj h.symm
  rw [mulVec_sourceR]
  simp [SimpleGraph.adjMatrix_apply, hadj']

/-- On the source, `A² b = 3 b - 2 A b`. -/
theorem adj_sq_sourceR (F S : Vtx) :
    (G.adjMatrix ℝ).mulVec ((G.adjMatrix ℝ).mulVec (sourceR F)) S =
      3 * sourceR F S - 2 * (G.adjMatrix ℝ).mulVec (sourceR F) S := by
  rw [mulVec_apply_sum (G.adjMatrix ℝ) ((G.adjMatrix ℝ).mulVec (sourceR F)) S]
  simp only [mulVec_sourceR]
  simp only [mul_sub, Finset.sum_sub_distrib, adj_sq_real, sourceR_eq, Pi.sub_apply, Pi.single_apply]
  ring

/-- `(L - t) ((7 - t) b + A b) = (4 - t)(8 - t) b` for every real `t`. -/
theorem resolvent_sourceR (F : Vtx) (t : ℝ) :
    (laplacianR - t • (1 : Matrix Vtx Vtx ℝ)).mulVec
        ((7 - t) • sourceR F + (G.adjMatrix ℝ).mulVec (sourceR F)) =
      ((4 - t) * (8 - t)) • sourceR F := by
  funext S
  have hA := adj_sq_sourceR F S
  rw [laplacianR_eq]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hA]
  ring

/-! ## The field of the source -/

/-- The field of the source at `t`: `x = ((7 - t) b + A b)/((4 - t)(8 - t))`. -/
def sourceField (F : Vtx) (t : ℝ) : Vtx → ℝ :=
  fun S => ((7 - t) * sourceR F S + ((G.adjMatrix ℝ).mulVec (sourceR F)) S) / ((4 - t) * (8 - t))

theorem sourceField_eq_smul (F : Vtx) (t : ℝ) :
    sourceField F t =
      ((4 - t) * (8 - t))⁻¹ • ((7 - t) • sourceR F + (G.adjMatrix ℝ).mulVec (sourceR F)) := by
  funext S
  simp only [sourceField, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

theorem resolvent_sourceField (F : Vtx) (t : ℝ) (ht : (4 - t) * (8 - t) ≠ 0) :
    (laplacianR - t • (1 : Matrix Vtx Vtx ℝ)).mulVec (sourceField F t) = sourceR F := by
  rw [sourceField_eq_smul, Matrix.mulVec_smul, resolvent_sourceR, smul_smul, inv_mul_cancel₀ ht, one_smul]

theorem sourceField_apply_self (F : Vtx) (hF : F.1.card = 2) (t : ℝ) :
    sourceField F t F = (7 - t) / ((4 - t) * (8 - t)) := by
  simp only [sourceField, sourceR_apply_self F hF, adj_sourceR_self F hF]
  ring

theorem sourceField_apply_origin (F : Vtx) (hF : F.1.card = 2) (t : ℝ) :
    sourceField F t vEmpty = -((7 - t) / ((4 - t) * (8 - t))) := by
  simp only [sourceField, sourceR_apply_origin F hF, adj_sourceR_origin F hF]
  ring

theorem sourceR_dot_sourceField (F : Vtx) (hF : F.1.card = 2) (t : ℝ) (h4 : t ≠ 4) (h8 : t ≠ 8) :
    sourceR F ⬝ᵥ sourceField F t = RestEnergy.response t := by
  rw [sourceR_dotProduct, sourceField_apply_self F hF, sourceField_apply_origin F hF,
    RestEnergy.response_eq t h4 h8]
  ring

theorem sourceField_apply_self_eq (F : Vtx) (hF : F.1.card = 2) (t : ℝ) (h4 : t ≠ 4) (h8 : t ≠ 8) :
    sourceField F t F = RestEnergy.response t / 2 := by
  rw [sourceField_apply_self F hF, RestEnergy.response_eq t h4 h8]
  ring

theorem sourceField_apply_origin_eq (F : Vtx) (hF : F.1.card = 2) (t : ℝ) (h4 : t ≠ 4) (h8 : t ≠ 8) :
    sourceField F t vEmpty = -(RestEnergy.response t / 2) := by
  rw [sourceField_apply_origin F hF, RestEnergy.response_eq t h4 h8]
  ring

theorem sourceField_dot_self (F : Vtx) (hF : F.1.card = 2) (t : ℝ) (h4 : t ≠ 4) (h8 : t ≠ 8) :
    sourceField F t ⬝ᵥ sourceField F t = (3 / 2) / (4 - t) ^ 2 + (1 / 2) / (8 - t) ^ 2 := by
  have h4' : (4 : ℝ) - t ≠ 0 := sub_ne_zero.2 (Ne.symm h4)
  have h8' : (8 : ℝ) - t ≠ 0 := sub_ne_zero.2 (Ne.symm h8)
  have hbb : sourceR F ⬝ᵥ sourceR F = 2 := by
    rw [sourceR_dotProduct, sourceR_apply_self F hF, sourceR_apply_origin F hF]
    norm_num
  have hbA : sourceR F ⬝ᵥ (G.adjMatrix ℝ).mulVec (sourceR F) = 0 := by
    rw [sourceR_dotProduct, adj_sourceR_self F hF, adj_sourceR_origin F hF]
    norm_num
  have hAb : (G.adjMatrix ℝ).mulVec (sourceR F) ⬝ᵥ sourceR F = 0 := by
    rw [dotProduct_comm]
    exact hbA
  have hAA : (G.adjMatrix ℝ).mulVec (sourceR F) ⬝ᵥ (G.adjMatrix ℝ).mulVec (sourceR F) = 6 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, SimpleGraph.transpose_adjMatrix,
      dotProduct_comm, sourceR_dotProduct, adj_sq_sourceR, adj_sq_sourceR, sourceR_apply_self F hF,
      sourceR_apply_origin F hF, adj_sourceR_self F hF, adj_sourceR_origin F hF]
    norm_num
  have huu : ((7 - t) • sourceR F + (G.adjMatrix ℝ).mulVec (sourceR F)) ⬝ᵥ
      ((7 - t) • sourceR F + (G.adjMatrix ℝ).mulVec (sourceR F)) = 2 * (7 - t) ^ 2 + 6 := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hbb, hbA,
      hAb, hAA]
    ring
  rw [sourceField_eq_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, huu]
  field_simp
  ring

/-- `H_b'(t) = (3/2)/(4 - t)² + (1/2)/(8 - t)²`. -/
theorem hasDerivAt_response (t : ℝ) (h4 : t ≠ 4) (h8 : t ≠ 8) :
    HasDerivAt RestEnergy.response ((3 / 2) / (4 - t) ^ 2 + (1 / 2) / (8 - t) ^ 2) t := by
  have h4' : (4 : ℝ) - t ≠ 0 := sub_ne_zero.2 (Ne.symm h4)
  have h8' : (8 : ℝ) - t ≠ 0 := sub_ne_zero.2 (Ne.symm h8)
  have d4 : HasDerivAt (fun y : ℝ => 4 - y) (-1) t := (hasDerivAt_id t).const_sub 4
  have d8 : HasDerivAt (fun y : ℝ => 8 - y) (-1) t := (hasDerivAt_id t).const_sub 8
  have e4 : HasDerivAt (fun y : ℝ => 3 / 2 * (4 - y)⁻¹) (3 / 2 * (-(-1) / (4 - t) ^ 2)) t :=
    (d4.inv h4').const_mul (3 / 2 : ℝ)
  have e8 : HasDerivAt (fun y : ℝ => 1 / 2 * (8 - y)⁻¹) (1 / 2 * (-(-1) / (8 - t) ^ 2)) t :=
    (d8.inv h8').const_mul (1 / 2 : ℝ)
  have hfun : RestEnergy.response = fun y : ℝ => 3 / 2 * (4 - y)⁻¹ + 1 / 2 * (8 - y)⁻¹ := by
    funext y
    simp only [RestEnergy.response]
    ring
  rw [hfun]
  convert e4.add e8 using 1
  ring

/-- **The field of the source at the level**: `(L - s) x = b`, `b·x = H_b(s)`, `x_F = -x_o = H_b(s)/2`,
`x·x = (3/2)/(4 - s)² + (1/2)/(8 - s)² = H_b'(s)`. -/
theorem field_of_source (F : Vtx) (hF : F.1.card = 2) :
    (laplacianR - RestEnergy.level • (1 : Matrix Vtx Vtx ℝ)).mulVec (sourceField F RestEnergy.level) =
        sourceR F ∧
      sourceR F ⬝ᵥ sourceField F RestEnergy.level = RestEnergy.response RestEnergy.level ∧
      sourceField F RestEnergy.level F = RestEnergy.response RestEnergy.level / 2 ∧
      sourceField F RestEnergy.level vEmpty = -(RestEnergy.response RestEnergy.level / 2) ∧
      sourceField F RestEnergy.level ⬝ᵥ sourceField F RestEnergy.level =
        (3 / 2) / (4 - RestEnergy.level) ^ 2 + (1 / 2) / (8 - RestEnergy.level) ^ 2 ∧
      HasDerivAt RestEnergy.response
        (sourceField F RestEnergy.level ⬝ᵥ sourceField F RestEnergy.level) RestEnergy.level := by
  have hs := RestEnergy.level_neg
  have h4 : RestEnergy.level ≠ 4 := (by linarith : RestEnergy.level < 4).ne
  have h8 : RestEnergy.level ≠ 8 := (by linarith : RestEnergy.level < 8).ne
  have hD : (4 - RestEnergy.level) * (8 - RestEnergy.level) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 (Ne.symm h4)) (sub_ne_zero.2 (Ne.symm h8))
  refine ⟨resolvent_sourceField F _ hD, sourceR_dot_sourceField F hF _ h4 h8,
    sourceField_apply_self_eq F hF _ h4 h8, sourceField_apply_origin_eq F hF _ h4 h8,
    sourceField_dot_self F hF _ h4 h8, ?_⟩
  rw [sourceField_dot_self F hF _ h4 h8]
  exact hasDerivAt_response _ h4 h8

/-! ## The eigenvector of the level -/

/-- The eigenvector of the level: `ψ = (1, -wF x)`, `x` the field of the source at the level. -/
def levelVector (F : Vtx) : Unit ⊕ Vtx → ℝ :=
  Sum.elim (fun _ => 1) (fun S => -(fieldCoupling * sourceField F RestEnergy.level S))

theorem levelVector_inl (F : Vtx) : levelVector F (Sum.inl ()) = 1 := rfl

theorem levelVector_inr (F : Vtx) :
    (fun j => levelVector F (Sum.inr j)) = (-fieldCoupling) • sourceField F RestEnergy.level := by
  funext j
  simp only [levelVector, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, neg_mul]

theorem levelVector_ne_zero (F : Vtx) : levelVector F ≠ 0 := by
  intro h
  have h1 := congrFun h (Sum.inl ())
  rw [levelVector_inl, Pi.zero_apply] at h1
  exact one_ne_zero h1

/-- The level equation with the two couplings: `wo - wF² H_b(s) = s`. -/
theorem level_root_couplings :
    directReturn - fieldCoupling ^ 2 * RestEnergy.response RestEnergy.level = RestEnergy.level := by
  have h := RestEnergy.level_root
  rw [CompleteReturn.levelEquation_eq] at h
  simp only [directReturn, fieldCoupling]
  linarith

theorem coupledTurn_mulVec_levelVector (F : Vtx) (hF : F.1.card = 2) :
    (coupledTurn F).mulVec (levelVector F) = RestEnergy.level • levelVector F := by
  have hs := RestEnergy.level_neg
  have h4 : RestEnergy.level ≠ 4 := (by linarith : RestEnergy.level < 4).ne
  have h8 : RestEnergy.level ≠ 8 := (by linarith : RestEnergy.level < 8).ne
  have hD : (4 - RestEnergy.level) * (8 - RestEnergy.level) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 (Ne.symm h4)) (sub_ne_zero.2 (Ne.symm h8))
  have hres := resolvent_sourceField F RestEnergy.level hD
  have hLx : ∀ S, laplacianR.mulVec (sourceField F RestEnergy.level) S =
      sourceR F S + RestEnergy.level * sourceField F RestEnergy.level S := by
    intro S
    have h := congrFun hres S
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at h
    linarith
  have hbx := sourceR_dot_sourceField F hF RestEnergy.level h4 h8
  have hroot := level_root_couplings
  funext i
  rcases i with u | S
  · cases u
    rw [coupledTurn, coupled_mulVec_inl, levelVector_inr, dotProduct_smul, hbx]
    simp only [Pi.smul_apply, levelVector_inl, smul_eq_mul]
    linear_combination hroot
  · rw [coupledTurn, coupled_mulVec_inr, levelVector_inr, Matrix.mulVec_smul]
    simp only [Pi.smul_apply, levelVector_inl, smul_eq_mul, hLx S]
    simp only [levelVector, Sum.elim_inr]
    ring

/-- **The eigenvector**: `H ψ = s ψ`, `ψ ≠ 0`. -/
theorem level_eigenvector (F : Vtx) (hF : F.1.card = 2) :
    (coupledTurn F).mulVec (levelVector F) = RestEnergy.level • levelVector F ∧ levelVector F ≠ 0 :=
  ⟨coupledTurn_mulVec_levelVector F hF, levelVector_ne_zero F⟩

/-! ## The only negative eigenvalue -/

/-- For `t < 0` the matrix `L - t` is strictly diagonally dominant: its determinant is not zero. -/
theorem det_shift_ne_zero (t : ℝ) (ht : t < 0) : (laplacianR - t • (1 : Matrix Vtx Vtx ℝ)).det ≠ 0 := by
  apply det_ne_zero_of_sum_row_lt_diag
  intro k
  have hdiag : (laplacianR - t • (1 : Matrix Vtx Vtx ℝ)) k k = 5 - t := by
    rw [laplacianR_eq]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, adj_self]
    ring
  have hoff : ∀ j ∈ Finset.univ.erase k,
      ‖(laplacianR - t • (1 : Matrix Vtx Vtx ℝ)) k j‖ = G.adjMatrix ℝ k j := by
    intro j hj
    have hkj : k ≠ j := fun h => Finset.ne_of_mem_erase hj h.symm
    rw [laplacianR_eq]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hkj, smul_eq_mul, mul_zero,
      zero_sub, sub_zero, norm_neg]
    rw [SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hoff, hdiag, Finset.sum_erase_eq_sub (Finset.mem_univ k), adj_row_sum, adj_self,
    Real.norm_eq_abs, abs_of_pos (by linarith)]
  linarith

/-- Where `L - t` is invertible, its inverse carries the source to its field. -/
theorem inv_mulVec_sourceR (F : Vtx) (t : ℝ) (hdet : IsUnit (laplacianR - t • (1 : Matrix Vtx Vtx ℝ)).det)
    (ht : (4 - t) * (8 - t) ≠ 0) :
    (laplacianR - t • (1 : Matrix Vtx Vtx ℝ))⁻¹.mulVec (sourceR F) = sourceField F t := by
  rw [← resolvent_sourceField F t ht, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec]

/-- **The only negative eigenvalue** of the turn coupled to its field is the level. -/
theorem negative_eigenvalue_iff (F : Vtx) (hF : F.1.card = 2) :
    ∀ t : ℝ, t < 0 → ((∃ φ : Unit ⊕ Vtx → ℝ, φ ≠ 0 ∧ (coupledTurn F).mulVec φ = t • φ) ↔
      t = RestEnergy.level) := by
  intro t ht
  constructor
  · rintro ⟨φ, hφ, hH⟩
    have h4 : t ≠ 4 := (by linarith : t < 4).ne
    have h8 : t ≠ 8 := (by linarith : t < 8).ne
    have hD : (4 - t) * (8 - t) ≠ 0 := mul_ne_zero (sub_ne_zero.2 (Ne.symm h4)) (sub_ne_zero.2 (Ne.symm h8))
    have hdet : IsUnit (laplacianR - t • (1 : Matrix Vtx Vtx ℝ)).det :=
      isUnit_iff_ne_zero.2 (det_shift_ne_zero t ht)
    have h1 : directReturn * φ (Sum.inl ()) + fieldCoupling * (sourceR F ⬝ᵥ fun j => φ (Sum.inr j)) =
        t * φ (Sum.inl ()) := by
      have h := congrFun hH (Sum.inl ())
      rw [coupledTurn, coupled_mulVec_inl] at h
      simpa only [Pi.smul_apply, smul_eq_mul] using h
    have h2 : (fieldCoupling * φ (Sum.inl ())) • sourceR F + laplacianR.mulVec (fun j => φ (Sum.inr j)) =
        t • fun j => φ (Sum.inr j) := by
      funext i
      have h := congrFun hH (Sum.inr i)
      rw [coupledTurn, coupled_mulVec_inr] at h
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
      linear_combination h
    have hne : φ (Sum.inl ()) ≠ 0 ∨ (fun j => φ (Sum.inr j)) ≠ 0 := by
      by_contra hcon
      simp only [not_or, ne_eq, not_not] at hcon
      apply hφ
      funext i
      rcases i with u | j
      · cases u
        exact hcon.1
      · exact congrFun hcon.2 j
    have hcond := (CompleteReturn.coupled_eigen_iff laplacianR (sourceR F) directReturn fieldCoupling t
      hdet).1 ⟨φ (Sum.inl ()), fun j => φ (Sum.inr j), hne, h1, h2⟩
    rw [inv_mulVec_sourceR F t hdet hD, sourceR_dot_sourceField F hF t h4 h8] at hcond
    have hlev : RestEnergy.levelEquation t = 0 := by
      rw [CompleteReturn.levelEquation_eq]
      simp only [directReturn, fieldCoupling] at hcond
      linarith
    exact RestEnergy.level_unique.unique ⟨ht, hlev⟩ ⟨RestEnergy.level_neg, RestEnergy.level_root⟩
  · rintro rfl
    exact ⟨levelVector F, levelVector_ne_zero F, coupledTurn_mulVec_levelVector F hF⟩

/-- The level is a simple eigenvalue: every eigenvector of the level is a multiple of `ψ`. -/
theorem level_eigenspace (F : Vtx) (φ : Unit ⊕ Vtx → ℝ)
    (hφ : (coupledTurn F).mulVec φ = RestEnergy.level • φ) :
    φ = φ (Sum.inl ()) • levelVector F := by
  have hs := RestEnergy.level_neg
  have h4 : RestEnergy.level ≠ 4 := (by linarith : RestEnergy.level < 4).ne
  have h8 : RestEnergy.level ≠ 8 := (by linarith : RestEnergy.level < 8).ne
  have hD : (4 - RestEnergy.level) * (8 - RestEnergy.level) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 (Ne.symm h4)) (sub_ne_zero.2 (Ne.symm h8))
  have hres := resolvent_sourceField F RestEnergy.level hD
  have hLx : ∀ S, laplacianR.mulVec (sourceField F RestEnergy.level) S =
      sourceR F S + RestEnergy.level * sourceField F RestEnergy.level S := by
    intro S
    have h := congrFun hres S
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at h
    linarith
  -- the field part plus `wF η x` is annihilated by `L - s`
  have hMw : (laplacianR - RestEnergy.level • (1 : Matrix Vtx Vtx ℝ)).mulVec
      ((fun j => φ (Sum.inr j)) + (fieldCoupling * φ (Sum.inl ())) • sourceField F RestEnergy.level) = 0 := by
    funext i
    have h := congrFun hφ (Sum.inr i)
    rw [coupledTurn, coupled_mulVec_inr] at h
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      hLx i] at h ⊢
    linear_combination h
  have hw0 : (fun j => φ (Sum.inr j)) + (fieldCoupling * φ (Sum.inl ())) • sourceField F RestEnergy.level =
      0 := by
    by_contra hne
    exact det_shift_ne_zero RestEnergy.level hs (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, hne, hMw⟩)
  funext i
  rcases i with u | j
  · cases u
    simp only [Pi.smul_apply, levelVector_inl, smul_eq_mul, mul_one]
  · have h := congrFun hw0 j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    simp only [Pi.smul_apply, smul_eq_mul, levelVector, Sum.elim_inr]
    linear_combination h

/-! ## The residue between the two ends -/

/-- The projector on the eigenvector of the level, `Ps = ψ ψᵀ/(ψ·ψ)`. -/
def levelProjector (F : Vtx) : Matrix (Unit ⊕ Vtx) (Unit ⊕ Vtx) ℝ :=
  (levelVector F ⬝ᵥ levelVector F)⁻¹ • Matrix.vecMulVec (levelVector F) (levelVector F)

theorem vecMulVec_smul_left_eq {ι 𝕜 : Type*} [CommRing 𝕜] (r : 𝕜) (u v : ι → 𝕜) :
    Matrix.vecMulVec (r • u) v = r • Matrix.vecMulVec u v := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

theorem vecMulVec_smul_right_eq {ι 𝕜 : Type*} [CommRing 𝕜] (r : 𝕜) (u v : ι → 𝕜) :
    Matrix.vecMulVec u (r • v) = r • Matrix.vecMulVec u v := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem sourceField_dot_self_nonneg (F : Vtx) (t : ℝ) : 0 ≤ sourceField F t ⬝ᵥ sourceField F t := by
  simp only [dotProduct]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem levelVector_dot_self (F : Vtx) :
    levelVector F ⬝ᵥ levelVector F =
      1 + (5 / 38) ^ 6 * (sourceField F RestEnergy.level ⬝ᵥ sourceField F RestEnergy.level) := by
  rw [dotProduct, Fintype.sum_sum_type,
    Fintype.sum_eq_single () (fun x hx => absurd (Subsingleton.elim x ()) hx)]
  simp only [levelVector, Sum.elim_inl, Sum.elim_inr, mul_one, dotProduct, Finset.mul_sum, fieldCoupling]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  ring

theorem levelVector_dot_pos (F : Vtx) : 0 < levelVector F ⬝ᵥ levelVector F := by
  rw [levelVector_dot_self]
  have hxx := sourceField_dot_self_nonneg F RestEnergy.level
  have h6 : (0 : ℝ) ≤ (5 / 38) ^ 6 := by positivity
  linarith [mul_nonneg h6 hxx]

theorem levelProjector_mul_self (F : Vtx) : levelProjector F * levelProjector F = levelProjector F := by
  have hp := (levelVector_dot_pos F).ne'
  rw [levelProjector, Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec,
    vecMulVec_smul_right_eq, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hp, mul_one]

theorem coupledTurn_transpose (F : Vtx) : (coupledTurn F)ᵀ = coupledTurn F :=
  coupled_transpose _ _ _ _ laplacianR_transpose

theorem levelProjector_mul_coupledTurn (F : Vtx) (hF : F.1.card = 2) :
    levelProjector F * coupledTurn F = RestEnergy.level • levelProjector F := by
  rw [levelProjector, Matrix.smul_mul, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose,
    coupledTurn_transpose, coupledTurn_mulVec_levelVector F hF, vecMulVec_smul_right_eq, smul_comm]

theorem coupledTurn_mul_levelProjector (F : Vtx) (hF : F.1.card = 2) :
    coupledTurn F * levelProjector F = RestEnergy.level • levelProjector F := by
  rw [levelProjector, Matrix.mul_smul, Matrix.mul_vecMulVec, coupledTurn_mulVec_levelVector F hF,
    vecMulVec_smul_left_eq, smul_comm]

theorem response_pos (t : ℝ) (ht : t < 4) : 0 < RestEnergy.response t := by
  have h4 : 0 < 4 - t := by linarith
  have h8 : 0 < 8 - t := by linarith
  unfold RestEnergy.response
  positivity

theorem levelProjector_ends (F : Vtx) (hF : F.1.card = 2) :
    levelProjector F (Sum.inr F) (Sum.inr vEmpty) =
      -((5 / 38) ^ 3 * RestEnergy.response RestEnergy.level / 2) ^ 2 /
        (1 + (5 / 38) ^ 6 * (sourceField F RestEnergy.level ⬝ᵥ sourceField F RestEnergy.level)) := by
  have hs := RestEnergy.level_neg
  have h4 : RestEnergy.level ≠ 4 := (by linarith : RestEnergy.level < 4).ne
  have h8 : RestEnergy.level ≠ 8 := (by linarith : RestEnergy.level < 8).ne
  rw [levelProjector, Matrix.smul_apply, Matrix.vecMulVec_apply, levelVector_dot_self, smul_eq_mul]
  simp only [levelVector, Sum.elim_inr, fieldCoupling]
  rw [sourceField_apply_self_eq F hF _ h4 h8, sourceField_apply_origin_eq F hF _ h4 h8]
  ring

theorem levelProjector_ends_neg (F : Vtx) (hF : F.1.card = 2) :
    levelProjector F (Sum.inr F) (Sum.inr vEmpty) < 0 := by
  rw [levelProjector_ends F hF]
  have hR : 0 < RestEnergy.response RestEnergy.level :=
    response_pos _ (by linarith [RestEnergy.level_neg])
  have hxx := sourceField_dot_self_nonneg F RestEnergy.level
  have hnum : 0 < ((5 / 38 : ℝ) ^ 3 * RestEnergy.response RestEnergy.level / 2) ^ 2 :=
    pow_pos (div_pos (mul_pos (by norm_num) hR) (by norm_num)) 2
  have h6 : (0 : ℝ) ≤ (5 / 38) ^ 6 := by positivity
  have hden : 0 < 1 + (5 / 38 : ℝ) ^ 6 *
      (sourceField F RestEnergy.level ⬝ᵥ sourceField F RestEnergy.level) := by
    linarith [mul_nonneg h6 hxx]
  exact div_neg_of_neg_of_pos (by linarith) hden

/-- **The residue between the two ends.** `Ps` is the spectral projector of the level, and its entry between
the two ends is `-(a³ H_b(s)/2)²/(1 + a⁶ x·x)`, negative, hence not zero. -/
theorem residue_between_ends (F : Vtx) (hF : F.1.card = 2) :
    levelProjector F * levelProjector F = levelProjector F ∧
      levelProjector F * coupledTurn F = RestEnergy.level • levelProjector F ∧
      coupledTurn F * levelProjector F = RestEnergy.level • levelProjector F ∧
      levelProjector F (Sum.inr F) (Sum.inr vEmpty) =
        -((5 / 38) ^ 3 * RestEnergy.response RestEnergy.level / 2) ^ 2 /
          (1 + (5 / 38) ^ 6 * (sourceField F RestEnergy.level ⬝ᵥ sourceField F RestEnergy.level)) ∧
      levelProjector F (Sum.inr F) (Sum.inr vEmpty) < 0 ∧
      levelProjector F (Sum.inr F) (Sum.inr vEmpty) ≠ 0 :=
  ⟨levelProjector_mul_self F, levelProjector_mul_coupledTurn F hF, coupledTurn_mul_levelProjector F hF,
    levelProjector_ends F hF, levelProjector_ends_neg F hF, (levelProjector_ends_neg F hF).ne⟩

/-! ## The evolution on the level -/

/-- The exponential series in a complete normed algebra over `ℂ`. -/
theorem hasSum_exp_series {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] (X : 𝔸) :
    HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • X ^ k) (NormedSpace.exp X) :=
  NormedSpace.expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℂ) X
    ((NormedSpace.expSeries_radius_eq_top ℂ 𝔸).symm ▸ edist_lt_top _ _)

/-- **An eigenrelation passes to the exponential**: in a complete normed algebra over `ℂ`, `P X = c P` gives
`P e^X = e^c P`. -/
theorem mul_exp_eq_of_mul_eq {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
    (P X : 𝔸) (c : ℂ) (h : P * X = c • P) : P * NormedSpace.exp X = Complex.exp c • P := by
  have hpow : ∀ k : ℕ, P * X ^ k = c ^ k • P := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, mul_one, one_smul]
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, h, smul_smul, ← pow_succ]
  have h1 : HasSum (fun k : ℕ => P * (((k.factorial : ℂ)⁻¹) • X ^ k)) (P * NormedSpace.exp X) :=
    (hasSum_exp_series X).mul_left P
  have h3 := hasSum_exp_series c
  rw [← Complex.exp_eq_exp_ℂ] at h3
  simp only [smul_eq_mul] at h3
  have h2 : HasSum (fun k : ℕ => (((k.factorial : ℂ)⁻¹) * c ^ k) • P) (Complex.exp c • P) :=
    h3.smul_const P
  have e : (fun k : ℕ => P * (((k.factorial : ℂ)⁻¹) • X ^ k)) =
      fun k : ℕ => (((k.factorial : ℂ)⁻¹) * c ^ k) • P := by
    funext k
    rw [mul_smul_comm, hpow, smul_smul]
  rw [e] at h1
  exact h1.unique h2

set_option backward.isDefEq.respectTransparency false in
/-- The same for square matrices over `ℂ`, which carry the operator norm of `ℓ^∞`. -/
theorem matrix_mul_exp_eq_of_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (P X : Matrix ι ι ℂ)
    (c : ℂ) (h : P * X = c • P) : P * NormedSpace.exp X = Complex.exp c • P := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  exact mul_exp_eq_of_mul_eq P X c h

/-- The turn coupled to its field, with its entries in `ℂ`. -/
def coupledTurnC (F : Vtx) : Matrix (Unit ⊕ Vtx) (Unit ⊕ Vtx) ℂ := (coupledTurn F).map (fun r : ℝ => (r : ℂ))

/-- The projector of the level, with its entries in `ℂ`. -/
def levelProjectorC (F : Vtx) : Matrix (Unit ⊕ Vtx) (Unit ⊕ Vtx) ℂ :=
  (levelProjector F).map (fun r : ℝ => (r : ℂ))

/-- The evolution of the turn coupled to its field over the phase `v`: `e^{-ivH}`. -/
def evolution (F : Vtx) (v : ℝ) : Matrix (Unit ⊕ Vtx) (Unit ⊕ Vtx) ℂ :=
  NormedSpace.exp ((-(Complex.I * v)) • coupledTurnC F)

theorem map_ofReal_mul {ι : Type*} [Fintype ι] (M N : Matrix ι ι ℝ) :
    (M * N).map (fun r : ℝ => (r : ℂ)) = M.map (fun r : ℝ => (r : ℂ)) * N.map (fun r : ℝ => (r : ℂ)) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

theorem levelProjectorC_mul_coupledTurnC (F : Vtx) (hF : F.1.card = 2) :
    levelProjectorC F * coupledTurnC F = (RestEnergy.level : ℂ) • levelProjectorC F := by
  rw [levelProjectorC, coupledTurnC, ← map_ofReal_mul, levelProjector_mul_coupledTurn F hF]
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]

theorem levelProjectorC_mul_evolution (F : Vtx) (hF : F.1.card = 2) (v : ℝ) :
    levelProjectorC F * evolution F v =
      Complex.exp (-(Complex.I * v * RestEnergy.level)) • levelProjectorC F := by
  have h1 : levelProjectorC F * ((-(Complex.I * v)) • coupledTurnC F) =
      (-(Complex.I * v) * RestEnergy.level) • levelProjectorC F := by
    rw [Matrix.mul_smul, levelProjectorC_mul_coupledTurnC F hF, smul_smul]
  have e : -(Complex.I * (v : ℂ)) * (RestEnergy.level : ℂ) = -(Complex.I * v * RestEnergy.level) := by
    ring
  rw [evolution, matrix_mul_exp_eq_of_mul_eq _ _ _ h1, e]

theorem levelProjector_mul_pow (F : Vtx) (hF : F.1.card = 2) (n : ℕ) :
    levelProjector F * coupledTurn F ^ n = RestEnergy.level ^ n • levelProjector F := by
  induction n with
  | zero => rw [pow_zero, pow_zero, mul_one, one_smul]
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, Matrix.smul_mul, levelProjector_mul_coupledTurn F hF, smul_smul,
      ← pow_succ]

/-- **The evolution on the level**: `Ps Hⁿ = sⁿ Ps`, and `Pc e^{-ivH} = e^{-ivs} Pc`. -/
theorem evolution_on_level (F : Vtx) (hF : F.1.card = 2) :
    (∀ n : ℕ, levelProjector F * coupledTurn F ^ n = RestEnergy.level ^ n • levelProjector F) ∧
      ∀ v : ℝ, levelProjectorC F * evolution F v =
        Complex.exp (-(Complex.I * v * RestEnergy.level)) • levelProjectorC F :=
  ⟨levelProjector_mul_pow F hF, levelProjectorC_mul_evolution F hF⟩

/-! ## The transmission at the origin at the phase `v` -/

/-- The projector on the channel, with its entries in `ℂ`. -/
def channelProjectorC : Matrix Vtx Vtx ℂ := RestEnergy.channelProjector.map (fun q : ℚ => (q : ℂ))

/-- The transmission at the phase `v`: `T_v = (1 - P) + (2/5)^{iv} P`. -/
def transmissionPhase (v : ℝ) : Matrix Vtx Vtx ℂ :=
  (1 - channelProjectorC) + Complex.exp (Complex.I * v * Real.log (2 / 5)) • channelProjectorC

theorem channelProjectorC_mul_self : channelProjectorC * channelProjectorC = channelProjectorC := by
  have h := RestEnergy.transmission_spectrum.1
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.mul_apply] at hij
  simp only [channelProjectorC, Matrix.mul_apply, Matrix.map_apply]
  exact_mod_cast hij

theorem channelProjectorC_origin : channelProjectorC vEmpty vEmpty = 1 / 6 := by
  simp only [channelProjectorC, Matrix.map_apply, RestEnergy.transmission_spectrum.2.2]
  push_cast
  ring

/-- A projector and its complement multiply as two numbers. -/
theorem complement_add_smul_mul_complex (p : Matrix Vtx Vtx ℂ) (hp : p * p = p) (x y : ℂ) :
    ((1 - p) + x • p) * ((1 - p) + y • p) = (1 - p) + (x * y) • p := by
  have hqq : (1 - p) * (1 - p) = 1 - p := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hp, sub_self, sub_zero]
  have hqp : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp, sub_self]
  have hpq : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp, sub_self]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hqq, hqp, hpq, hp, smul_zero, add_zero,
    zero_add, smul_smul, mul_comm y x]

theorem transmissionPhase_zero : transmissionPhase 0 = 1 := by
  simp only [transmissionPhase, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_smul,
    sub_add_cancel]

theorem transmissionPhase_mul (v v' : ℝ) :
    transmissionPhase v * transmissionPhase v' = transmissionPhase (v + v') := by
  have e : Complex.I * (v : ℂ) * (Real.log (2 / 5) : ℂ) + Complex.I * (v' : ℂ) * (Real.log (2 / 5) : ℂ) =
      Complex.I * ((v + v' : ℝ) : ℂ) * (Real.log (2 / 5) : ℂ) := by
    push_cast
    ring
  simp only [transmissionPhase]
  rw [complement_add_smul_mul_complex _ channelProjectorC_mul_self, ← Complex.exp_add, e]

theorem transmissionPhase_origin (v : ℝ) :
    transmissionPhase v vEmpty vEmpty =
      RecurrencePhase.atOrigin (fun x => Complex.exp (Complex.I * v * Real.log x)) := by
  rw [RecurrencePhase.atOrigin, RecurrencePhase.originWeight_eq]
  simp only [transmissionPhase, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
    smul_eq_mul, channelProjectorC_origin, Real.log_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  push_cast
  ring

theorem transmissionPhase_eq_exp (v : ℝ) :
    transmissionPhase v = NormedSpace.exp ((Complex.I * v * Real.log (2 / 5)) • channelProjectorC) := by
  have hPP := channelProjectorC_mul_self
  have h1 : channelProjectorC * ((Complex.I * v * Real.log (2 / 5)) • channelProjectorC) =
      (Complex.I * v * Real.log (2 / 5)) • channelProjectorC := by
    rw [Matrix.mul_smul, hPP]
  have h2 : (1 - channelProjectorC) * ((Complex.I * v * Real.log (2 / 5)) • channelProjectorC) =
      (0 : ℂ) • (1 - channelProjectorC) := by
    rw [Matrix.mul_smul, sub_mul, one_mul, hPP, sub_self, smul_zero, zero_smul]
  have e1 := matrix_mul_exp_eq_of_mul_eq _ _ _ h1
  have e2 := matrix_mul_exp_eq_of_mul_eq _ _ _ h2
  rw [Complex.exp_zero, one_smul] at e2
  calc transmissionPhase v
      = (1 - channelProjectorC) + Complex.exp (Complex.I * v * Real.log (2 / 5)) • channelProjectorC := rfl
    _ = (1 - channelProjectorC) *
            NormedSpace.exp ((Complex.I * v * Real.log (2 / 5)) • channelProjectorC) +
          channelProjectorC * NormedSpace.exp ((Complex.I * v * Real.log (2 / 5)) • channelProjectorC) := by
        rw [e1, e2]
    _ = NormedSpace.exp ((Complex.I * v * Real.log (2 / 5)) • channelProjectorC) := by
        rw [sub_mul, one_mul, sub_add_cancel]

/-- **The transmission at the origin at the phase `v`**: a one-parameter group, `1` at the phase zero, with
the entry `atOrigin (x ↦ x^{iv})` at the origin, and the exponential of `iv` times `ln (2/5) P`. -/
theorem transmission_at_origin (v v' : ℝ) :
    transmissionPhase 0 = 1 ∧ transmissionPhase v * transmissionPhase v' = transmissionPhase (v + v') ∧
      transmissionPhase v vEmpty vEmpty =
        RecurrencePhase.atOrigin (fun x => Complex.exp (Complex.I * v * Real.log x)) ∧
      transmissionPhase v = NormedSpace.exp ((Complex.I * v * Real.log (2 / 5)) • channelProjectorC) :=
  ⟨transmissionPhase_zero, transmissionPhase_mul v v', transmissionPhase_origin v, transmissionPhase_eq_exp v⟩

/-! ## The three operations -/

/-- The transmission at the phase `v` on the field, and the identity on the turn. -/
def transmissionPhaseFull (v : ℝ) : Matrix (Unit ⊕ Vtx) (Unit ⊕ Vtx) ℂ :=
  Matrix.fromBlocks 1 0 0 (transmissionPhase v)

/-- The record at the origin: the entry one at `(Sum.inr vEmpty, Sum.inr vEmpty)` and zero elsewhere. -/
def originRecord : Matrix (Unit ⊕ Vtx) (Unit ⊕ Vtx) ℂ := Matrix.single (Sum.inr vEmpty) (Sum.inr vEmpty) 1

theorem levelProjectorC_ends_ne_zero (F : Vtx) (hF : F.1.card = 2) :
    levelProjectorC F (Sum.inr F) (Sum.inr vEmpty) ≠ 0 := by
  simp only [levelProjectorC, Matrix.map_apply, ne_eq, Complex.ofReal_eq_zero]
  exact (levelProjector_ends_neg F hF).ne

/-- **The three operations**: the endpoint amplitude of the evolution on the level and of the transmission
between two records of the origin, divided by its value at the phase zero, is `e^{-ivs} atOrigin (x ↦ x^{iv})`. -/
theorem three_operations_ratio (F : Vtx) (hF : F.1.card = 2) (v : ℝ) :
    (levelProjectorC F * evolution F v * originRecord * transmissionPhaseFull v * originRecord)
        (Sum.inr F) (Sum.inr vEmpty) / levelProjectorC F (Sum.inr F) (Sum.inr vEmpty) =
      Complex.exp (-(Complex.I * v * RestEnergy.level)) *
        RecurrencePhase.atOrigin (fun x => Complex.exp (Complex.I * v * Real.log x)) := by
  have h := (endpoint_factorization (levelProjectorC F) (evolution F v) (transmissionPhaseFull v) _
    (levelProjectorC_mul_evolution F hF v) (Sum.inr vEmpty) (Sum.inr F)).2
  have hT : transmissionPhaseFull v (Sum.inr vEmpty) (Sum.inr vEmpty) =
      RecurrencePhase.atOrigin (fun x => Complex.exp (Complex.I * v * Real.log x)) := by
    rw [transmissionPhaseFull, Matrix.fromBlocks_apply₂₂, transmissionPhase_origin]
  rw [originRecord, h, hT, mul_div_right_comm, mul_div_cancel_right₀ _ (levelProjectorC_ends_ne_zero F hF)]

/-- **The amplitude of a recurrence at the level** is the characteristic function of its detections times
one endpoint amplitude of the three operations. -/
theorem amplitude_eq_three_operations (F : Vtx) (hF : F.1.card = 2) (h k : Fin 5) (hk : h ≠ k) (v : ℝ) :
    RecurrencePhase.amplitude h k hk RestEnergy.level v =
      (∫ ω, Complex.exp (-(Complex.I * v * (Reading.detectionsOf h ω.1 : ℂ)))
          ∂(Reading.returnPMF h k hk).toMeasure) *
        ((levelProjectorC F * evolution F v * originRecord * transmissionPhaseFull v * originRecord)
            (Sum.inr F) (Sum.inr vEmpty) / levelProjectorC F (Sum.inr F) (Sum.inr vEmpty)) := by
  rw [three_operations_ratio F hF v, RecurrencePhase.amplitude]
  ring

/-! ## One statement -/

/-- **The three operations of one return.** The level is an eigenvalue of the turn coupled to its field, the
only negative one; its residue between the two ends is not zero; and the amplitude of a recurrence at the
level is the characteristic function of its detections times one endpoint amplitude: the transmission at the
origin between two records of the origin, after the evolution of the turn coupled to its field. -/
theorem three_operations (F : Vtx) (hF : F.1.card = 2) :
    ((coupledTurn F).mulVec (levelVector F) = RestEnergy.level • levelVector F ∧ levelVector F ≠ 0) ∧
      (∀ t : ℝ, t < 0 → ((∃ φ : Unit ⊕ Vtx → ℝ, φ ≠ 0 ∧ (coupledTurn F).mulVec φ = t • φ) ↔
        t = RestEnergy.level)) ∧
      levelProjector F (Sum.inr F) (Sum.inr vEmpty) ≠ 0 ∧
      ∀ (h k : Fin 5) (hk : h ≠ k) (v : ℝ),
        RecurrencePhase.amplitude h k hk RestEnergy.level v =
          (∫ ω, Complex.exp (-(Complex.I * v * (Reading.detectionsOf h ω.1 : ℂ)))
              ∂(Reading.returnPMF h k hk).toMeasure) *
            ((levelProjectorC F * evolution F v * originRecord * transmissionPhaseFull v * originRecord)
                (Sum.inr F) (Sum.inr vEmpty) / levelProjectorC F (Sum.inr F) (Sum.inr vEmpty)) :=
  ⟨level_eigenvector F hF, negative_eigenvalue_iff F hF, (levelProjector_ends_neg F hF).ne,
    fun h k hk v => amplitude_eq_three_operations F hF h k hk v⟩

end

end ClosedDescription.ThreeOperations
