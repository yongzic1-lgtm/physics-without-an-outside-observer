import Mathlib
import ClosedDescription.Assumptions.Assumptions
import Problem.OneSpace

/-!
# A pair of systems in the names of quantum theory, and the exchange of its two ends

This module writes a pair of systems in one particular description, that of amplitudes: two systems
with `n` amplitudes each in a pure state `Ω = ∑ i j, B i j • (e i ⊗ e j)`, given in matched bases by its
matrix of coefficients `B`. By completeness (`ClosedDescription.Assumptions`) the same things have
other descriptions, and what is proved here holds in each of them in its names. Vectors of `ℂⁿ` are
functions `Fin n → ℂ`, and `⟨x, y⟩ = star x ⬝ᵥ y`.

* `PairState.jointProb`: the probability of a pair of local outcomes, `⟨Ω| E ⊗ F |Ω⟩ = Tr (Bᴴ E B Fᵀ)`.
* `PairState.description`: the closed description of the pair, a `Description` in the sense of
  `ClosedDescription.Assumptions`: a setting of a participant is an instrument on its own system
  (`Instrument`), with its readings; the probability of a recorded sequence is the squared norm of the
  state after it.
* `PairState.Reciprocal`: the exchange of the two systems preserves the probability of every pair of
  local outcomes. It follows from A1 and A2 (`reciprocal_of_exchangeInvariant`, `reciprocal_of_A2`).
* `PairState.transpose_eq_or_neg`: for a reciprocal pair the matrix of coefficients is symmetric or
  antisymmetric.

Thing: a pair of systems, each the other's detector, in which every pure state has a binary shared test with both answers indivisible and one certain.
Unknown: the number of amplitudes and the pairing.
Uses: layer 0.
Gives: `PairState`, `Instrument`, `PairState.description`, `PairState.after`; `PairState.reciprocal_of_A2`; `PairState.transpose_eq_or_neg`.
-/

namespace ClosedDescription

open Matrix
open scoped ComplexOrder

variable {n : ℕ}

/-- The two participants of a pair. -/
inductive Participant
  | first
  | second
  deriving DecidableEq, Repr

/-- A pure state of two systems with `n` amplitudes each, given in matched bases by its matrix of
coefficients: the state is `∑ i j, B i j • (e i ⊗ e j)`, of norm one. -/
structure PairState (n : ℕ) where
  /-- the matrix of coefficients -/
  B : Matrix (Fin n) (Fin n) ℂ
  /-- the state has norm one -/
  normalized : (B * Bᴴ).trace = 1

/-- An effect: `0 ≤ E ≤ 1`. -/
def IsEffect (E : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  E.PosSemidef ∧ (1 - E).PosSemidef

/-- A setting of one participant: an instrument on its own system, one matrix `K b` for each reading
`b`, with `∑ b, (K b)ᴴ (K b) = 1`. The reading `b` has the effect `(K b)ᴴ (K b)`. -/
def Instrument (n : ℕ) (O : Type) [Fintype O] : Type :=
  {K : O → Matrix (Fin n) (Fin n) ℂ // ∑ b, (K b)ᴴ * K b = 1}

/-- The effect of a reading of an instrument. -/
def Instrument.effect {O : Type} [Fintype O] (K : Instrument n O) (b : O) :
    Matrix (Fin n) (Fin n) ℂ :=
  (K.1 b)ᴴ * K.1 b

/-! ### Positive matrices -/

/-- A finite sum of positive semidefinite matrices is positive semidefinite. -/
theorem posSemidef_finset_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i ∈ s, (A i).PosSemidef) : (∑ i ∈ s, A i).PosSemidef :=
  Matrix.posSemidef_sum s h

open scoped MatrixOrder in
/-- A positive semidefinite matrix is `Bᴴ B` for a square matrix `B`. -/
theorem exists_eq_conjTranspose_mul_self {E : Matrix (Fin n) (Fin n) ℂ} (hE : E.PosSemidef) :
    ∃ B : Matrix (Fin n) (Fin n) ℂ, E = Bᴴ * B := by
  classical
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hE.nonneg
  exact ⟨B, hB⟩

theorem Instrument.isEffect {O : Type} [Fintype O] (K : Instrument n O) (b : O) :
    IsEffect (K.effect b) := by
  classical
  refine ⟨Matrix.posSemidef_conjTranspose_mul_self (K.1 b), ?_⟩
  have hsum : 1 - K.effect b = ∑ b' ∈ Finset.univ.erase b, K.effect b' := by
    have h1 := Finset.add_sum_erase Finset.univ K.effect (Finset.mem_univ b)
    have h2 : ∑ b', K.effect b' = 1 := K.2
    rw [h2] at h1
    rw [← h1]
    abel
  rw [hsum]
  exact posSemidef_finset_sum _ _ fun b' _ => Matrix.posSemidef_conjTranspose_mul_self (K.1 b')

/-- Every effect is the effect of one reading of a binary instrument. -/
theorem exists_instrument_of_isEffect {E : Matrix (Fin n) (Fin n) ℂ} (hE : IsEffect E) :
    ∃ K : Instrument n Bool, K.effect true = E ∧ K.effect false = 1 - E := by
  obtain ⟨B, hB⟩ := exists_eq_conjTranspose_mul_self hE.1
  obtain ⟨C, hC⟩ := exists_eq_conjTranspose_mul_self hE.2
  refine ⟨⟨fun b => bif b then B else C, ?_⟩, hB.symm, hC.symm⟩
  rw [Fintype.sum_bool]
  show Bᴴ * B + Cᴴ * C = 1
  rw [← hB, ← hC]
  abel

/-- The ordered product of the operations that the participant `p` carries out in a recorded sequence
(the earliest operation stands first in the list and acts first). -/
noncomputable def operationOf {O : Type} [Fintype O] (p : Participant) :
    List (Participant × Instrument n O × O) → Matrix (Fin n) (Fin n) ℂ
  | [] => 1
  | x :: h => operationOf p h * (if x.1 = p then x.2.1.1 x.2.2 else 1)

theorem operationOf_nil {O : Type} [Fintype O] (p : Participant) :
    operationOf (n := n) (O := O) p [] = 1 :=
  rfl

theorem operationOf_cons {O : Type} [Fintype O] (p : Participant)
    (x : Participant × Instrument n O × O) (h : List (Participant × Instrument n O × O)) :
    operationOf p (x :: h) = operationOf p h * (if x.1 = p then x.2.1.1 x.2.2 else 1) :=
  rfl

/-- The latest operation stands leftmost. -/
theorem operationOf_append {O : Type} [Fintype O] (p : Participant)
    (h : List (Participant × Instrument n O × O)) (x : Participant × Instrument n O × O) :
    operationOf p (h ++ [x]) = (if x.1 = p then x.2.1.1 x.2.2 else 1) * operationOf p h := by
  induction h with
  | nil =>
    show operationOf p [] * (if x.1 = p then x.2.1.1 x.2.2 else 1) =
      (if x.1 = p then x.2.1.1 x.2.2 else 1) * operationOf p []
    rw [operationOf_nil, Matrix.one_mul, Matrix.mul_one]
  | cons y t ih =>
    show operationOf p (t ++ [x]) * (if y.1 = p then y.2.1.1 y.2.2 else 1) =
      (if x.1 = p then x.2.1.1 x.2.2 else 1) * (operationOf p t * (if y.1 = p then y.2.1.1 y.2.2 else 1))
    rw [ih, Matrix.mul_assoc]

/-! ### Identities of traces -/

theorem transpose_conjTranspose_swap (M : Matrix (Fin n) (Fin n) ℂ) : Mᵀᴴ = Mᴴᵀ :=
  Matrix.conjTranspose_transpose_eq_transpose_conjTranspose M

theorem trace_mul_self_left (M A : Matrix (Fin n) (Fin n) ℂ) :
    ((M * A) * (M * A)ᴴ).trace = ((A * Aᴴ) * (Mᴴ * M)).trace := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm M]
  simp only [Matrix.mul_assoc]

theorem trace_mul_self_right (M A : Matrix (Fin n) (Fin n) ℂ) :
    ((A * Mᵀ) * (A * Mᵀ)ᴴ).trace = ((Aᴴ * A) * (Mᴴ * M)ᵀ).trace := by
  rw [Matrix.transpose_mul, ← transpose_conjTranspose_swap]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Aᴴ]
  simp only [Matrix.mul_assoc]

theorem trace_mul_transpose (Y Z : Matrix (Fin n) (Fin n) ℂ) : (Y * Zᵀ).trace = (Yᵀ * Z).trace := by
  calc (Y * Zᵀ).trace = ((Y * Zᵀ)ᵀ).trace := (Matrix.trace_transpose _).symm
    _ = (Z * Yᵀ).trace := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = (Yᵀ * Z).trace := Matrix.trace_mul_comm _ _

/-- The trace of one operation by each participant. -/
theorem pair_trace (M N B : Matrix (Fin n) (Fin n) ℂ) :
    ((M * B * Nᵀ) * (M * B * Nᵀ)ᴴ).trace = (Bᴴ * (Mᴴ * M) * B * (Nᴴ * N)ᵀ).trace := by
  calc ((M * B * Nᵀ) * (M * B * Nᵀ)ᴴ).trace
      = ((M * B * Nᵀ * Nᵀᴴ) * (Bᴴ * Mᴴ)).trace := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = ((Bᴴ * Mᴴ) * (M * B * Nᵀ * Nᵀᴴ)).trace := Matrix.trace_mul_comm _ _
    _ = (Bᴴ * (Mᴴ * M) * B * (Nᴴ * N)ᵀ).trace := by
        rw [Matrix.transpose_mul, ← transpose_conjTranspose_swap]
        simp only [Matrix.mul_assoc]

theorem re_trace_mul_conjTranspose_nonneg (A : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ (A * Aᴴ).trace.re :=
  (Complex.le_def.1 (Matrix.posSemidef_self_mul_conjTranspose A).trace_nonneg).1

/-! ### Rank-one matrices, projectors and effects -/

namespace LinAlg

/-- A rank-one matrix applied to a vector. -/
theorem vecMulVec_mulVec (u v x : Fin n → ℂ) : vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem trace_mul_vecMulVec (M : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n → ℂ) :
    (M * vecMulVec a b).trace = (M *ᵥ a) ⬝ᵥ b := by
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]

/-- The square of the overlap with a state as a quadratic form. -/
theorem form_vecMulVec (a x : Fin n → ℂ) :
    star x ⬝ᵥ (vecMulVec a (star a) *ᵥ x) = ((Complex.normSq (star x ⬝ᵥ a) : ℝ) : ℂ) := by
  rw [LinAlg.vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, star_dotProduct (v := a) (w := x),
    Complex.normSq_eq_conj_mul_self]
  rfl

/-- The product of two entries of `A y` as a quadratic form in `y`. -/
theorem form_rows (A : Matrix (Fin n) (Fin n) ℂ) (i k : Fin n) (y : Fin n → ℂ) :
    star y ⬝ᵥ (vecMulVec (star (A k)) (A i) *ᵥ y) = (A *ᵥ y) i * star ((A *ᵥ y) k) := by
  rw [LinAlg.vecMulVec_mulVec, dotProduct_smul, smul_eq_mul,
    star_dotProduct_star (v := y) (w := A k)]
  rfl

/-- A matrix whose quadratic form vanishes on unit vectors is zero. -/
theorem eq_zero_of_unit_form {X : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ v : Fin n → ℂ, star v ⬝ᵥ v = 1 → star v ⬝ᵥ (X *ᵥ v) = 0) : X = 0 := by
  have h1 : X + 1 = 1 := Problem.OneSpace.eq_one_of_unit_form _ fun v hv => by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, h v hv, zero_add]
    exact hv
  simpa using h1

/-- Two vectors with the same overlaps in modulus with every state have the same projector. -/
theorem vecMulVec_eq_of_normSq {a b : Fin n → ℂ}
    (h : ∀ x : Fin n → ℂ, star x ⬝ᵥ x = 1 →
      Complex.normSq (star x ⬝ᵥ a) = Complex.normSq (star x ⬝ᵥ b)) :
    vecMulVec a (star a) = vecMulVec b (star b) := by
  refine sub_eq_zero.1 (LinAlg.eq_zero_of_unit_form fun x hx => ?_)
  rw [Matrix.sub_mulVec, dotProduct_sub, LinAlg.form_vecMulVec, LinAlg.form_vecMulVec, h x hx,
    sub_self]

/-- A Hermitian idempotent matrix is positive semidefinite. -/
theorem posSemidef_of_proj {P : Matrix (Fin n) (Fin n) ℂ} (hH : Pᴴ = P) (hP : P * P = P) :
    P.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self P
  rwa [hH, hP] at h

/-- A vanishing trace of `N Nᴴ` forces `N = 0`. -/
theorem eq_zero_of_re_trace (N : Matrix (Fin n) (Fin n) ℂ) (h : (N * Nᴴ).trace.re = 0) :
    N = 0 := by
  have h0 : 0 ≤ (N * Nᴴ).trace := (Matrix.posSemidef_self_mul_conjTranspose N).trace_nonneg
  have him : (N * Nᴴ).trace.im = 0 := ((Complex.nonneg_iff.1 h0).2).symm
  have ht : (N * Nᴴ).trace = 0 := Complex.ext (by simpa using h) (by simpa using him)
  exact Matrix.trace_mul_conjTranspose_self_eq_zero_iff.1 ht

/-- `R - v v†` is positive semidefinite when `R ≥ 0` fixes the unit vector `v`. -/
theorem sub_vecMulVec_posSemidef {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosSemidef)
    {v : Fin n → ℂ} (hv : star v ⬝ᵥ v = 1) (hRv : R *ᵥ v = v) :
    (R - vecMulVec v (star v)).PosSemidef := by
  have hH : Rᴴ = R := hR.isHermitian
  have hQH : (1 - vecMulVec v (star v))ᴴ = 1 - vecMulVec v (star v) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_vecMulVec,
      star_star]
  have h1 : R * vecMulVec v (star v) = vecMulVec v (star v) := by
    rw [Matrix.mul_vecMulVec, hRv]
  have h2' : star v ᵥ* R = star v := by
    conv_lhs => rw [← hH]
    rw [← Matrix.star_mulVec, hRv]
  have h2 : vecMulVec v (star v) * R = vecMulVec v (star v) := by
    rw [Matrix.vecMulVec_mul, h2']
  have h3 : vecMulVec v (star v) * vecMulVec v (star v) = vecMulVec v (star v) := by
    rw [Matrix.vecMulVec_mul_vecMulVec, hv, one_smul]
  have key : (1 - vecMulVec v (star v))ᴴ * R * (1 - vecMulVec v (star v)) =
      R - vecMulVec v (star v) := by
    rw [hQH]
    calc (1 - vecMulVec v (star v)) * R * (1 - vecMulVec v (star v))
        = (R - vecMulVec v (star v) * R) * (1 - vecMulVec v (star v)) := by rw [sub_mul, one_mul]
      _ = (R - vecMulVec v (star v)) * (1 - vecMulVec v (star v)) := by rw [h2]
      _ = R - R * vecMulVec v (star v) -
            (vecMulVec v (star v) - vecMulVec v (star v) * vecMulVec v (star v)) := by
          rw [sub_mul, mul_sub, mul_sub, mul_one, mul_one]
      _ = R - vecMulVec v (star v) := by rw [h1, h3, sub_self, sub_zero]
  rw [← key]
  exact hR.conjTranspose_mul_mul_same _

/-- An effect `R` with `⟨v, R v⟩ = 1` on a unit vector `v` fixes `v`. -/
theorem mulVec_eq_of_form_one {R : Matrix (Fin n) (Fin n) ℂ} (hR : (1 - R).PosSemidef)
    {v : Fin n → ℂ} (hv : star v ⬝ᵥ v = 1) (h1 : star v ⬝ᵥ (R *ᵥ v) = 1) : R *ᵥ v = v := by
  have h2 : star v ⬝ᵥ ((1 - R) *ᵥ v) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hv, h1, sub_self]
  have h3 := hR.dotProduct_mulVec_zero_iff.1 h2
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h3
  exact h3.symm

/-- The difference of two Hermitian projectors, the second below the first, is positive. -/
theorem sub_proj_posSemidef {R P : Matrix (Fin n) (Fin n) ℂ} (hRH : Rᴴ = R) (hRR : R * R = R)
    (hPH : Pᴴ = P) (hPP : P * P = P) (hle : R * P = P) : (R - P).PosSemidef := by
  have hPR : P * R = P := by
    have e := congrArg Matrix.conjTranspose hle
    rwa [Matrix.conjTranspose_mul, hRH, hPH] at e
  refine LinAlg.posSemidef_of_proj ?_ ?_
  · rw [Matrix.conjTranspose_sub, hRH, hPH]
  · rw [sub_mul, mul_sub, mul_sub, hRR, hle, hPR, hPP, sub_self, sub_zero]

/-- A shared projector below a Hermitian projector lies in its range. -/
theorem mul_eq_of_sub_posSemidef {R P : Matrix (Fin n) (Fin n) ℂ} (hRH : Rᴴ = R)
    (hRR : R * R = R) (hPH : Pᴴ = P) (hP : P.PosSemidef) (hRP : (R - P).PosSemidef) :
    R * P = P := by
  have hz : ∀ y : Fin n → ℂ, P *ᵥ ((1 - R) *ᵥ y) = 0 := by
    intro y
    generalize hzdef : (1 - R) *ᵥ y = z
    have hRz : R *ᵥ z = 0 := by
      rw [← hzdef, Matrix.mulVec_mulVec, mul_sub, mul_one, hRR, sub_self, Matrix.zero_mulVec]
    have h1 := hRP.dotProduct_mulVec_nonneg z
    rw [Matrix.sub_mulVec R P z, dotProduct_sub, hRz, dotProduct_zero, zero_sub] at h1
    have h2 := hP.dotProduct_mulVec_nonneg z
    have h3 : star z ⬝ᵥ (P *ᵥ z) = 0 := le_antisymm (neg_nonneg.1 h1) h2
    exact hP.dotProduct_mulVec_zero_iff.1 h3
  have hPR : P * (1 - R) = 0 := Matrix.ext_iff_mulVec.2 fun y => by
    rw [← Matrix.mulVec_mulVec, hz, Matrix.zero_mulVec]
  have hPR' : P * R = P := by
    rw [mul_sub, mul_one, sub_eq_zero] at hPR
    exact hPR.symm
  have e := congrArg Matrix.conjTranspose hPR'
  rwa [Matrix.conjTranspose_mul, hRH, hPH] at e

/-- A nonzero idempotent matrix fixes some unit vector. -/
theorem exists_unit_fixed {Q : Matrix (Fin n) (Fin n) ℂ} (hQQ : Q * Q = Q) (hQ0 : Q ≠ 0) :
    ∃ u : Fin n → ℂ, star u ⬝ᵥ u = 1 ∧ Q *ᵥ u = u := by
  obtain ⟨w, hw⟩ : ∃ w : Fin n → ℂ, Q *ᵥ w ≠ 0 := by
    by_contra h
    push_neg at h
    exact hQ0 (Matrix.ext_iff_mulVec.2 fun w => by rw [h w, Matrix.zero_mulVec])
  obtain ⟨c, -, hcu⟩ := Problem.OneSpace.exists_unit_smul _ hw
  refine ⟨(c : ℂ) • (Q *ᵥ w), hcu, ?_⟩
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hQQ]

/-- `star (M x̄) = M̄ x`. -/
theorem star_mulVec_star (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    star (M *ᵥ star x) = M.map star *ᵥ x := by
  rw [Matrix.star_mulVec, star_star, ← Matrix.mulVec_transpose, Matrix.conjTranspose_transpose]

theorem star_real_smul (t : ℝ) (x : Fin n → ℂ) : star ((t : ℂ) • x) = (t : ℂ) • star x := by
  rw [star_smul, show star (t : ℂ) = (t : ℂ) from Complex.conj_ofReal t]

/-- For a Hermitian matrix, `Eᵀ = Ē`. -/
theorem transpose_eq_map_star {E : Matrix (Fin n) (Fin n) ℂ} (hH : Eᴴ = E) : Eᵀ = E.map star := by
  rw [← Matrix.conjTranspose_transpose, hH]

end LinAlg

/-- A Hermitian projector is an effect. -/
theorem isEffect_of_proj {P : Matrix (Fin n) (Fin n) ℂ} (hH : Pᴴ = P) (hP : P * P = P) :
    IsEffect P := by
  refine ⟨LinAlg.posSemidef_of_proj hH hP, LinAlg.posSemidef_of_proj ?_ ?_⟩
  · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH]
  · rw [sub_mul, one_mul, mul_sub, mul_one, hP, sub_self, sub_zero]

/-- The projector on a unit vector is an effect. -/
theorem isEffect_vecMulVec {v : Fin n → ℂ} (hv : star v ⬝ᵥ v = 1) :
    IsEffect (vecMulVec v (star v)) :=
  isEffect_of_proj (by rw [Matrix.conjTranspose_vecMulVec, star_star])
    (by rw [Matrix.vecMulVec_mul_vecMulVec, hv, one_smul])

namespace PairState

variable (Ω : PairState n)

/-- The probability that the first system gives the outcome with the effect `E` and the second the
outcome with the effect `F`: `⟨Ω| E ⊗ F |Ω⟩ = Tr (Bᴴ E B Fᵀ)`. -/
noncomputable def jointProb (E F : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (Ω.Bᴴ * E * Ω.B * Fᵀ).trace.re

/-- The state of the first system alone: the marginal `B Bᴴ`. -/
def marginal : Matrix (Fin n) (Fin n) ℂ :=
  Ω.B * Ω.Bᴴ

/-- The matrix of coefficients of the pair after the recorded sequence `h`: `K₁ B K₂ᵀ`, with `K₁` and
`K₂` the ordered products of the operations of the two participants. -/
noncomputable def after {O : Type} [Fintype O] (h : List (Participant × Instrument n O × O)) :
    Matrix (Fin n) (Fin n) ℂ :=
  operationOf Participant.first h * Ω.B * (operationOf Participant.second h)ᵀ

/-- An operation of the first participant acts on the matrix of coefficients from the left. -/
theorem after_append_first {O : Type} [Fintype O] (h : List (Participant × Instrument n O × O))
    (K : Instrument n O) (b : O) :
    Ω.after (h ++ [(Participant.first, K, b)]) = K.1 b * Ω.after h := by
  simp [after, operationOf_append, Matrix.mul_assoc]

/-- An operation of the second participant acts on the matrix of coefficients from the right,
transposed. -/
theorem after_append_second {O : Type} [Fintype O] (h : List (Participant × Instrument n O × O))
    (K : Instrument n O) (b : O) :
    Ω.after (h ++ [(Participant.second, K, b)]) = Ω.after h * (K.1 b)ᵀ := by
  simp [after, operationOf_append, Matrix.transpose_mul, Matrix.mul_assoc]

/-- The closed description of the pair with readings in `O`: the probability of a recorded sequence is
the squared norm of the state after it. -/
noncomputable def description (O : Type) [Fintype O] :
    Description Participant (Instrument n O) O where
  prob h := (Ω.after h * (Ω.after h)ᴴ).trace.re
  prob_nonneg := by
    intro h
    exact re_trace_mul_conjTranspose_nonneg _
  prob_nil := by
    show (Ω.after [] * (Ω.after [])ᴴ).trace.re = 1
    have h0 : Ω.after ([] : List (Participant × Instrument n O × O)) = Ω.B := by
      simp [after, operationOf_nil]
    rw [h0, Ω.normalized, Complex.one_re]
  prob_exhaust := by
    intro h p s
    cases p with
    | first =>
      have key : ∀ b, (Ω.after (h ++ [(Participant.first, s, b)]) *
          (Ω.after (h ++ [(Participant.first, s, b)]))ᴴ).trace =
          ((Ω.after h * (Ω.after h)ᴴ) * ((s.1 b)ᴴ * s.1 b)).trace := fun b => by
        rw [after_append_first, trace_mul_self_left]
      show ∑ b, (Ω.after (h ++ [(Participant.first, s, b)]) *
          (Ω.after (h ++ [(Participant.first, s, b)]))ᴴ).trace.re =
        (Ω.after h * (Ω.after h)ᴴ).trace.re
      simp only [key]
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, s.2, Matrix.mul_one]
    | second =>
      have key : ∀ b, (Ω.after (h ++ [(Participant.second, s, b)]) *
          (Ω.after (h ++ [(Participant.second, s, b)]))ᴴ).trace =
          (((Ω.after h)ᴴ * Ω.after h)ᵀ * ((s.1 b)ᴴ * s.1 b)).trace := fun b => by
        rw [after_append_second, trace_mul_self_right, trace_mul_transpose]
      show ∑ b, (Ω.after (h ++ [(Participant.second, s, b)]) *
          (Ω.after (h ++ [(Participant.second, s, b)]))ᴴ).trace.re =
        (Ω.after h * (Ω.after h)ᴴ).trace.re
      simp only [key]
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, s.2, Matrix.mul_one,
        Matrix.trace_transpose, Matrix.trace_mul_comm]

/-- One operation by each participant has the joint probability of the two effects. -/
theorem description_prob_pair {O : Type} [Fintype O] (K G : Instrument n O) (a b : O) :
    (Ω.description O).prob [(Participant.first, K, a), (Participant.second, G, b)] =
      Ω.jointProb (K.effect a) (G.effect b) := by
  have hA : Ω.after [(Participant.first, K, a), (Participant.second, G, b)] =
      K.1 a * Ω.B * (G.1 b)ᵀ := by
    simp [after, operationOf]
  show (Ω.after [(Participant.first, K, a), (Participant.second, G, b)] *
      (Ω.after [(Participant.first, K, a), (Participant.second, G, b)])ᴴ).trace.re =
    (Ω.Bᴴ * K.effect a * Ω.B * (G.effect b)ᵀ).trace.re
  simp only [Instrument.effect]
  rw [hA, pair_trace]

/-- The same two operations with the participants exchanged. -/
theorem description_prob_pair_exchange {O : Type} [Fintype O] (K G : Instrument n O) (a b : O) :
    (Ω.description O).prob
        (Description.exchange Participant.first Participant.second
          [(Participant.first, K, a), (Participant.second, G, b)]) =
      Ω.jointProb (G.effect b) (K.effect a) := by
  have hex : Description.exchange Participant.first Participant.second
      [(Participant.first, K, a), (Participant.second, G, b)] =
      [(Participant.second, K, a), (Participant.first, G, b)] := by
    simp [Description.exchange]
  rw [hex]
  have hA : Ω.after [(Participant.second, K, a), (Participant.first, G, b)] =
      G.1 b * Ω.B * (K.1 a)ᵀ := by
    simp [after, operationOf]
  show (Ω.after [(Participant.second, K, a), (Participant.first, G, b)] *
      (Ω.after [(Participant.second, K, a), (Participant.first, G, b)])ᴴ).trace.re =
    (Ω.Bᴴ * G.effect b * Ω.B * (K.effect a)ᵀ).trace.re
  simp only [Instrument.effect]
  rw [hA, pair_trace]

/-- The exchange of the two systems preserves the probability of every pair of local outcomes. -/
def Reciprocal : Prop :=
  ∀ E F : Matrix (Fin n) (Fin n) ℂ, IsEffect E → IsEffect F → Ω.jointProb E F = Ω.jointProb F E

/-- A description of the pair by binary tests that is invariant under the exchange of the participants
is reciprocal. -/
theorem reciprocal_of_exchangeInvariant
    (h : (Ω.description Bool).ExchangeInvariant Participant.first Participant.second) :
    Ω.Reciprocal := by
  intro E F hE hF
  obtain ⟨K, hK, -⟩ := exists_instrument_of_isEffect hE
  obtain ⟨G, hG, -⟩ := exists_instrument_of_isEffect hF
  have h1 : (Ω.description Bool).prob (Description.exchange Participant.first Participant.second
      [(Participant.first, K, true), (Participant.second, G, true)]) =
      (Ω.description Bool).prob [(Participant.first, K, true), (Participant.second, G, true)] :=
    h _
  rw [description_prob_pair_exchange, description_prob_pair, hK, hG] at h1
  exact h1.symm

/-- **From the two assumptions.** If no record of one system alone tells the two systems apart (A1 for
the two as detectors) and A2 holds, the pair is reciprocal. -/
theorem reciprocal_of_A2
    (hA1 : (Ω.description Bool).detectors.Indistinguishable Participant.first Participant.second)
    (hA2 : (Ω.description Bool).A2) : Ω.Reciprocal :=
  Ω.reciprocal_of_exchangeInvariant (hA2 _ _ hA1)

/-! ### The records of one system alone -/

/-- The ordered product of the operations of a record of one participant alone (the earliest operation
acts first). -/
noncomputable def prodOp {O : Type} [Fintype O] :
    List (Instrument n O × O) → Matrix (Fin n) (Fin n) ℂ
  | [] => 1
  | x :: h => prodOp h * x.1.1 x.2

theorem operationOf_alone {O : Type} [Fintype O] (p q : Participant)
    (l : List (Instrument n O × O)) :
    operationOf q (Description.alone p l) = if p = q then prodOp l else 1 := by
  induction l with
  | nil =>
    show (1 : Matrix (Fin n) (Fin n) ℂ) = if p = q then 1 else 1
    simp
  | cons x t ih =>
    show operationOf q (Description.alone p t) * (if p = q then x.1.1 x.2 else 1) =
      if p = q then prodOp t * x.1.1 x.2 else 1
    rw [ih]
    by_cases hpq : p = q
    · simp [hpq]
    · simp [hpq]

theorem after_alone_first {O : Type} [Fintype O] (l : List (Instrument n O × O)) :
    Ω.after (Description.alone Participant.first l) = prodOp l * Ω.B := by
  simp [after, operationOf_alone]

theorem after_alone_second {O : Type} [Fintype O] (l : List (Instrument n O × O)) :
    Ω.after (Description.alone Participant.second l) = Ω.B * (prodOp l)ᵀ := by
  simp [after, operationOf_alone]

/-- The probabilities of a record of one system alone: the first system alone sees the marginal
`B Bᴴ`, the second alone sees `(Bᴴ B)ᵀ`. -/
theorem detectors_prob {O : Type} [Fintype O] (l : List (Instrument n O × O)) :
    (Ω.description O).detectors.prob l Participant.first =
        ((Ω.B * Ω.Bᴴ) * ((prodOp l)ᴴ * prodOp l)).trace.re ∧
      (Ω.description O).detectors.prob l Participant.second =
        ((Ω.Bᴴ * Ω.B)ᵀ * ((prodOp l)ᴴ * prodOp l)).trace.re := by
  constructor
  · show (Ω.after (Description.alone Participant.first l) *
      (Ω.after (Description.alone Participant.first l))ᴴ).trace.re = _
    rw [after_alone_first, trace_mul_self_left]
  · show (Ω.after (Description.alone Participant.second l) *
      (Ω.after (Description.alone Participant.second l))ᴴ).trace.re = _
    rw [after_alone_second, trace_mul_self_right, trace_mul_transpose]

/-- The binary instrument of the projector on a unit vector `v`: the reading `true` has the matrix
`v v†`, the reading `false` the matrix `1 - v v†`. -/
noncomputable def projInstrument (v : Fin n → ℂ) (hv : star v ⬝ᵥ v = 1) : Instrument n Bool :=
  ⟨fun b => bif b then vecMulVec v (star v) else 1 - vecMulVec v (star v), by
    have hh : (vecMulVec v (star v))ᴴ = vecMulVec v (star v) := by
      rw [Matrix.conjTranspose_vecMulVec, star_star]
    have hi : vecMulVec v (star v) * vecMulVec v (star v) = vecMulVec v (star v) := by
      rw [Matrix.vecMulVec_mul_vecMulVec, hv, one_smul]
    have h1 : (1 - vecMulVec v (star v)) * (1 - vecMulVec v (star v)) =
        1 - vecMulVec v (star v) := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hi, sub_self, sub_zero]
    rw [Fintype.sum_bool]
    show (vecMulVec v (star v))ᴴ * vecMulVec v (star v) +
      (1 - vecMulVec v (star v))ᴴ * (1 - vecMulVec v (star v)) = 1
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hh, hi, h1]
    abel⟩

/-- For a Hermitian matrix `X` the number `v† X v` is real. -/
theorem form_im_eq_zero {X : Matrix (Fin n) (Fin n) ℂ} (hX : Xᴴ = X) (v : Fin n → ℂ) :
    (star v ⬝ᵥ (X *ᵥ v)).im = 0 := by
  have h : star (star v ⬝ᵥ (X *ᵥ v)) = star v ⬝ᵥ (X *ᵥ v) := by
    rw [← Problem.OneSpace.trace_pureState_mul, ← Matrix.trace_conjTranspose,
      Matrix.conjTranspose_mul, hX, Problem.OneSpace.pureState, Matrix.conjTranspose_vecMulVec,
      star_star, Matrix.trace_mul_comm]
  have h2 := congrArg Complex.im h
  rw [Complex.star_def, Complex.conj_im] at h2
  linarith

/-- A Hermitian matrix `X` with `Re (v† X v) = 0` for every unit vector `v` is zero. -/
theorem eq_zero_of_re_form {X : Matrix (Fin n) (Fin n) ℂ} (hX : Xᴴ = X)
    (h : ∀ v : Fin n → ℂ, star v ⬝ᵥ v = 1 → (star v ⬝ᵥ (X *ᵥ v)).re = 0) : X = 0 := by
  apply Problem.OneSpace.eq_zero_of_form_eq_zero
  intro v
  by_cases hv : v = 0
  · subst hv
    simp
  obtain ⟨c, hc, hu⟩ := Problem.OneSpace.exists_unit_smul v hv
  have hu' : star ((c : ℂ) • v) ⬝ᵥ ((c : ℂ) • v) = 1 := hu
  have e1 : star ((c : ℂ) • v) ⬝ᵥ (X *ᵥ ((c : ℂ) • v)) = 0 :=
    Complex.ext (h _ hu') (form_im_eq_zero hX _)
  rw [Problem.OneSpace.form_smul] at e1
  have hs : star (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
  have hc0 : star (c : ℂ) * (c : ℂ) ≠ 0 := by
    rw [hs]
    exact mul_ne_zero (by exact_mod_cast hc.ne') (by exact_mod_cast hc.ne')
  exact (mul_eq_zero.1 e1).resolve_left hc0

/-- The two systems are indistinguishable as detectors exactly when they are in the same state alone:
the two marginals agree. -/
theorem detectors_indistinguishable_iff :
    (Ω.description Bool).detectors.Indistinguishable Participant.first Participant.second ↔
      Ω.B * Ω.Bᴴ = (Ω.Bᴴ * Ω.B)ᵀ := by
  constructor
  · intro hind
    have hX : (Ω.B * Ω.Bᴴ - (Ω.Bᴴ * Ω.B)ᵀ)ᴴ = Ω.B * Ω.Bᴴ - (Ω.Bᴴ * Ω.B)ᵀ := by
      rw [Matrix.conjTranspose_sub, transpose_conjTranspose_swap, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hform : ∀ v : Fin n → ℂ, star v ⬝ᵥ v = 1 →
        (star v ⬝ᵥ ((Ω.B * Ω.Bᴴ - (Ω.Bᴴ * Ω.B)ᵀ) *ᵥ v)).re = 0 := by
      intro v hv
      have h1 : (Ω.description Bool).detectors.prob [(projInstrument v hv, true)]
            Participant.first =
          (Ω.description Bool).detectors.prob [(projInstrument v hv, true)] Participant.second :=
        hind _
      rw [(Ω.detectors_prob _).1, (Ω.detectors_prob _).2] at h1
      have hP : (prodOp [(projInstrument v hv, true)])ᴴ * prodOp [(projInstrument v hv, true)] =
          vecMulVec v (star v) := by
        have e : prodOp [(projInstrument v hv, true)] = vecMulVec v (star v) := by
          show 1 * vecMulVec v (star v) = vecMulVec v (star v)
          exact Matrix.one_mul _
        rw [e, Matrix.conjTranspose_vecMulVec, star_star, Matrix.vecMulVec_mul_vecMulVec, hv,
          one_smul]
      rw [hP] at h1
      rw [← Problem.OneSpace.trace_pureState_mul, Matrix.trace_mul_comm, Matrix.sub_mul,
        Matrix.trace_sub, Complex.sub_re, Problem.OneSpace.pureState, h1, sub_self]
    exact sub_eq_zero.1 (eq_zero_of_re_form hX hform)
  · intro hB l
    rw [(Ω.detectors_prob l).1, (Ω.detectors_prob l).2, hB]

/-- The probability that the first system is found in the pure state `v` and the second in `w`:
`|⟨v ⊗ w, Ω⟩|² = |v† B w̄|²`. -/
theorem jointProb_rays (v w : Fin n → ℂ) :
    Ω.jointProb (vecMulVec v (star v)) (vecMulVec w (star w)) =
      Complex.normSq (star v ⬝ᵥ (Ω.B *ᵥ star w)) := by
  have hz : (Ω.Bᴴ *ᵥ v) ⬝ᵥ w = star (star v ⬝ᵥ (Ω.B *ᵥ star w)) := by
    rw [star_dotProduct (v := v) (w := Ω.B *ᵥ star w), star_star, Matrix.star_mulVec, star_star,
      ← Matrix.dotProduct_mulVec, dotProduct_comm]
  have h1 : (Ω.Bᴴ * vecMulVec v (star v) * Ω.B * (vecMulVec w (star w))ᵀ).trace =
      star (star v ⬝ᵥ (Ω.B *ᵥ star w)) * (star v ⬝ᵥ (Ω.B *ᵥ star w)) := by
    rw [Matrix.transpose_vecMulVec, LinAlg.trace_mul_vecMulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, LinAlg.vecMulVec_mulVec, Matrix.mulVec_smul, smul_dotProduct,
      smul_eq_mul, hz, mul_comm]
  show (Ω.Bᴴ * vecMulVec v (star v) * Ω.B * (vecMulVec w (star w))ᵀ).trace.re = _
  rw [h1, show star (star v ⬝ᵥ (Ω.B *ᵥ star w)) * (star v ⬝ᵥ (Ω.B *ᵥ star w)) =
      ((Complex.normSq (star v ⬝ᵥ (Ω.B *ᵥ star w)) : ℝ) : ℂ) from
      Complex.normSq_eq_conj_mul_self.symm, Complex.ofReal_re]

/-- `w† B v̄ = v† Bᵀ w̄`. -/
theorem dotProduct_swap (v w : Fin n → ℂ) :
    w ⬝ᵥ (Ω.B *ᵥ v) = v ⬝ᵥ (Ω.Bᵀ *ᵥ w) := by
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]

/-- For a reciprocal pair the matrix of coefficients is symmetric or antisymmetric. -/
theorem transpose_eq_or_neg (h : Ω.Reciprocal) : Ω.Bᵀ = Ω.B ∨ Ω.Bᵀ = -Ω.B := by
  -- the overlaps of `B` and `Bᵀ` agree in modulus
  have h1 : ∀ x y : Fin n → ℂ, star x ⬝ᵥ x = 1 → star y ⬝ᵥ y = 1 →
      Complex.normSq (star x ⬝ᵥ (Ω.B *ᵥ y)) = Complex.normSq (star x ⬝ᵥ (Ω.Bᵀ *ᵥ y)) := by
    intro x y hx hy
    have hy' : star (star y) ⬝ᵥ star y = 1 := by rw [star_star, dotProduct_comm]; exact hy
    have e := h _ _ (isEffect_vecMulVec hx) (isEffect_vecMulVec hy')
    rw [Ω.jointProb_rays, Ω.jointProb_rays, star_star] at e
    rw [e, Ω.dotProduct_swap]
  -- first polarization: equal projectors on `B y` and `Bᵀ y`
  have h2 : ∀ y : Fin n → ℂ, star y ⬝ᵥ y = 1 →
      vecMulVec (Ω.B *ᵥ y) (star (Ω.B *ᵥ y)) = vecMulVec (Ω.Bᵀ *ᵥ y) (star (Ω.Bᵀ *ᵥ y)) :=
    fun y hy => LinAlg.vecMulVec_eq_of_normSq fun x hx => h1 x y hx hy
  -- second polarization: `conj (B k l) B i j = conj (B l k) B j i`
  have hR : ∀ i j k l, star (Ω.B k l) * Ω.B i j = star (Ω.B l k) * Ω.B j i := by
    intro i j k l
    have hQ : vecMulVec (star (Ω.B k)) (Ω.B i) = vecMulVec (star (Ω.Bᵀ k)) (Ω.Bᵀ i) := by
      refine sub_eq_zero.1 (LinAlg.eq_zero_of_unit_form fun y hy => ?_)
      rw [Matrix.sub_mulVec, dotProduct_sub, LinAlg.form_rows, LinAlg.form_rows, sub_eq_zero]
      have e := congrFun (congrFun (h2 y hy) i) k
      simpa only [Matrix.vecMulVec_apply, Pi.star_apply] using e
    have e := congrFun (congrFun hQ l) j
    simpa only [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.transpose_apply] using e
  -- `B ≠ 0`
  obtain ⟨k, l, hkl⟩ : ∃ k l, Ω.B k l ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hB0 : Ω.B = 0 := Matrix.ext fun i j => hcon i j
    have h0 := Ω.normalized
    rw [hB0, Matrix.zero_mul, Matrix.trace_zero] at h0
    exact zero_ne_one h0
  have hlk : Ω.B l k ≠ 0 := by
    intro h0
    have e := hR k l k l
    rw [h0, star_zero, zero_mul] at e
    rcases mul_eq_zero.1 e with h3 | h3
    · exact hkl (star_eq_zero.1 h3)
    · exact hkl h3
  have hs : star (Ω.B l k) ≠ 0 := star_ne_zero.2 hlk
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = star (Ω.B k l) / star (Ω.B l k) := ⟨_, rfl⟩
  have hrel : ∀ i j, Ω.B j i = c * Ω.B i j := by
    intro i j
    have e := hR i j k l
    calc Ω.B j i = (star (Ω.B l k))⁻¹ * (star (Ω.B l k) * Ω.B j i) := by
          rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
      _ = (star (Ω.B l k))⁻¹ * (star (Ω.B k l) * Ω.B i j) := by rw [← e]
      _ = c * Ω.B i j := by rw [hc, div_eq_inv_mul, mul_assoc]
  have hc2 : c * c = 1 := by
    have e1 := hrel l k
    have e2 := hrel k l
    have e3 : (c * c - 1) * Ω.B k l = 0 := by
      calc (c * c - 1) * Ω.B k l = c * (c * Ω.B k l) - Ω.B k l := by ring
        _ = c * Ω.B l k - Ω.B k l := by rw [← e2]
        _ = 0 := by rw [← e1, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 e3).resolve_right hkl)
  rcases mul_self_eq_one_iff.1 hc2 with h3 | h3
  · left
    ext i j
    rw [Matrix.transpose_apply, hrel, h3, one_mul]
  · right
    ext i j
    rw [Matrix.transpose_apply, hrel, h3, Matrix.neg_apply, neg_one_mul]

end PairState

end ClosedDescription
