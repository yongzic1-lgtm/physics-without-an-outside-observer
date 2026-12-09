import Mathlib
import ClosedDescription.SharedMeasurement
import ClosedDescription.Observables
import ClosedDescription.TwoDescriptions
import ClosedDescription.SharedRecords
import ClosedDescription.Step
import ClosedDescription.Markings
import ClosedDescription.EndpointWeights.Labels
import ClosedDescription.EndpointWeights.Frames

/-!
# One smallest unit, at the bottom, and what is made of it

The two assumptions give one smallest unit of a measurement: one outcome against the rest, a test with two
outcomes. A test is a Hermitian projector `E`; its two outcomes are `E` and `1 - E`, and the difference of the
two outcomes is `X = E - (1 - E)` (`IsDifference`). Nothing above the bottom has a unit of its own: what is
solved for at every stage above it has this one form.

* **The form.** `X` is such a difference exactly when it is Hermitian with `X X = 1`; the test is then
  `E = (1 + X)/2`, fixed by the difference (`isDifference_iff`, `test_eq_half`, `isDifference_form`).
* **The unit at the bottom.** For a pair of systems with the smallest shared measurement, the shared
  observables of square one are exactly the differences `R - (1 - R)` of an indivisible shared answer `R`
  against its rest `1 - R`, which is indivisible too (`sharedObservable_sq_one_iff`); every shared observable
  is a real multiple of such a difference (`sharedObservable_eq_smul`).
* **A step is the unit applied.** The observable of every unit direction of a frame is such a difference;
  along each line the two outcomes are `(1 ± γ_t)/2`, the two one-sided readings of the line
  (`step_is_unit`, `line_is_unit`, `lineInst_outcomes`).
* **The same form above the bottom.** The solved succession of two steps on three or on five lines is the
  difference with the test `𝐉/m`, the projector on the uniform combination of the lines
  (`junction_isDifference`). A marking carried twice is `(1 - P) - P` exactly when `c² = -1`: the
  difference of the outcomes not marked and marked (`marking_mul_self_iff`, `marking_mul_self_isDifference`);
  so is the reversal `qᵀ q` of a coordinate part (`reversal_isDifference`). The effects of equal and of
  unequal labels at the two ends of a return are the two outcomes of one test (`labelTest_isDifference`).
* **One statement**: `one_unit`. Each of the four is Hermitian and squares to one.

Thing: the smallest unit of a measurement, one outcome against the rest; what is made of it.
Unknown: the form of the step, of the solved succession of two steps, of a marking carried by both systems, of the test of the two ends.
Uses: `PairState`, `PairState.Indivisible`, `PairState.Reciprocal`, `PairState.SmallestSharedMeasurement`, `PairState.pairing`, `PairState.indivisible_iff` (`SharedMeasurement`); `Problem.OneSpace.isUnitVec_single`; `PairState.isPairing_of_solution` (`Uniqueness`); `IsSharedObservable`, `IsSharedObservable.sq`, `isSharedObservable_smul`, `isSharedObservable_neg`, `ofReal_smul_matrix`, `plane`, `answer_difference`, `exists_plane_of_sq_one` (`Observables`); `IsFrame` (`TwoDescriptions`); `lineSum`, `lineSum_isSharedObservable`, `lineSum_mul_self`, `IsFrame.line_sq`, `lineInst`, `lineInst_true`, `lineInst_false` (`SharedRecords`); `Step.junction`, `Step.junction_eq`, `Step.UnchangedOn`, `Step.ones_mul_ones`, `Step.card_ne_zero_of` (`Step`); `Problem.Tables.ones`; `Markings.marking`, `Markings.marking_mul`, `Markings.proj_facts`, `Markings.PD_herm`, `Markings.PD_idem` (`Markings`); `Problem.Charges.PD`, `EndpointWeights.qPhase`, `EndpointWeights.reversal_eq` (`EndpointWeights.Frames`); `EndpointWeights.LabelTest`, `EndpointWeights.plusEffect`, `LabelTest.plus_eq` (`EndpointWeights.Labels`); Mathlib (matrices, positive semidefinite matrices and their trace, the order of the complex numbers, the square root).
Gives: `IsDifference`, `isDifference_iff`, `test_eq_half`, `isDifference_form`; `sharedObservable_sq_one_iff`; `sharedObservable_eq_smul`; `step_is_unit`, `line_is_unit`, `lineInst_outcomes`; `junction_isDifference`; `marking_mul_self_iff`, `marking_mul_self_isDifference`, `reversal_isDifference`; `labelTest_isDifference`; `one_unit`.
-/

namespace ClosedDescription.OneUnit

open Matrix
open scoped ComplexOrder

/-- **The difference of the two outcomes of a test.** A test is a Hermitian projector `E`; its two outcomes
are `E` and `1 - E`. -/
def IsDifference {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) : Prop :=
  ∃ E : Matrix n n ℂ, Eᴴ = E ∧ E * E = E ∧ X = E - (1 - E)

/-! ## The form -/

section Form

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- One half is real. -/
theorem conj_half : star (1 / 2 : ℂ) = 1 / 2 := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
  exact Complex.conj_ofReal _

/-- **The form.** The difference of the two outcomes of a test is exactly a Hermitian matrix of square
one. -/
theorem isDifference_iff (X : Matrix n n ℂ) : IsDifference X ↔ Xᴴ = X ∧ X * X = 1 := by
  constructor
  · rintro ⟨E, hEh, hEE, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hEh]
    · simp only [sub_mul, mul_sub, one_mul, mul_one, hEE]
      abel
  · rintro ⟨hXh, hXX⟩
    refine ⟨(1 / 2 : ℂ) • (1 + X), ?_, ?_, by module⟩
    · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one, hXh, conj_half]
    · simp only [smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hXX]
      module

omit [Fintype n] in
/-- **The test is fixed by the difference**: `X = E - (1 - E)` gives `E = (1 + X)/2`. -/
theorem test_eq_half {X E : Matrix n n ℂ} (hX : X = E - (1 - E)) : E = (1 / 2 : ℂ) • (1 + X) := by
  rw [hX]
  module

/-- The form, in one statement: the difference of the two outcomes of a test is a Hermitian matrix of square
one and every such matrix is one; the test of a difference is `(1 + X)/2`. -/
theorem isDifference_form (X : Matrix n n ℂ) :
    (IsDifference X ↔ Xᴴ = X ∧ X * X = 1) ∧
      ∀ E : Matrix n n ℂ, Eᴴ = E → E * E = E → X = E - (1 - E) → E = (1 / 2 : ℂ) • (1 + X) :=
  ⟨isDifference_iff X, fun _ _ _ hX => test_eq_half hX⟩

end Form

/-! ## The unit at the bottom -/

section Pair

variable (Ω : PairState 4)

/-- The plane of a state and its partner, in the names of the pair: `v v† + (Θ v)(Θ v)†`. -/
theorem plane_eq_pairing (v : Fin 4 → ℂ) :
    plane ((2 : ℂ) • Ω.B) v =
      vecMulVec v (star v) + vecMulVec (Ω.pairing v) (star (Ω.pairing v)) :=
  rfl

/-- The outcome `(1 + X)/2` of a shared observable `X` of square one is an indivisible shared answer. -/
theorem indivisible_half_add (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    {X : Matrix (Fin 4) (Fin 4) ℂ} (hX : IsSharedObservable ((2 : ℂ) • Ω.B) X) (h1 : X * X = 1) :
    Ω.Indivisible ((1 / 2 : ℂ) • (1 + X)) := by
  obtain ⟨v, hv, rfl⟩ := exists_plane_of_sq_one (PairState.isPairing_of_solution Ω hrec hmin) hX h1
  rw [Ω.indivisible_iff hrec hmin]
  refine ⟨v, hv, ?_⟩
  rw [← plane_eq_pairing Ω v]
  module

/-- **The shared observables of square one are exactly the differences of the two outcomes of the unit**:
an indivisible shared answer `R` against its rest `1 - R`, which is indivisible too. -/
theorem sharedObservable_sq_one_iff (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    (X : Matrix (Fin 4) (Fin 4) ℂ) :
    (IsSharedObservable ((2 : ℂ) • Ω.B) X ∧ X * X = 1) ↔
      ∃ R, Ω.Indivisible R ∧ Ω.Indivisible (1 - R) ∧ X = R - (1 - R) := by
  constructor
  · rintro ⟨hX, h1⟩
    refine ⟨(1 / 2 : ℂ) • (1 + X), indivisible_half_add Ω hrec hmin hX h1, ?_, by module⟩
    have e : (1 : Matrix (Fin 4) (Fin 4) ℂ) - (1 / 2 : ℂ) • (1 + X) = (1 / 2 : ℂ) • (1 + -X) := by
      module
    rw [e]
    exact indivisible_half_add Ω hrec hmin (isSharedObservable_neg hX) (by rw [neg_mul_neg, h1])
  · rintro ⟨R, hR, -, rfl⟩
    obtain ⟨v, hv, rfl⟩ := (Ω.indivisible_iff hrec hmin R).1 hR
    rw [← plane_eq_pairing Ω v]
    have e : plane ((2 : ℂ) • Ω.B) v - (1 - plane ((2 : ℂ) • Ω.B) v) =
        (2 : ℂ) • plane ((2 : ℂ) • Ω.B) v - 1 := by
      module
    rw [e]
    exact answer_difference (PairState.isPairing_of_solution Ω hrec hmin) v hv

/-- **Every shared observable is a real multiple of a difference of the two outcomes of the unit.** -/
theorem sharedObservable_eq_smul (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    {X : Matrix (Fin 4) (Fin 4) ℂ} (hX : IsSharedObservable ((2 : ℂ) • Ω.B) X) :
    ∃ (r : ℝ) (R : Matrix (Fin 4) (Fin 4) ℂ), Ω.Indivisible R ∧ Ω.Indivisible (1 - R) ∧
      X = (r : ℂ) • (R - (1 - R)) := by
  -- the square of `X` is a nonnegative real multiple of one
  obtain ⟨d, hd0, hXX⟩ : ∃ d : ℝ, 0 ≤ d ∧ X * X = (d : ℂ) • 1 := by
    have h0 : 0 ≤ (X * X).trace := by
      have h := (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg
      rwa [hX.1] at h
    have hsq := IsSharedObservable.sq (PairState.isPairing_of_solution Ω hrec hmin) hX
    generalize (X * X).trace = t at h0 hsq
    obtain ⟨r, rfl⟩ : ∃ r : ℝ, t = r :=
      ⟨t.re, Complex.ext (by simp) (by simp [← (Complex.nonneg_iff.1 h0).2])⟩
    refine ⟨r / 4, div_nonneg (Complex.zero_le_real.1 h0) (by norm_num), ?_⟩
    rw [hsq, Complex.ofReal_div, Complex.ofReal_ofNat]
  rcases hd0.eq_or_lt with hd | hd
  · -- `X = 0`: the test of the smallest shared measurement at any state, with the factor zero
    have hX0 : X = 0 := by
      apply Matrix.conjTranspose_mul_self_eq_zero.1
      rw [hX.1, hXX, ← hd, Complex.ofReal_zero, zero_smul]
    obtain ⟨R, hR, hR1, -⟩ := hmin (Pi.single 0 1) (Problem.OneSpace.isUnitVec_single 0)
    exact ⟨0, R, hR, hR1, by rw [hX0, Complex.ofReal_zero, zero_smul]⟩
  · -- `X / √d` is a shared observable of square one
    obtain ⟨r, hr0, rfl⟩ : ∃ r : ℝ, 0 < r ∧ r * r = d :=
      ⟨Real.sqrt d, Real.sqrt_pos.2 hd, Real.mul_self_sqrt hd0⟩
    have hr : r ≠ 0 := hr0.ne'
    have hc : ((r⁻¹ : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ) * ((r * r : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul,
        show r⁻¹ * r⁻¹ * (r * r) = 1 by rw [mul_mul_mul_comm, inv_mul_cancel₀ hr, one_mul],
        Complex.ofReal_one]
    have hY : IsSharedObservable ((2 : ℂ) • Ω.B) (((r⁻¹ : ℝ) : ℂ) • X) := by
      have h := isSharedObservable_smul r⁻¹ hX
      rwa [← ofReal_smul_matrix] at h
    have hY1 : ((r⁻¹ : ℝ) : ℂ) • X * (((r⁻¹ : ℝ) : ℂ) • X) = 1 := by
      rw [smul_mul_smul_comm, hXX, smul_smul, hc, one_smul]
    obtain ⟨R, hR, hR1, hYR⟩ := (sharedObservable_sq_one_iff Ω hrec hmin _).1 ⟨hY, hY1⟩
    refine ⟨r, R, hR, hR1, ?_⟩
    rw [← hYR, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr, Complex.ofReal_one, one_smul]

/-! ## A step is the unit applied -/

/-- **The two outcomes of the unit along a line**: `(1 + γ_t)/2` and `(1 - γ_t)/2` are indivisible shared
answers, and the line is their difference. -/
theorem line_is_unit (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (t : Fin 5) :
    Ω.Indivisible ((1 / 2 : ℂ) • (1 + γ t)) ∧ Ω.Indivisible ((1 / 2 : ℂ) • (1 - γ t)) ∧
      γ t = (1 / 2 : ℂ) • (1 + γ t) - (1 / 2 : ℂ) • (1 - γ t) := by
  refine ⟨indivisible_half_add Ω hrec hmin (hγ.shared t) (hγ.line_sq t), ?_, by module⟩
  rw [sub_eq_add_neg]
  exact indivisible_half_add Ω hrec hmin (isSharedObservable_neg (hγ.shared t))
    (by rw [neg_mul_neg, hγ.line_sq t])

/-- **A step is the unit applied.** The observable of a unit direction of a frame is the difference of an
indivisible shared answer and its rest; along every line the two outcomes are `(1 ± γ_t)/2`. -/
theorem step_is_unit (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (x : Fin 5 → ℝ)
    (hx : ∑ t, x t ^ 2 = 1) :
    (∃ R, Ω.Indivisible R ∧ Ω.Indivisible (1 - R) ∧ lineSum γ x = R - (1 - R)) ∧
      ∀ t, Ω.Indivisible ((1 / 2 : ℂ) • (1 + γ t)) ∧ Ω.Indivisible ((1 / 2 : ℂ) • (1 - γ t)) ∧
        γ t = (1 / 2 : ℂ) • (1 + γ t) - (1 / 2 : ℂ) • (1 - γ t) :=
  ⟨(sharedObservable_sq_one_iff Ω hrec hmin _).1
      ⟨lineSum_isSharedObservable hγ x, by rw [lineSum_mul_self hγ, hx, one_smul]⟩,
    line_is_unit Ω hrec hmin hγ⟩

/-- The two outcomes of the unit along a line are the two one-sided readings of the line: the two matrices
of its instrument `lineInst`. -/
theorem lineInst_outcomes (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (t : Fin 5) :
    Ω.Indivisible ((lineInst γ hγ t).1 true) ∧ Ω.Indivisible ((lineInst γ hγ t).1 false) ∧
      γ t = (lineInst γ hγ t).1 true - (lineInst γ hγ t).1 false := by
  rw [lineInst_true, lineInst_false]
  exact line_is_unit Ω hrec hmin hγ t

/-! ## The solved succession of two steps -/

/-- The projector on the uniform combination of `m` lines, `𝐉/m`, is a test. -/
theorem uniform_test {m : ℕ} (hm : m ≠ 0) :
    ((1 / (m : ℂ)) • Problem.Tables.ones m ℂ)ᴴ = (1 / (m : ℂ)) • Problem.Tables.ones m ℂ ∧
      (1 / (m : ℂ)) • Problem.Tables.ones m ℂ * ((1 / (m : ℂ)) • Problem.Tables.ones m ℂ) =
        (1 / (m : ℂ)) • Problem.Tables.ones m ℂ := by
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have hs : star (1 / (m : ℂ)) = 1 / (m : ℂ) := by
    rw [show (1 / (m : ℂ)) = ((1 / (m : ℝ) : ℝ) : ℂ) by norm_num]
    exact Complex.conj_ofReal _
  refine ⟨?_, ?_⟩
  · ext i j
    rw [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.smul_apply]
    simp only [Problem.Tables.ones, smul_eq_mul, mul_one]
    exact hs
  · rw [smul_mul_smul_comm, Step.ones_mul_ones, smul_smul, mul_assoc, one_div_mul_cancel hm', mul_one]

/-- **The solved succession of two steps is the difference of the two outcomes of a test**: under the
hypotheses of `Step.junction_eq` the junction is `E - (1 - E)` with the test `E = 𝐉/m`, the projector on
the uniform combination of the lines. -/
theorem junction_isDifference (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (h : IsFrame ((2 : ℂ) • Ω.B) γ) {M : Finset (Fin 5)}
    (hM : M.card = 3 ∨ M.card = 5) {x : Fin 5 → ℝ} (hx0 : ∀ t, t ∉ M → x t = 0)
    (hx1 : ∑ t, x t ^ 2 = 1) (hU : Step.UnchangedOn γ M x) :
    ((1 / (M.card : ℂ)) • Problem.Tables.ones M.card ℂ)ᴴ =
        (1 / (M.card : ℂ)) • Problem.Tables.ones M.card ℂ ∧
      (1 / (M.card : ℂ)) • Problem.Tables.ones M.card ℂ *
          ((1 / (M.card : ℂ)) • Problem.Tables.ones M.card ℂ) =
        (1 / (M.card : ℂ)) • Problem.Tables.ones M.card ℂ ∧
      Step.junction Ω h M x hx1 =
        (1 / (M.card : ℂ)) • Problem.Tables.ones M.card ℂ -
          (1 - (1 / (M.card : ℂ)) • Problem.Tables.ones M.card ℂ) ∧
      IsDifference (Step.junction Ω h M x hx1) := by
  have he : Step.junction Ω h M x hx1 =
      (1 / (M.card : ℂ)) • Problem.Tables.ones M.card ℂ -
        (1 - (1 / (M.card : ℂ)) • Problem.Tables.ones M.card ℂ) := by
    rw [Step.junction_eq Ω hrec hmin h hM hx0 hx1 hU]
    module
  obtain ⟨hEh, hEE⟩ := uniform_test (Step.card_ne_zero_of hM)
  exact ⟨hEh, hEE, he, _, hEh, hEE, he⟩

end Pair

/-! ## A marking carried by both systems -/

section Marking

variable {P : Matrix (Fin 6) (Fin 6) ℂ}

/-- **A marking carried by both systems.** The phase `c` on a nonzero part, applied twice, is the difference
of not marked and marked, `(1 - P) - P`, exactly when `c² = -1`. -/
theorem marking_mul_self_iff (hPP : P * P = P) (hP0 : P ≠ 0) (c : ℂ) :
    Markings.marking P c * Markings.marking P c = (1 - P) - P ↔ c ^ 2 = -1 := by
  rw [Markings.marking_mul hPP]
  unfold Markings.marking
  constructor
  · intro h
    have h1 : (c * c + 1) • P = 0 := by
      have e : (c * c + 1) • P = (1 - P + (c * c) • P) - ((1 - P) - P) := by module
      rw [e, h, sub_self]
    have h2 : c * c + 1 = 0 := (smul_eq_zero.1 h1).resolve_right hP0
    linear_combination h2
  · intro hc
    have hcc : c * c = -1 := by linear_combination hc
    rw [hcc]
    module

/-- Hence the marking applied twice at `c² = -1` is the difference of the two outcomes of the test `1 - P`:
not marked against marked. -/
theorem marking_mul_self_isDifference (hPh : Pᴴ = P) (hPP : P * P = P) {c : ℂ} (hc : c ^ 2 = -1) :
    (1 - P)ᴴ = 1 - P ∧ (1 - P) * (1 - P) = 1 - P ∧
      Markings.marking P c * Markings.marking P c = (1 - P) - (1 - (1 - P)) ∧
      IsDifference (Markings.marking P c * Markings.marking P c) := by
  have hEh : (1 - P)ᴴ = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
  have hEE : (1 - P) * (1 - P) = 1 - P := (Markings.proj_facts hPP).2.2
  have hq : Markings.marking P c * Markings.marking P c = (1 - P) - (1 - (1 - P)) := by
    have hcc : c * c = -1 := by linear_combination hc
    rw [Markings.marking_mul hPP, hcc]
    unfold Markings.marking
    module
  exact ⟨hEh, hEE, hq, 1 - P, hEh, hEE, hq⟩

/-- The same at the six antisymmetric coordinates: the phase of a marking on a coordinate part `S` is the
marking of its coordinate projector, and the reversal `qᵀ q = 1 - 2 P_S` that both systems carry at
`c² = -1` is the difference of the two outcomes of the test `1 - P_S`. -/
theorem reversal_isDifference (S : Finset (Fin 6)) {c : ℂ} (hc : c ^ 2 = -1) :
    EndpointWeights.qPhase S c = Markings.marking (Problem.Charges.PD S) c ∧
      (EndpointWeights.qPhase S c)ᵀ * EndpointWeights.qPhase S c =
        (1 - Problem.Charges.PD S) - (1 - (1 - Problem.Charges.PD S)) ∧
      IsDifference ((EndpointWeights.qPhase S c)ᵀ * EndpointWeights.qPhase S c) := by
  have hq : (EndpointWeights.qPhase S c)ᵀ * EndpointWeights.qPhase S c =
      (1 - Problem.Charges.PD S) - (1 - (1 - Problem.Charges.PD S)) := by
    rw [EndpointWeights.reversal_eq S c hc]
    module
  have hEh : (1 - Problem.Charges.PD S)ᴴ = 1 - Problem.Charges.PD S := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Markings.PD_herm]
  exact ⟨rfl, hq, 1 - Problem.Charges.PD S, hEh, (Markings.proj_facts (Markings.PD_idem S)).2.2, hq⟩

end Marking

/-! ## The test of the two ends -/

/-- **The test of the two ends.** The effects of equal and of unequal labels add up to one, the first is a
Hermitian projector, and their difference is the difference of the two outcomes of that one test. -/
theorem labelTest_isDifference {n : ℕ} (T : EndpointWeights.LabelTest n) :
    T.plus + T.minus = 1 ∧ T.plusᴴ = T.plus ∧ T.plus * T.plus = T.plus ∧
      T.plus - T.minus = T.plus - (1 - T.plus) ∧ IsDifference (T.plus - T.minus) := by
  have hH : T.plusᴴ = T.plus := T.plus_nonneg.isHermitian
  have hPP : T.plus * T.plus = T.plus := by
    rw [T.plus_eq, EndpointWeights.plusEffect, Matrix.diagonal_mul_diagonal]
    congr 1
    funext p
    split_ifs <;> simp
  have hD : T.plus - T.minus = T.plus - (1 - T.plus) := by
    rw [← T.add_eq]
    abel
  exact ⟨T.add_eq, hH, hPP, hD, T.plus, hH, hPP, hD⟩

/-! ## One statement -/

/-- **One unit.** For a pair of systems with a frame: the step of every unit direction is the difference of
the two outcomes of the unit; the solved succession of two steps on three and on five lines, the marking
carried by both systems at `c² = -1`, and the test of the two ends are each the difference of the two outcomes
of a test; each of the four is therefore Hermitian and squares to one. -/
theorem one_unit (Ω : PairState 4) (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) :
    (∀ x : Fin 5 → ℝ, ∑ t, x t ^ 2 = 1 →
      (∃ R, Ω.Indivisible R ∧ Ω.Indivisible (1 - R) ∧ lineSum γ x = R - (1 - R)) ∧
        IsDifference (lineSum γ x) ∧ (lineSum γ x)ᴴ = lineSum γ x ∧ lineSum γ x * lineSum γ x = 1) ∧
    (∀ (M : Finset (Fin 5)) (x : Fin 5 → ℝ) (hx1 : ∑ t, x t ^ 2 = 1), (M.card = 3 ∨ M.card = 5) →
      (∀ t, t ∉ M → x t = 0) → Step.UnchangedOn γ M x →
        IsDifference (Step.junction Ω hγ M x hx1) ∧
          (Step.junction Ω hγ M x hx1)ᴴ = Step.junction Ω hγ M x hx1 ∧
          Step.junction Ω hγ M x hx1 * Step.junction Ω hγ M x hx1 = 1) ∧
    (∀ (P : Matrix (Fin 6) (Fin 6) ℂ) (c : ℂ), Pᴴ = P → P * P = P → c ^ 2 = -1 →
      IsDifference (Markings.marking P c * Markings.marking P c) ∧
        (Markings.marking P c * Markings.marking P c)ᴴ = Markings.marking P c * Markings.marking P c ∧
        Markings.marking P c * Markings.marking P c * (Markings.marking P c * Markings.marking P c) = 1) ∧
    (∀ (n : ℕ) (T : EndpointWeights.LabelTest n),
      IsDifference (T.plus - T.minus) ∧ (T.plus - T.minus)ᴴ = T.plus - T.minus ∧
        (T.plus - T.minus) * (T.plus - T.minus) = 1) := by
  refine ⟨fun x hx => ?_, fun M x hx1 hM hx0 hU => ?_, fun P c hPh hPP hc => ?_, fun n T => ?_⟩
  · have hD : IsDifference (lineSum γ x) := (isDifference_iff _).2
      ⟨(lineSum_isSharedObservable hγ x).1, by rw [lineSum_mul_self hγ, hx, one_smul]⟩
    exact ⟨(step_is_unit Ω hrec hmin hγ x hx).1, hD, (isDifference_iff _).1 hD⟩
  · have hD := (junction_isDifference Ω hrec hmin hγ hM hx0 hx1 hU).2.2.2
    exact ⟨hD, (isDifference_iff _).1 hD⟩
  · have hD := (marking_mul_self_isDifference hPh hPP hc).2.2.2
    exact ⟨hD, (isDifference_iff _).1 hD⟩
  · have hD := (labelTest_isDifference T).2.2.2.2
    exact ⟨hD, (isDifference_iff _).1 hD⟩

end ClosedDescription.OneUnit
