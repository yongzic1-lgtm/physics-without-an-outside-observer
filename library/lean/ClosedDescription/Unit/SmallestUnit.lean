import Mathlib
import ClosedDescription.Assumptions.Assumptions
import ClosedDescription.Unit.Pairing
import ClosedDescription.Unit.SharedMeasurement
import ClosedDescription.Assumptions.TwoAssumptions

/-!
# The measurements are in the domain; the smallest unit is selected in it

In a description with nothing outside it the measurements and their outcomes are themselves elements:
what detects is a system in a state. A table `p x y`, the probability that the element `y` as the
detector registers the element `x`, is closed when the first assumption holds for the elements in both
roles (`Kind.IsClosedTable`). When the exchange of the two roles keeps the table, the two conditions are
one (`Kind.A1_asSystem_iff_asDetector`) and the elements up to indistinguishability form a closed table
(`Kind.closedTable_of_symm`). For any table, the table induced on any identification of the elements is
closed exactly when the identification is indistinguishability in each role
(`Kind.isClosedTable_lift_iff`); the two indistinguishabilities can differ, and then no identification
is closed (`Kind.exists_table_not_closed`).

The smallest unit need not then be assumed: it is selected. For a pair with full support an answer `E`
lies below an answer `F` exactly when the first system never records `E` without the second recording
`F` (`PairState.below_iff_posSemidef`, `PairState.below_iff_mul_eq`), so that an indivisible answer is a
minimal element in the sense of the records (`PairState.indivisible_iff_below`). For each state the least
shared answer certain on it (`PairState.IsLeastShared`) is selected; the test 'it against the rest' is a
smallest unit when the rest is the least shared answer of another state with the same weight
(`PairState.SelectsSmallestUnit`). For a reciprocal pair this selection is the condition of the smallest
shared measurement (`PairState.smallest_iff_selects`). The least answer of a state is the projector on the
plane of the state and its partner (`PairState.isLeastShared_iff`), and the theorem of the four amplitudes
holds with the selection in the place of the condition (`PairState.four_amplitudes_of_selects`). The
selection forces full support (`PairState.det_ne_zero_of_selects`): with a state that the coefficients do
not reach, the least answer of every state would be its own projector, which the pairing forbids.

The sign of the pairing follows from the second assumption alone: if the probability that the two
systems are found in the same state is the same for every state, the matrix of coefficients is
antisymmetric (`PairState.transpose_eq_neg_of_sameState`, at least two amplitudes); with one amplitude it
fails (`PairState.sameState_one_amplitude`).

Thing: a pair of systems, each the other's detector; the answers on which the two agree.
Unknown: the least answer that is certain on a state; whether the rest of its test is an answer of the same kind.
Uses: `Kind`, `Kind.Indistinguishable`, `Kind.Physical`, `Kind.toPhysical_eq_iff` (the first module); `Kind.A1`, `Kind.toPhysical_surjective` (`TwoAssumptions`); `PairState`, `PairState.jointProb`, `PairState.Reciprocal`, `PairState.transpose_eq_or_neg`, `PairState.jointProb_rays` and the lemmas of `LinAlg` (`Pairing`); `PairState.Shared`, `PairState.Indivisible`, `PairState.SmallestSharedMeasurement`, `PairState.pairing`, `PairState.four_amplitudes`, `PairState.indivisible_iff` with the steps of its proof (`Shared.mul_transpose`, `Shared.isProjector`, `shared_of_proj`, `mul_mul_transpose_eq_zero`, `det_ne_zero_of_smallest`, `transpose_eq_neg`, `marginal_quarter`, `planeProj` and its lemmas, `indivisible_eq_planeProj`) (`SharedMeasurement`); `Problem.OneSpace.exists_unit_smul`, `exists_unit_quad_zero`, `quad_eq_zero_iff`; Mathlib (positive matrices, traces, quotients).
Gives: `Kind.IsClosedTable`, `Kind.A1_asSystem_iff_asDetector`, `Kind.closedTable_of_symm`, `Kind.isClosedTable_lift_iff`; `PairState.Below`, `PairState.below_iff_posSemidef`, `PairState.indivisible_iff_below`; `PairState.IsLeastShared`, `PairState.SelectsSmallestUnit`, `PairState.isLeastShared_iff`, `PairState.selectsSmallestUnit_of_smallest`, `PairState.smallest_iff_selects`, `PairState.four_amplitudes_of_selects`; `PairState.transpose_eq_neg_of_sameState`.
-/

namespace ClosedDescription

universe u

open Matrix
open scoped ComplexOrder

/-! ## The closure: the measurements are in the domain -/

/-- A closed table: `p x y` is the probability that the element `y`, as the detector, registers the
element `x`. The elements in the role of the system are distinguished by the elements as detectors, and
the elements in the role of the detector by the elements as systems. -/
def Kind.asSystem {X : Type u} (p : X → X → ℝ) : Kind X := ⟨X, fun y x => p x y⟩
def Kind.asDetector {X : Type u} (p : X → X → ℝ) : Kind X := ⟨X, fun x y => p x y⟩

/-- The measurements are in the domain: the first assumption holds for the elements in both roles. -/
def Kind.IsClosedTable {X : Type u} (p : X → X → ℝ) : Prop := (Kind.asSystem p).A1 ∧ (Kind.asDetector p).A1

namespace Kind

variable {X : Type u}

/-- For a table that the exchange of the two roles keeps, two elements are indistinguishable as systems
exactly when they are indistinguishable as detectors. -/
theorem indistinguishable_asSystem_iff (p : X → X → ℝ) (hp : ∀ x y, p x y = p y x) (x y : X) :
    (Kind.asSystem p).Indistinguishable x y ↔ (Kind.asDetector p).Indistinguishable x y := by
  constructor
  · intro h c
    show p c x = p c y
    rw [← hp x c, ← hp y c]
    exact h c
  · intro h c
    show p x c = p y c
    rw [hp x c, hp y c]
    exact h c

/-- **The two conditions of a closed table are one** for a table that the exchange of the two roles
keeps. -/
theorem A1_asSystem_iff_asDetector (p : X → X → ℝ) (hp : ∀ x y, p x y = p y x) :
    (Kind.asSystem p).A1 ↔ (Kind.asDetector p).A1 :=
  ⟨fun h x y hxy => h x y ((indistinguishable_asSystem_iff p hp x y).2 hxy),
    fun h x y hxy => h x y ((indistinguishable_asSystem_iff p hp x y).1 hxy)⟩

/-- A table whose two indistinguishabilities coincide has the same value on indistinguishable elements,
in both arguments. -/
theorem table_congr (p : X → X → ℝ)
    (hp : ∀ x y, (Kind.asSystem p).Indistinguishable x y ↔ (Kind.asDetector p).Indistinguishable x y)
    {x x' y y' : X} (hx : (Kind.asSystem p).Indistinguishable x x')
    (hy : (Kind.asSystem p).Indistinguishable y y') : p x y = p x' y' := by
  have h1 : p x y = p x' y := hx y
  have h2 : p x' y = p x' y' := (hp y y').1 hy x'
  exact h1.trans h2

/-- The table that `p` induces on its elements up to indistinguishability. -/
def inducedTable (p : X → X → ℝ)
    (hp : ∀ x y, (Kind.asSystem p).Indistinguishable x y ↔ (Kind.asDetector p).Indistinguishable x y) :
    (Kind.asSystem p).Physical → (Kind.asSystem p).Physical → ℝ :=
  fun a b => Quotient.lift₂ (s₁ := (Kind.asSystem p).setoid) (s₂ := (Kind.asSystem p).setoid) p
    (fun x y x' y' hx hy => table_congr p hp (x := x) (x' := x') (y := y) (y' := y') hx hy) a b

theorem inducedTable_toPhysical (p : X → X → ℝ)
    (hp : ∀ x y, (Kind.asSystem p).Indistinguishable x y ↔ (Kind.asDetector p).Indistinguishable x y)
    (x y : X) :
    inducedTable p hp ((Kind.asSystem p).toPhysical x) ((Kind.asSystem p).toPhysical y) = p x y :=
  rfl

/-- The induced table is closed. -/
theorem isClosedTable_inducedTable (p : X → X → ℝ)
    (hp : ∀ x y, (Kind.asSystem p).Indistinguishable x y ↔ (Kind.asDetector p).Indistinguishable x y) :
    Kind.IsClosedTable (inducedTable p hp) := by
  constructor
  · intro a b h
    obtain ⟨x, rfl⟩ := (Kind.asSystem p).toPhysical_surjective a
    obtain ⟨y, rfl⟩ := (Kind.asSystem p).toPhysical_surjective b
    apply ((Kind.asSystem p).toPhysical_eq_iff x y).2
    intro c
    exact h ((Kind.asSystem p).toPhysical c)
  · intro a b h
    obtain ⟨x, rfl⟩ := (Kind.asSystem p).toPhysical_surjective a
    obtain ⟨y, rfl⟩ := (Kind.asSystem p).toPhysical_surjective b
    apply ((Kind.asSystem p).toPhysical_eq_iff x y).2
    apply (hp x y).2
    intro c
    exact h ((Kind.asSystem p).toPhysical c)

/-- **The closure, for a table that the exchange of the two roles keeps.** The table that `p` induces on
its elements up to indistinguishability is well defined in both arguments, and it is closed. -/
theorem closedTable_of_symm (p : X → X → ℝ) (hp : ∀ x y, p x y = p y x) :
    ∃ q : (Kind.asSystem p).Physical → (Kind.asSystem p).Physical → ℝ,
      (∀ x y, q ((Kind.asSystem p).toPhysical x) ((Kind.asSystem p).toPhysical y) = p x y) ∧
      Kind.IsClosedTable q :=
  ⟨inducedTable p (indistinguishable_asSystem_iff p hp), fun _ _ => rfl,
    isClosedTable_inducedTable p (indistinguishable_asSystem_iff p hp)⟩

/-- **The closure, for any table.** The table induced on the classes of any identification of the
elements is closed exactly when two elements are identified precisely when they are indistinguishable
as systems, and precisely when they are indistinguishable as detectors. -/
theorem isClosedTable_lift_iff (p : X → X → ℝ) (s : Setoid X) (q : Quotient s → Quotient s → ℝ)
    (hq : ∀ x y, q (Quotient.mk s x) (Quotient.mk s y) = p x y) :
    Kind.IsClosedTable q ↔
      (∀ x y, Quotient.mk s x = Quotient.mk s y ↔ (Kind.asSystem p).Indistinguishable x y) ∧
      (∀ x y, Quotient.mk s x = Quotient.mk s y ↔ (Kind.asDetector p).Indistinguishable x y) := by
  have hsys : ∀ x x', Quotient.mk s x = Quotient.mk s x' →
      (Kind.asSystem p).Indistinguishable x x' := by
    intro x x' h y
    show p x y = p x' y
    rw [← hq x y, ← hq x' y, h]
  have hdet : ∀ x x', Quotient.mk s x = Quotient.mk s x' →
      (Kind.asDetector p).Indistinguishable x x' := by
    intro x x' h y
    show p y x = p y x'
    rw [← hq y x, ← hq y x', h]
  have isys : ∀ x x', (Kind.asSystem q).Indistinguishable (Quotient.mk s x) (Quotient.mk s x') ↔
      (Kind.asSystem p).Indistinguishable x x' := by
    intro x x'
    constructor
    · intro h y
      show p x y = p x' y
      rw [← hq x y, ← hq x' y]
      exact h (Quotient.mk s y)
    · intro h c
      obtain ⟨y, rfl⟩ := Quotient.exists_rep c
      show q (Quotient.mk s x) (Quotient.mk s y) = q (Quotient.mk s x') (Quotient.mk s y)
      rw [hq, hq]
      exact h y
  have idet : ∀ x x', (Kind.asDetector q).Indistinguishable (Quotient.mk s x) (Quotient.mk s x') ↔
      (Kind.asDetector p).Indistinguishable x x' := by
    intro x x'
    constructor
    · intro h y
      show p y x = p y x'
      rw [← hq y x, ← hq y x']
      exact h (Quotient.mk s y)
    · intro h c
      obtain ⟨y, rfl⟩ := Quotient.exists_rep c
      show q (Quotient.mk s y) (Quotient.mk s x) = q (Quotient.mk s y) (Quotient.mk s x')
      rw [hq, hq]
      exact h y
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun x y => ⟨hsys x y, fun h => h1 _ _ ((isys x y).2 h)⟩,
      fun x y => ⟨hdet x y, fun h => h2 _ _ ((idet x y).2 h)⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun a b h => ?_, fun a b h => ?_⟩
    · obtain ⟨x, rfl⟩ := Quotient.exists_rep a
      obtain ⟨y, rfl⟩ := Quotient.exists_rep b
      exact (h1 x y).2 ((isys x y).1 h)
    · obtain ⟨x, rfl⟩ := Quotient.exists_rep a
      obtain ⟨y, rfl⟩ := Quotient.exists_rep b
      exact (h2 x y).2 ((idet x y).1 h)

/-- **Not every table closes.** Every detector registers the element `true` and never the element
`false`: as detectors the two elements are one, as systems they differ, and no identification of the
elements gives a closed table. -/
theorem exists_table_not_closed :
    ∃ p : Bool → Bool → ℝ, ∀ (s : Setoid Bool) (q : Quotient s → Quotient s → ℝ),
      (∀ x y, q (Quotient.mk s x) (Quotient.mk s y) = p x y) → ¬ Kind.IsClosedTable q := by
  refine ⟨fun x _ => bif x then 1 else 0, fun s q hq hc => ?_⟩
  have h := (isClosedTable_lift_iff _ s q hq).1 hc
  have hsys := (h.1 true false).1 ((h.2 true false).2 fun _ => rfl)
  exact one_ne_zero (hsys true : (1 : ℝ) = 0)

end Kind

namespace LinAlg

variable {n : ℕ}

/-- Two matrices each of which lies above the other are equal. -/
theorem eq_of_posSemidef_sub {A C : Matrix (Fin n) (Fin n) ℂ} (h1 : (A - C).PosSemidef)
    (h2 : (C - A).PosSemidef) : A = C := by
  have t1 := h1.trace_nonneg
  have t2 := h2.trace_nonneg
  have e : (C - A).trace = -(A - C).trace := by rw [← Matrix.trace_neg, neg_sub]
  rw [e] at t2
  have ht : (A - C).trace = 0 := le_antisymm (neg_nonneg.1 t2) t1
  exact sub_eq_zero.1 (h1.trace_eq_zero_iff.1 ht)

/-- The rest of a test has the trace of the answer exactly when the answer has half the trace of the
identity. -/
theorem two_mul_trace_of_rest {R : Matrix (Fin n) (Fin n) ℂ} (h : (1 - R).trace = R.trace) :
    2 * R.trace = n := by
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin] at h
  linear_combination -h

end LinAlg

namespace PairState
variable {n : ℕ} (Ω : PairState n)

/-- The answer `E` of the first system is never recorded without the answer `F` of the second. -/
def Below (E F : Matrix (Fin n) (Fin n) ℂ) : Prop := Ω.jointProb E (1 - F) = 0

/-- The least shared answer that is certain on the state `v`. -/
def IsLeastShared (v : Fin n → ℂ) (R : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Ω.Shared R ∧ star v ⬝ᵥ (R *ᵥ v) = 1 ∧
    ∀ P : Matrix (Fin n) (Fin n) ℂ, Ω.Shared P → star v ⬝ᵥ (P *ᵥ v) = 1 → (P - R).PosSemidef

/-- **The smallest unit is selected in the domain.** For every state the least shared answer that is
certain on it exists, and the rest of the test is the least shared answer of another state, with the
same weight. -/
def SelectsSmallestUnit : Prop :=
  ∀ v : Fin n → ℂ, star v ⬝ᵥ v = 1 →
    ∃ (R : Matrix (Fin n) (Fin n) ℂ) (v' : Fin n → ℂ), star v' ⬝ᵥ v' = 1 ∧
      Ω.IsLeastShared v R ∧ Ω.IsLeastShared v' (1 - R) ∧ (1 - R).trace = R.trace

/-! ## A finer answer is a statement about records -/

/-- On full support, for shared answers: `E` lies below `F` in the records exactly when `E F = E`. -/
theorem below_iff_mul_eq (hB : Ω.B.det ≠ 0) {E F : Matrix (Fin n) (Fin n) ℂ} (hE : Ω.Shared E)
    (hF : Ω.Shared F) : Ω.Below E F ↔ E * F = E := by
  have hEH : Eᴴ = E := hE.1.1.isHermitian
  have hFH : Fᴴ = F := hF.1.1.isHermitian
  constructor
  · intro h
    have k1 : E * Ω.B * (1 - F)ᵀ = 0 := Ω.mul_mul_transpose_eq_zero hE.1.1 hF.1.2 h
    rw [Shared.mul_transpose Ω hE, Matrix.mul_assoc] at k1
    have hU : IsUnit Ω.B.det := isUnit_iff_ne_zero.2 hB
    have k2 : Eᵀ * (1 - F)ᵀ = 0 := by
      calc Eᵀ * (1 - F)ᵀ = Ω.B⁻¹ * (Ω.B * (Eᵀ * (1 - F)ᵀ)) :=
            (Matrix.nonsing_inv_mul_cancel_left (A := Ω.B) (B := Eᵀ * (1 - F)ᵀ) hU).symm
        _ = 0 := by rw [k1, Matrix.mul_zero]
    have k3 : (1 - F) * E = 0 := by
      have e := congrArg Matrix.transpose k2
      rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
        Matrix.transpose_zero] at e
    rw [sub_mul, one_mul, sub_eq_zero] at k3
    have e := congrArg Matrix.conjTranspose k3
    rw [Matrix.conjTranspose_mul, hEH, hFH] at e
    exact e.symm
  · intro h
    have hFE : F * E = E := by
      have e := congrArg Matrix.conjTranspose h
      rwa [Matrix.conjTranspose_mul, hEH, hFH] at e
    have k : Eᵀ * (1 - F)ᵀ = 0 := by
      rw [← Matrix.transpose_mul, sub_mul, one_mul, hFE, sub_self, Matrix.transpose_zero]
    have h0 : Ω.Bᴴ * E * Ω.B * (1 - F)ᵀ = 0 := by
      rw [Matrix.mul_assoc Ω.Bᴴ E Ω.B, Shared.mul_transpose Ω hE, Matrix.mul_assoc,
        Matrix.mul_assoc, k, Matrix.mul_zero, Matrix.mul_zero]
    show (Ω.Bᴴ * E * Ω.B * (1 - F)ᵀ).trace.re = 0
    rw [h0, Matrix.trace_zero, Complex.zero_re]

/-- **A finer answer is a statement about records.** On full support, for shared answers: `E` lies below
`F` in the records exactly when `F - E` is positive. -/
theorem below_iff_posSemidef (hB : Ω.B.det ≠ 0) {E F : Matrix (Fin n) (Fin n) ℂ} (hE : Ω.Shared E)
    (hF : Ω.Shared F) : Ω.Below E F ↔ (F - E).PosSemidef := by
  have hEH : Eᴴ = E := hE.1.1.isHermitian
  have hFH : Fᴴ = F := hF.1.1.isHermitian
  have hEE : E * E = E := Shared.isProjector Ω hE hB
  have hFF : F * F = F := Shared.isProjector Ω hF hB
  rw [Ω.below_iff_mul_eq hB hE hF]
  constructor
  · intro h
    have hFE : F * E = E := by
      have e := congrArg Matrix.conjTranspose h
      rwa [Matrix.conjTranspose_mul, hEH, hFH] at e
    exact LinAlg.sub_proj_posSemidef hFH hFF hEH hEE hFE
  · intro h
    have hFE : F * E = E := LinAlg.mul_eq_of_sub_posSemidef hFH hFF hEH hE.1.1 h
    have e := congrArg Matrix.conjTranspose hFE
    rwa [Matrix.conjTranspose_mul, hEH, hFH] at e

/-- **An indivisible answer is a minimal element of the domain.** On full support an answer is
indivisible exactly when it is shared, not zero, and no shared answer lies below it in the records
except zero and itself. -/
theorem indivisible_iff_below (hB : Ω.B.det ≠ 0) (R : Matrix (Fin n) (Fin n) ℂ) :
    Ω.Indivisible R ↔ Ω.Shared R ∧ R ≠ 0 ∧ ∀ P, Ω.Shared P → Ω.Below P R → P = 0 ∨ P = R := by
  constructor
  · rintro ⟨hR, hR0, hmin⟩
    exact ⟨hR, hR0, fun P hP hPR => hmin P hP ((Ω.below_iff_posSemidef hB hP hR).1 hPR)⟩
  · rintro ⟨hR, hR0, hmin⟩
    exact ⟨hR, hR0, fun P hP hRP => hmin P hP ((Ω.below_iff_posSemidef hB hP hR).2 hRP)⟩

/-! ## The selection -/

/-- The least answer certain on a unit vector fixes it. -/
theorem IsLeastShared.mulVec_eq {v : Fin n → ℂ} {R : Matrix (Fin n) (Fin n) ℂ}
    (hv : star v ⬝ᵥ v = 1) (hR : Ω.IsLeastShared v R) : R *ᵥ v = v :=
  LinAlg.mulVec_eq_of_form_one hR.1.1.2 hv hR.2.1

/-- **The least shared answer certain on a state is unique.** -/
theorem IsLeastShared.unique {v : Fin n → ℂ} {R R' : Matrix (Fin n) (Fin n) ℂ}
    (hR : Ω.IsLeastShared v R) (hR' : Ω.IsLeastShared v R') : R = R' :=
  LinAlg.eq_of_posSemidef_sub (hR'.2.2 R hR.1 hR.2.1) (hR.2.2 R' hR'.1 hR'.2.1)

/-- With the smallest shared measurement, the projector on the plane of a state and its partner is the
least shared answer certain on that state. -/
theorem isLeastShared_planeProj (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    {v : Fin n → ℂ} (hv : star v ⬝ᵥ v = 1) :
    Ω.IsLeastShared v (vecMulVec v (star v) + vecMulVec (Ω.pairing v) (star (Ω.pairing v))) := by
  have hB := Ω.det_ne_zero_of_smallest hrec hmin
  have hT := Ω.transpose_eq_neg hrec hmin
  have hq : (1 / 4 : ℝ) ≠ 0 := by norm_num
  have hDv := Ω.marginal_quarter hrec hmin v
  rw [← Ω.planeProj_quarter v]
  refine ⟨Ω.planeProj_shared hT hv hq hDv, ?_, ?_⟩
  · rw [Ω.planeProj_x hT hv]
    exact hv
  · intro P hP hPv
    have hPH : Pᴴ = P := hP.1.1.isHermitian
    have hPP : P * P = P := Shared.isProjector Ω hP hB
    have hPx : P *ᵥ v = v := LinAlg.mulVec_eq_of_form_one hP.1.2 hv hPv
    exact LinAlg.sub_proj_posSemidef hPH hPP (Ω.planeProj_herm _ v)
      (Ω.planeProj_idem hT hv hq hDv) (Ω.planeProj_le _ hPH (Shared.mul_transpose Ω hP) hPx)

/-- **In the solution the least answer is the plane of the state and its partner.** -/
theorem isLeastShared_iff (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    {v : Fin n → ℂ} (hv : star v ⬝ᵥ v = 1) (R : Matrix (Fin n) (Fin n) ℂ) :
    Ω.IsLeastShared v R ↔
      R = vecMulVec v (star v) + vecMulVec (Ω.pairing v) (star (Ω.pairing v)) := by
  constructor
  · intro h
    exact IsLeastShared.unique Ω h (Ω.isLeastShared_planeProj hrec hmin hv)
  · rintro rfl
    exact Ω.isLeastShared_planeProj hrec hmin hv

/-- That least answer has the trace two. -/
theorem trace_leastShared (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    {v : Fin n → ℂ} (hv : star v ⬝ᵥ v = 1) :
    (vecMulVec v (star v) + vecMulVec (Ω.pairing v) (star (Ω.pairing v))).trace = 2 := by
  rw [← Ω.planeProj_quarter v]
  exact Ω.planeProj_trace (Ω.transpose_eq_neg hrec hmin) hv (by norm_num)
    (Ω.marginal_quarter hrec hmin v)

/-- That least answer is indivisible. -/
theorem indivisible_leastShared (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    {v : Fin n → ℂ} (hv : star v ⬝ᵥ v = 1) :
    Ω.Indivisible (vecMulVec v (star v) + vecMulVec (Ω.pairing v) (star (Ω.pairing v))) :=
  (Ω.indivisible_iff hrec hmin _).2 ⟨v, hv, rfl⟩

/-- **In the solution the selection is there.** For a reciprocal pair with the smallest shared
measurement the least shared answer of every state exists, and the rest of its test is the least shared
answer of another state, with the same weight. -/
theorem selectsSmallestUnit_of_smallest (hrec : Ω.Reciprocal)
    (hmin : Ω.SmallestSharedMeasurement) : Ω.SelectsSmallestUnit := by
  intro v hv
  have hB := Ω.det_ne_zero_of_smallest hrec hmin
  have hT := Ω.transpose_eq_neg hrec hmin
  have hq : (1 / 4 : ℝ) ≠ 0 := by norm_num
  obtain ⟨R, hR, hR1, hRv⟩ := hmin v hv
  have hRvv : R *ᵥ v = v := LinAlg.mulVec_eq_of_form_one hR.1.1.2 hv hRv
  have hRP : R = vecMulVec v (star v) + vecMulVec (Ω.pairing v) (star (Ω.pairing v)) := by
    rw [Ω.indivisible_eq_planeProj hB hT hR hv hq (Ω.marginal_quarter hrec hmin v) hRvv,
      Ω.planeProj_quarter]
  obtain ⟨u, hu, hRu⟩ := (Ω.indivisible_iff hrec hmin (1 - R)).1 hR1
  refine ⟨R, u, hu, ?_, ?_, ?_⟩
  · rw [hRP]
    exact Ω.isLeastShared_planeProj hrec hmin hv
  · rw [hRu]
    exact Ω.isLeastShared_planeProj hrec hmin hu
  · rw [hRu, hRP, Ω.trace_leastShared hrec hmin hu, Ω.trace_leastShared hrec hmin hv]

/-- The selection gives every state a least shared answer with half the trace of the identity. -/
theorem exists_least_half (hsel : Ω.SelectsSmallestUnit) {x : Fin n → ℂ} (hx : star x ⬝ᵥ x = 1) :
    ∃ R : Matrix (Fin n) (Fin n) ℂ, Ω.IsLeastShared x R ∧ 2 * R.trace = n := by
  obtain ⟨R, _v', -, hR, -, htr⟩ := hsel x hx
  exact ⟨R, hR, LinAlg.two_mul_trace_of_rest htr⟩

/-- **The selection forces full support.** If a state `v` were not reached by the coefficients, its own
projector would be a shared answer, hence its least answer, of trace one: so `n = 2`; then the least
answer of every state would be its own projector, and the pairing of a state with a component along `v`
contradicts it. -/
theorem det_ne_zero_of_selects (hrec : Ω.Reciprocal) (hsel : Ω.SelectsSmallestUnit) :
    Ω.B.det ≠ 0 := by
  intro hdet
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2
    (show Ω.Bᴴ.det = 0 by rw [Matrix.det_conjTranspose, hdet, star_zero])
  obtain ⟨c0, -, hc0u⟩ := Problem.OneSpace.exists_unit_smul w hw0
  obtain ⟨v, hvu, hBv⟩ : ∃ v : Fin n → ℂ, star v ⬝ᵥ v = 1 ∧ Ω.Bᴴ *ᵥ v = 0 :=
    ⟨(c0 : ℂ) • w, hc0u, by rw [Matrix.mulVec_smul, hw, smul_zero]⟩
  have hvB0 : star v ᵥ* Ω.B = 0 := by
    have e : star (Ω.Bᴴ *ᵥ v) = star v ᵥ* Ω.B := by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [← e, hBv, star_zero]
  have hvB : ∀ u : Fin n → ℂ, star v ⬝ᵥ (Ω.B *ᵥ u) = 0 := fun u => by
    rw [Matrix.dotProduct_mulVec, hvB0, zero_dotProduct]
  have hBv' : Ω.B *ᵥ star v = 0 := by
    have hBTv : Ω.Bᵀ *ᵥ star v = 0 := by
      have e : star (Ω.Bᴴ *ᵥ v) = Ω.Bᵀ *ᵥ star v := by
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.mulVec_transpose]
      rw [← e, hBv, star_zero]
    rcases Ω.transpose_eq_or_neg hrec with hT | hT
    · rw [hT] at hBTv
      exact hBTv
    · rw [hT, Matrix.neg_mulVec, neg_eq_zero] at hBTv
      exact hBTv
  -- the projector on `v` is a shared answer certain on `v`
  have hPH : (vecMulVec v (star v))ᴴ = vecMulVec v (star v) := by
    rw [Matrix.conjTranspose_vecMulVec, star_star]
  have hPP : vecMulVec v (star v) * vecMulVec v (star v) = vecMulVec v (star v) := by
    rw [Matrix.vecMulVec_mul_vecMulVec, hvu, one_smul]
  have hPB : vecMulVec v (star v) * Ω.B = Ω.B * (vecMulVec v (star v))ᵀ := by
    rw [Matrix.vecMulVec_mul, hvB0, Matrix.transpose_vecMulVec, Matrix.mul_vecMulVec, hBv',
      Matrix.vecMulVec_zero, Matrix.zero_vecMulVec]
  have hPsh : Ω.Shared (vecMulVec v (star v)) := Ω.shared_of_proj hPH hPP hPB
  have hPv : star v ⬝ᵥ (vecMulVec v (star v) *ᵥ v) = 1 := by
    rw [LinAlg.vecMulVec_mulVec, hvu, one_smul]
    exact hvu
  -- so the least answer of `v` is its projector, of trace one, and `n = 2`
  obtain ⟨R, _v', -, hR, -, htr⟩ := hsel v hvu
  have hRv : R *ᵥ v = v := LinAlg.mulVec_eq_of_form_one hR.1.1.2 hvu hR.2.1
  have hRP : R = vecMulVec v (star v) :=
    LinAlg.eq_of_posSemidef_sub (LinAlg.sub_vecMulVec_posSemidef hR.1.1.1 hvu hRv)
      (hR.2.2 _ hPsh hPv)
  have hn : (n : ℂ) = 2 := by
    have e := LinAlg.two_mul_trace_of_rest htr
    rw [hRP, Matrix.trace_vecMulVec, dotProduct_comm, hvu] at e
    linear_combination -e
  -- then the projector on every state is a shared answer
  have hall : ∀ x : Fin n → ℂ, star x ⬝ᵥ x = 1 → Ω.Shared (vecMulVec x (star x)) := by
    intro x hx
    obtain ⟨Rx, hRx, htrx⟩ := Ω.exists_least_half hsel hx
    have hRxv : Rx *ᵥ x = x := LinAlg.mulVec_eq_of_form_one hRx.1.1.2 hx hRx.2.1
    have hsub := LinAlg.sub_vecMulVec_posSemidef hRx.1.1.1 hx hRxv
    have ht0 : (Rx - vecMulVec x (star x)).trace = 0 := by
      rw [Matrix.trace_sub, Matrix.trace_vecMulVec, dotProduct_comm, hx]
      rw [hn] at htrx
      linear_combination htrx / 2
    have hEq : Rx = vecMulVec x (star x) := sub_eq_zero.1 (hsub.trace_eq_zero_iff.1 ht0)
    rw [← hEq]
    exact hRx.1
  -- a state `x` with `v† x ≠ 0` and `B x̄ ≠ 0`
  have hB0 : Ω.B ≠ 0 := by
    intro h0
    have h1 := Ω.normalized
    rw [h0, Matrix.zero_mul, Matrix.trace_zero] at h1
    exact zero_ne_one h1
  obtain ⟨z, hz⟩ : ∃ z : Fin n → ℂ, Ω.B *ᵥ z ≠ 0 := by
    by_contra hcon
    exact hB0 (Matrix.ext_iff_mulVec.2 fun w => by
      rw [Matrix.zero_mulVec]
      by_contra hw
      exact hcon ⟨w, hw⟩)
  obtain ⟨y, hvy, hBy⟩ : ∃ y : Fin n → ℂ, star v ⬝ᵥ y = 1 ∧ Ω.B *ᵥ star y = Ω.B *ᵥ z := by
    refine ⟨star z + (1 - star v ⬝ᵥ star z) • v, ?_, ?_⟩
    · rw [dotProduct_add, dotProduct_smul, hvu, smul_eq_mul, mul_one]
      ring
    · rw [star_add, star_star, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul, hBv', smul_zero,
        add_zero]
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, dotProduct_zero] at hvy
    exact zero_ne_one hvy
  obtain ⟨c, hc, hcu⟩ := Problem.OneSpace.exists_unit_smul y hy0
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  obtain ⟨x, hxu, hvx, hBx⟩ : ∃ x : Fin n → ℂ, star x ⬝ᵥ x = 1 ∧ star v ⬝ᵥ x = (c : ℂ) ∧
      Ω.B *ᵥ star x = (c : ℂ) • (Ω.B *ᵥ z) := by
    refine ⟨(c : ℂ) • y, hcu, ?_, ?_⟩
    · rw [dotProduct_smul, hvy, smul_eq_mul, mul_one]
    · rw [LinAlg.star_real_smul, Matrix.mulVec_smul, hBy]
  -- its projector is shared, so `B x̄ = μ x` with `μ = x† B x̄`; and `v† B = 0` forces `μ = 0`
  have hxB := Shared.mul_transpose Ω (hall x hxu)
  have hxx : x ⬝ᵥ star x = 1 := by
    rw [dotProduct_comm]
    exact hxu
  have key : (star x ⬝ᵥ (Ω.B *ᵥ star x)) • x = Ω.B *ᵥ star x := by
    have e : (vecMulVec x (star x) * Ω.B) *ᵥ star x = (Ω.B * (vecMulVec x (star x))ᵀ) *ᵥ star x := by
      rw [hxB]
    rw [← Matrix.mulVec_mulVec, LinAlg.vecMulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.transpose_vecMulVec, LinAlg.vecMulVec_mulVec, hxx, one_smul] at e
    exact e
  have hμ : star x ⬝ᵥ (Ω.B *ᵥ star x) = 0 := by
    have e : star v ⬝ᵥ ((star x ⬝ᵥ (Ω.B *ᵥ star x)) • x) = star v ⬝ᵥ (Ω.B *ᵥ star x) := by
      rw [key]
    rw [dotProduct_smul, hvx, hvB, smul_eq_mul] at e
    exact (mul_eq_zero.1 e).resolve_right hc0
  rw [hμ, zero_smul, hBx] at key
  exact hz ((smul_eq_zero.1 key.symm).resolve_left hc0)

/-- **The least answer of the selection is indivisible.** On full support, if every state has a least
shared answer with half the trace of the identity, a least answer with half the trace is indivisible: a
shared answer below it either misses the state (then it is zero), or contains it (then it is the least
answer itself), or splits the state into two parts whose least answers would need the whole trace. -/
theorem indivisible_of_isLeastShared (hB : Ω.B.det ≠ 0)
    (hhalf : ∀ x : Fin n → ℂ, star x ⬝ᵥ x = 1 →
      ∃ R : Matrix (Fin n) (Fin n) ℂ, Ω.IsLeastShared x R ∧ 2 * R.trace = n)
    {v : Fin n → ℂ} (hv : star v ⬝ᵥ v = 1) {R : Matrix (Fin n) (Fin n) ℂ}
    (hR : Ω.IsLeastShared v R) (htr : 2 * R.trace = n) : Ω.Indivisible R := by
  have hRH : Rᴴ = R := hR.1.1.1.isHermitian
  have hRR : R * R = R := Shared.isProjector Ω hR.1 hB
  have hRB : R * Ω.B = Ω.B * Rᵀ := Shared.mul_transpose Ω hR.1
  have hRv : R *ᵥ v = v := LinAlg.mulVec_eq_of_form_one hR.1.1.2 hv hR.2.1
  refine ⟨hR.1, ?_, ?_⟩
  · intro h0
    rw [h0, Matrix.zero_mulVec] at hRv
    rw [← hRv, dotProduct_zero] at hv
    exact zero_ne_one hv
  intro Q hQ hRQ
  have hQH : Qᴴ = Q := hQ.1.1.isHermitian
  have hQQ : Q * Q = Q := Shared.isProjector Ω hQ hB
  have hQB : Q * Ω.B = Ω.B * Qᵀ := Shared.mul_transpose Ω hQ
  have hle : R * Q = Q := LinAlg.mul_eq_of_sub_posSemidef hRH hRR hQH hQ.1.1 hRQ
  have hle' : Q * R = Q := by
    have e := congrArg Matrix.conjTranspose hle
    rwa [Matrix.conjTranspose_mul, hRH, hQH] at e
  -- the rest `R - Q` is a shared answer
  have hDH : (R - Q)ᴴ = R - Q := by rw [Matrix.conjTranspose_sub, hRH, hQH]
  have hDD : (R - Q) * (R - Q) = R - Q := by
    rw [sub_mul, mul_sub, mul_sub, hRR, hle, hle', hQQ, sub_self, sub_zero]
  have hDB : (R - Q) * Ω.B = Ω.B * (R - Q)ᵀ := by
    rw [sub_mul, hRB, hQB, Matrix.transpose_sub, mul_sub]
  have hDsh : Ω.Shared (R - Q) := Ω.shared_of_proj hDH hDD hDB
  by_cases hQv : Q *ᵥ v = 0
  · -- `R - Q` is certain on `v`, so it lies above `R`: `Q = 0`
    left
    have hDv : star v ⬝ᵥ ((R - Q) *ᵥ v) = 1 := by
      rw [Matrix.sub_mulVec, hRv, hQv, sub_zero]
      exact hv
    have h1 : (R - Q - R).PosSemidef := hR.2.2 _ hDsh hDv
    have e : R - Q - R = -Q := by abel
    rw [e] at h1
    exact LinAlg.eq_of_posSemidef_sub (by rw [sub_zero]; exact hQ.1.1) (by rw [zero_sub]; exact h1)
  by_cases hDv0 : (R - Q) *ᵥ v = 0
  · -- `Q` is certain on `v`, so it lies above `R`: `Q = R`
    right
    have hQv' : Q *ᵥ v = v := by
      rw [Matrix.sub_mulVec, hRv, sub_eq_zero] at hDv0
      exact hDv0.symm
    have hQc : star v ⬝ᵥ (Q *ᵥ v) = 1 := by
      rw [hQv']
      exact hv
    exact LinAlg.eq_of_posSemidef_sub (hR.2.2 _ hQ hQc) hRQ
  -- both parts of `v` are nonzero: their least answers lie in `Q` and in `R - Q`
  exfalso
  obtain ⟨c1, -, hu1⟩ := Problem.OneSpace.exists_unit_smul _ hQv
  obtain ⟨c2, -, hu2⟩ := Problem.OneSpace.exists_unit_smul _ hDv0
  have hQ1 : star ((c1 : ℂ) • (Q *ᵥ v)) ⬝ᵥ (Q *ᵥ ((c1 : ℂ) • (Q *ᵥ v))) = 1 := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hQQ]
    exact hu1
  have hD2 : star ((c2 : ℂ) • ((R - Q) *ᵥ v)) ⬝ᵥ
      ((R - Q) *ᵥ ((c2 : ℂ) • ((R - Q) *ᵥ v))) = 1 := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hDD]
    exact hu2
  obtain ⟨R1, hR1, htr1⟩ := hhalf ((c1 : ℂ) • (Q *ᵥ v)) hu1
  obtain ⟨R2, hR2, htr2⟩ := hhalf ((c2 : ℂ) • ((R - Q) *ᵥ v)) hu2
  have t1 := (hR1.2.2 _ hQ hQ1).trace_nonneg
  have t2 := (hR2.2.2 _ hDsh hD2).trace_nonneg
  rw [Matrix.trace_sub] at t1
  rw [Matrix.trace_sub, Matrix.trace_sub] at t2
  have hsum := add_nonneg t1 t2
  have e : -(n : ℂ) = (Q.trace - R1.trace + (R.trace - Q.trace - R2.trace)) +
      (Q.trace - R1.trace + (R.trace - Q.trace - R2.trace)) := by
    linear_combination -htr + htr1 + htr2
  have t5 : (0 : ℂ) ≤ -(n : ℂ) := by
    rw [e]
    exact add_nonneg hsum hsum
  have h5 := (Complex.le_def.1 t5).1
  rw [Complex.zero_re] at h5
  have h6 : (-(n : ℂ)).re = -(n : ℝ) := by simp
  have h7 : (0 : ℝ) < n := by exact_mod_cast Ω.pos_n
  linarith

/-- For a reciprocal pair the selection gives the smallest shared measurement. -/
theorem smallest_of_selects (hrec : Ω.Reciprocal) (hsel : Ω.SelectsSmallestUnit) :
    Ω.SmallestSharedMeasurement := by
  have hB := Ω.det_ne_zero_of_selects hrec hsel
  have hhalf : ∀ x : Fin n → ℂ, star x ⬝ᵥ x = 1 →
      ∃ R : Matrix (Fin n) (Fin n) ℂ, Ω.IsLeastShared x R ∧ 2 * R.trace = n :=
    fun x hx => Ω.exists_least_half hsel hx
  intro v hv
  obtain ⟨R, v', hv', hR, hR1, htr⟩ := hsel v hv
  have h2 : 2 * R.trace = n := LinAlg.two_mul_trace_of_rest htr
  have h2' : 2 * (1 - R).trace = n := by
    rw [htr]
    exact h2
  exact ⟨R, Ω.indivisible_of_isLeastShared hB hhalf hv hR h2,
    Ω.indivisible_of_isLeastShared hB hhalf hv' hR1 h2', hR.2.1⟩

/-- **The condition of the library is the selection.** For a reciprocal pair the smallest shared
measurement holds exactly when the smallest unit is selected in the domain. -/
theorem smallest_iff_selects (hrec : Ω.Reciprocal) :
    Ω.SmallestSharedMeasurement ↔ Ω.SelectsSmallestUnit :=
  ⟨Ω.selectsSmallestUnit_of_smallest hrec, Ω.smallest_of_selects hrec⟩

/-- **Four amplitudes from the selection.** A reciprocal pair in which the smallest unit is selected has
`n = 4`, each system alone in the uniform state, and an antisymmetric matrix of coefficients. -/
theorem four_amplitudes_of_selects (hrec : Ω.Reciprocal) (hsel : Ω.SelectsSmallestUnit) :
    n = 4 ∧ Ω.B * Ω.Bᴴ = (1 / 4 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ∧ Ω.Bᵀ = -Ω.B :=
  Ω.four_amplitudes hrec ((Ω.smallest_iff_selects hrec).2 hsel)

/-! ## The sign of the pairing from the second assumption alone -/

/-- **The sign of the pairing.** If the probability that the two systems are found in the same state does
not depend on the state, the coefficients are antisymmetric (at least two amplitudes). That probability is
`|v† B v̄|²`, the squared modulus of a quadratic form in `v̄`; such a form has a zero on a unit vector, so
it vanishes on every state, and a quadratic form that vanishes identically has an antisymmetric matrix. -/
theorem transpose_eq_neg_of_sameState (hn : 2 ≤ n)
    (h : ∀ v w : Fin n → ℂ, star v ⬝ᵥ v = 1 → star w ⬝ᵥ w = 1 →
      Ω.jointProb (vecMulVec v (star v)) (vecMulVec v (star v)) =
      Ω.jointProb (vecMulVec w (star w)) (vecMulVec w (star w))) : Ω.Bᵀ = -Ω.B := by
  obtain ⟨u, hu, hu0⟩ := Problem.OneSpace.exists_unit_quad_zero hn Ω.B
  have hsu : star (star u) ⬝ᵥ star u = 1 := by
    rw [star_star, dotProduct_comm]
    exact hu
  have h0 : ∀ v : Fin n → ℂ, star v ⬝ᵥ v = 1 → star v ⬝ᵥ (Ω.B *ᵥ star v) = 0 := by
    intro v hv
    have e := h v (star u) hv hsu
    rw [Ω.jointProb_rays, Ω.jointProb_rays, star_star, hu0, Complex.normSq_zero] at e
    exact Complex.normSq_eq_zero.1 e
  have hall : ∀ w : Fin n → ℂ, w ⬝ᵥ (Ω.B *ᵥ w) = 0 := by
    intro w
    by_cases hw : w = 0
    · rw [hw, Matrix.mulVec_zero, dotProduct_zero]
    have hsw : star w ≠ 0 := fun h1 => hw (star_eq_zero.1 h1)
    obtain ⟨c, hc, hcu⟩ := Problem.OneSpace.exists_unit_smul (star w) hsw
    have e := h0 _ hcu
    rw [LinAlg.star_real_smul, star_star, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_smul] at e
    have hc0 : (c : ℂ) * (c : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') (Complex.ofReal_ne_zero.2 hc.ne')
    exact (smul_eq_zero.1 e).resolve_left hc0
  exact (Problem.OneSpace.quad_eq_zero_iff Ω.B).1 hall

/-- The pair with one amplitude: `B = 1`. -/
noncomputable def oneAmplitude : PairState 1 where
  B := 1
  normalized := by
    rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin, Nat.cast_one]

theorem oneAmplitude_B : oneAmplitude.B = 1 :=
  rfl

/-- **With one amplitude it fails.** The probability that the two systems are found in the same state is
one for every state, and the matrix of coefficients is not antisymmetric. -/
theorem sameState_one_amplitude :
    (∀ v w : Fin 1 → ℂ, star v ⬝ᵥ v = 1 → star w ⬝ᵥ w = 1 →
      oneAmplitude.jointProb (vecMulVec v (star v)) (vecMulVec v (star v)) =
      oneAmplitude.jointProb (vecMulVec w (star w)) (vecMulVec w (star w))) ∧
      oneAmplitude.Bᵀ ≠ -oneAmplitude.B := by
  have key : ∀ v : Fin 1 → ℂ, star v ⬝ᵥ v = 1 →
      oneAmplitude.jointProb (vecMulVec v (star v)) (vecMulVec v (star v)) = 1 := by
    intro v hv
    rw [oneAmplitude.jointProb_rays, oneAmplitude_B, Matrix.one_mulVec]
    have e1 : star v ⬝ᵥ star v = star (v 0) * star (v 0) := by
      simp only [dotProduct, Fin.sum_univ_one, Pi.star_apply]
    have e2 : star v ⬝ᵥ v = star (v 0) * v 0 := by
      simp only [dotProduct, Fin.sum_univ_one, Pi.star_apply]
    have hn1 : Complex.normSq (v 0) = 1 := by
      have e3 : ((Complex.normSq (v 0) : ℝ) : ℂ) = 1 := by
        rw [Complex.normSq_eq_conj_mul_self]
        exact e2.symm.trans hv
      exact_mod_cast e3
    rw [e1, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj, hn1, mul_one]
  refine ⟨fun v w hv hw => by rw [key v hv, key w hw], fun h => ?_⟩
  rw [oneAmplitude_B, Matrix.transpose_one] at h
  have e := congrFun (congrFun h 0) 0
  rw [Matrix.neg_apply, Matrix.one_apply_eq] at e
  norm_num at e

end PairState

end ClosedDescription
