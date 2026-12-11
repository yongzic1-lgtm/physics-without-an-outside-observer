import Mathlib
import ClosedDescription.Assumptions.Assumptions
import ClosedDescription.Assumptions.TwoAssumptions
import ClosedDescription.Unit.Pairing
import ClosedDescription.Unit.SharedMeasurement
import ClosedDescription.Unit.SmallestUnit
import ClosedDescription.Turns.Step
import ClosedDescription.Unit.SharedRecords
import ClosedDescription.Assumptions.ExchangeOfParts
import ClosedDescription.Ends.Reference

/-!
# The closed domain: the measurements are elements

A description returns the probability `p_b(C[x])` of the outcome `b` of a measurement `C` on each of its
elements `x`. A1: `x = y` exactly when `p_b(C[x]) = p_b(C[y])` for all `C` and `b`. A2:
`p_{gb}((gC)[gx]) = p_b(C[x])` for all `g`, where `g` changes the detector, with its measurements and
outcomes, to another system of the same kind. In a description with nothing outside it the measurements and
their outcomes are themselves elements of the domain.

* **The closure is a theorem of the two assumptions.** A table `p x y` (the element `y`, as the detector,
  registers the element `x`) is a kind of thing on the pairs (`Kind.roles`); the system in place of its
  detector is one change of it (`Kind.rolesChange`), and the constraint for it is the symmetry of the table
  (`Kind.rolesChange_A2_iff`). Under it the elements up to indistinguishability form a closed table on which
  the constraint holds again (`Kind.closedTable_of_rolesChange`); the first assumption alone does not give
  this (`Kind.exists_table_not_closed`).
* **Every kind is one side of a closed table.** Its elements and its measurements side by side, with the
  probability between an element and a measurement in either order (`Kind.table`), form a symmetric table
  (`Kind.table_symm`). In it two elements are one exactly when they are one in the kind, two measurements
  exactly when no element tells them apart, an element and a measurement only when both respond to nothing
  (`Kind.table_indistinguishable_inl`, `_inr`, `_inl_inr`); its classes form a closed table in which the
  elements keep their identity (`Kind.exists_closedTable_table`).
* **The pair.** On the answers of the two systems (the effects) the constraint for the exchange of the roles
  is reciprocity (`PairState.rolesChange_A2_iff_reciprocal`); the first assumption on the answers of either
  system holds exactly when the coefficients are invertible (`PairState.asSystem_A1_iff`,
  `PairState.asDetector_A1_iff`, `PairState.isClosedTable_iff`), so the selection of the smallest unit
  closes the table (`PairState.isClosedTable_of_selects`). The constraint for the exchange of the two
  systems and the selection give the four amplitudes and nothing else is needed
  (`PairState.four_amplitudes_of_A2_selection`, `PairState.reciprocal_smallest_of_A2_selection`).
* **Parts of one kind.** A renaming of a record renames the parts in it (`Parts.supp_act`). Then 'the same
  alone' is an equivalence, the kind of a part (`Description.aloneSetoid`); the renamings that keep the
  kinds form a group (`Description.sameKind`) acting on the histories and their continuations
  (`Description.kindChanges`), and for a finite sort the second assumption for the parts is the constraint
  for all of them (`Description.A2For_iff_forall_perm`, `Description.A2For_iff_kindChanges`): the
  `for all g` of A2, with `g` the changes that carry every part to a part of its own kind.
* **Three joins.** The observable of a direction is one formula (`lineSum_eq_obs`); the two ways of saying
  that no renaming changes it are one (`Step.unchangedOn_iff_unchanged`); the exchanges of the walk are the
  family of changes whose constraint holds on the arrivals, and no other renaming satisfies it
  (`Reference.walkChanges_A2`, `Reference.isWalkExchange_of_keeps`), and the reference of a turn is what
  the changes that keep its point and those that keep its line make of it (`Reference.reference_eq_reach`).

Thing: a description with nothing outside it: its measurements are among its elements.
Unknown: when the elements with their measurements are one domain; which renamings of the parts the second assumption asks.
Uses: `Kind`, `Kind.Indistinguishable`, `Kind.Physical`, `Kind.toPhysical`, `Kind.toPhysical_eq_iff`, `Description`, `Description.states` (the first module); `Kind.A1`, `Kind.Changes`, `Kind.Changes.A2`, `Kind.Changes.reach`, `Kind.toPhysical_surjective`, `Description.swapChanges`, `PairState.reciprocal_of_swapChanges_A2` (`TwoAssumptions`); `Kind.asSystem`, `Kind.asDetector`, `Kind.IsClosedTable`, `Kind.closedTable_of_symm`, `PairState.SelectsSmallestUnit`, `PairState.det_ne_zero_of_selects`, `PairState.smallest_of_selects`, `PairState.four_amplitudes_of_selects` (`SmallestUnit`); `PairState`, `Participant`, `IsEffect`, `PairState.jointProb`, `PairState.Reciprocal`, `PairState.description`, `isEffect_of_proj`, `isEffect_vecMulVec`, `LinAlg.trace_mul_vecMulVec`, `PairState.eq_zero_of_re_form`, `transpose_conjTranspose_swap` (`Pairing`); `PairState.SmallestSharedMeasurement` (`SharedMeasurement`); `Parts` with its field `Parts.supp_act`, `Description.AloneIndistinguishable`, `Description.A2For`, `Parts.act_nil`, `Parts.act_swap_swap` (`ExchangeOfParts`); `Step.obs`, `Step.UnchangedOn` (`Step`); `IsFrame`; `lineSum`, `Unchanged`, `comp_eq_iff_lineSum` (`SharedRecords`); `Reference.arrivals`, `IsWalkExchange`, `walkExchanges`, `walkExchange`, `isWalkExchange_of_exchange`, `atPoint`, `alongLine`, `orbit_atPoint`, `orbit_alongLine`, `reference`, `reference_eq` (`Reference`); `RestEnergy.Turn`, `Turn.target`; `Problem.Graph.Flag`; `Problem.OneSpace.exists_unit_smul`; Mathlib (matrices and their inverse, permutations and their support, finite sets).
Gives: `Kind.roles`, `Kind.rolesChange`, `Kind.table`; `Kind.rolesChange_A2_iff` (1); `Kind.closedTable_of_rolesChange` (2); `Kind.table_symm`, `Kind.rolesChange_table_A2` (3); `Kind.table_indistinguishable_inl`, `Kind.table_indistinguishable_inr`, `Kind.table_indistinguishable_inl_inr` (4); `Kind.exists_closedTable_table` (5); `PairState.Answer`, `PairState.answerTable`; `PairState.rolesChange_A2_iff_reciprocal` (6); `PairState.asSystem_A1_iff`, `PairState.asDetector_A1_iff`, `PairState.isClosedTable_iff` (7); `PairState.isClosedTable_of_selects` (8); `PairState.four_amplitudes_of_A2_selection`, `PairState.reciprocal_smallest_of_A2_selection` (9); `Description.aloneIndistinguishable_refl`, `Description.aloneIndistinguishable_symm`, `Description.aloneIndistinguishable_trans`, `Description.aloneSetoid` (10); `Description.A2For_iff_forall_perm` (11); `Description.sameKind`, `Description.kindChanges`, `Description.A2For_iff_kindChanges` (12); `lineSum_eq_obs` (13); `Step.unchangedOn_iff_unchanged` (14); `Reference.walkChanges`, `Reference.walkChanges_A2`, `Reference.isWalkExchange_of_keeps` (15); `Reference.walkChangesKeeping`, `Reference.walkChangesKeeping_A2`, `Reference.reference_eq_reach` (16).
-/

namespace ClosedDescription

universe u v w

open Matrix
open scoped ComplexOrder

/-! ## The measurements are elements -/

/-- The ordered pairs (an element as the system, an element as its detector) as a kind of thing, with the
one result that the table gives. -/
def Kind.roles {X : Type u} (p : X → X → ℝ) : Kind (X × X) := ⟨Unit, fun _ xy => p xy.1 xy.2⟩

/-- The change of the detector 'the system in place of its detector': the two roles exchanged. -/
def Kind.rolesChange {X : Type u} (p : X → X → ℝ) : (Kind.roles p).Changes Unit where
  onThings _ := Equiv.prodComm X X
  onContexts _ := Equiv.refl _

/-- A kind of thing with its measurements as elements: the elements and the measurements side by side;
between an element and a measurement the probability of the kind, in either order; nothing else. -/
def Kind.table {X : Type u} (K : Kind.{u, v} X) : X ⊕ K.Context → X ⊕ K.Context → ℝ
  | Sum.inl x, Sum.inr c => K.prob c x
  | Sum.inr c, Sum.inl x => K.prob c x
  | _, _ => 0

namespace Kind

variable {X : Type u}

/-- **The constraint for the system in place of its detector is the symmetry of the table.** -/
theorem rolesChange_A2_iff (p : X → X → ℝ) : (Kind.rolesChange p).A2 ↔ ∀ x y, p x y = p y x := by
  constructor
  · intro h x y
    have e : p y x = p x y := h () () (x, y)
    exact e.symm
  · intro h g c xy
    show p xy.2 xy.1 = p xy.1 xy.2
    exact h xy.2 xy.1

/-- **The closure from the two assumptions.** When the constraint for the system in place of its detector
holds, the table that `p` induces on its elements up to indistinguishability is well defined, closed, and
satisfies the constraint again. The first assumption alone does not give this: for the table on two
elements in which every detector registers the one element and never the other, no identification of the
elements gives a closed table (`Kind.exists_table_not_closed`). -/
theorem closedTable_of_rolesChange (p : X → X → ℝ) (h : (Kind.rolesChange p).A2) :
    ∃ q : (Kind.asSystem p).Physical → (Kind.asSystem p).Physical → ℝ,
      (∀ x y, q ((Kind.asSystem p).toPhysical x) ((Kind.asSystem p).toPhysical y) = p x y) ∧
        Kind.IsClosedTable q ∧ (Kind.rolesChange q).A2 := by
  have hp := (rolesChange_A2_iff p).1 h
  obtain ⟨q, hq, hc⟩ := Kind.closedTable_of_symm p hp
  refine ⟨q, hq, hc, (rolesChange_A2_iff q).2 fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := (Kind.asSystem p).toPhysical_surjective a
  obtain ⟨y, rfl⟩ := (Kind.asSystem p).toPhysical_surjective b
  rw [hq, hq]
  exact hp x y

/-- **The table of a kind is symmetric**: between an element and a measurement it has the same value in
either order. -/
theorem table_symm (K : Kind.{u, v} X) (a b : X ⊕ K.Context) : K.table a b = K.table b a := by
  cases a <;> cases b <;> rfl

/-- Hence the constraint for the system in place of its detector holds on the table of every kind. -/
theorem rolesChange_table_A2 (K : Kind.{u, v} X) : (Kind.rolesChange K.table).A2 :=
  (rolesChange_A2_iff K.table).2 (table_symm K)

/-- **Two elements are one in the table exactly when they are one in the kind.** -/
theorem table_indistinguishable_inl (K : Kind.{u, v} X) (x y : X) :
    (Kind.asSystem K.table).Indistinguishable (Sum.inl x) (Sum.inl y) ↔ K.Indistinguishable x y := by
  constructor
  · intro h c
    exact h (Sum.inr c)
  · intro h z
    rcases z with w | d
    · rfl
    · exact h d

/-- **Two measurements that no element tells apart are one element of the domain.** -/
theorem table_indistinguishable_inr (K : Kind.{u, v} X) (c d : K.Context) :
    (Kind.asSystem K.table).Indistinguishable (Sum.inr c) (Sum.inr d) ↔
      ∀ x, K.prob c x = K.prob d x := by
  constructor
  · intro h x
    exact h (Sum.inl x)
  · intro h z
    rcases z with w | e
    · exact h w
    · rfl

/-- **An element and a measurement are one only when both respond to nothing.** -/
theorem table_indistinguishable_inl_inr (K : Kind.{u, v} X) (x : X) (c : K.Context) :
    (Kind.asSystem K.table).Indistinguishable (Sum.inl x) (Sum.inr c) ↔
      (∀ d, K.prob d x = 0) ∧ (∀ y, K.prob c y = 0) := by
  constructor
  · intro h
    exact ⟨fun d => h (Sum.inr d), fun y => (h (Sum.inl y)).symm⟩
  · rintro ⟨h1, h2⟩ z
    rcases z with y | d
    · exact (h2 y).symm
    · exact h1 d

/-- **Every kind is one side of a closed table.** Its elements with its measurements, up to
indistinguishability, form a closed table that agrees with the table of the kind on representatives and on
which the constraint for the system in place of its detector holds; in it the elements of the kind keep
their identity. -/
theorem exists_closedTable_table (K : Kind.{u, v} X) :
    ∃ q : (Kind.asSystem K.table).Physical → (Kind.asSystem K.table).Physical → ℝ,
      (∀ a b, q ((Kind.asSystem K.table).toPhysical a) ((Kind.asSystem K.table).toPhysical b) =
        K.table a b) ∧
      Kind.IsClosedTable q ∧ (Kind.rolesChange q).A2 ∧
      ∀ x y : X, (Kind.asSystem K.table).toPhysical (Sum.inl x) =
          (Kind.asSystem K.table).toPhysical (Sum.inl y) ↔ K.Indistinguishable x y := by
  obtain ⟨q, hq, hc, hA⟩ := closedTable_of_rolesChange K.table (rolesChange_table_A2 K)
  exact ⟨q, hq, hc, hA, fun x y =>
    ((Kind.asSystem K.table).toPhysical_eq_iff _ _).trans (table_indistinguishable_inl K x y)⟩

end Kind

/-! ## The pair -/

/-- The answers of a system: the effects. -/
abbrev PairState.Answer (n : ℕ) : Type := {E : Matrix (Fin n) (Fin n) ℂ // IsEffect E}

/-- The table of a pair: the probability that the first system gives the answer `E` and the second `F`. -/
noncomputable def PairState.answerTable {n : ℕ} (Ω : PairState n) :
    PairState.Answer n → PairState.Answer n → ℝ := fun E F => Ω.jointProb E.1 F.1

namespace PairState

/-- The zero answer. -/
theorem isEffect_zero {n : ℕ} : IsEffect (0 : Matrix (Fin n) (Fin n) ℂ) :=
  isEffect_of_proj Matrix.conjTranspose_zero (zero_mul _)

variable {n : ℕ} (Ω : PairState n)

/-- **The reciprocity of the pair is the constraint for the exchange of the roles.** -/
theorem rolesChange_A2_iff_reciprocal : (Kind.rolesChange Ω.answerTable).A2 ↔ Ω.Reciprocal := by
  rw [Kind.rolesChange_A2_iff]
  constructor
  · intro h E F hE hF
    exact h ⟨E, hE⟩ ⟨F, hF⟩
  · intro h E F
    exact h E.1 F.1 E.2 F.2

theorem jointProb_sub_left (E E' F : Matrix (Fin n) (Fin n) ℂ) :
    Ω.jointProb (E - E') F = Ω.jointProb E F - Ω.jointProb E' F := by
  unfold PairState.jointProb
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]

theorem jointProb_sub_right (E F F' : Matrix (Fin n) (Fin n) ℂ) :
    Ω.jointProb E (F - F') = Ω.jointProb E F - Ω.jointProb E F' := by
  unfold PairState.jointProb
  rw [Matrix.transpose_sub, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]

theorem jointProb_zero_left (F : Matrix (Fin n) (Fin n) ℂ) : Ω.jointProb 0 F = 0 := by
  unfold PairState.jointProb
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]

theorem jointProb_zero_right (E : Matrix (Fin n) (Fin n) ℂ) : Ω.jointProb E 0 = 0 := by
  unfold PairState.jointProb
  simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]

/-- The answer `w̄ w̄†` of the second system reads the quadratic form of `Bᴴ X B` at `w`. -/
theorem jointProb_ray_right (X : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) :
    Ω.jointProb X (vecMulVec (star w) w) = (star w ⬝ᵥ ((Ω.Bᴴ * X * Ω.B) *ᵥ w)).re := by
  unfold PairState.jointProb
  rw [Matrix.transpose_vecMulVec, LinAlg.trace_mul_vecMulVec, dotProduct_comm]

/-- The answer `u u†` of the first system reads the quadratic form of `B Yᵀ Bᴴ` at `u`. -/
theorem jointProb_ray_left (u : Fin n → ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) :
    Ω.jointProb (vecMulVec u (star u)) Y = (star u ⬝ᵥ ((Ω.B * Yᵀ * Ω.Bᴴ) *ᵥ u)).re := by
  unfold PairState.jointProb
  have e : (Ω.Bᴴ * vecMulVec u (star u) * Ω.B * Yᵀ).trace =
      ((Ω.B * Yᵀ * Ω.Bᴴ) * vecMulVec u (star u)).trace := by
    calc (Ω.Bᴴ * vecMulVec u (star u) * Ω.B * Yᵀ).trace
        = (Ω.Bᴴ * (vecMulVec u (star u) * (Ω.B * Yᵀ))).trace := by simp only [Matrix.mul_assoc]
      _ = ((vecMulVec u (star u) * (Ω.B * Yᵀ)) * Ω.Bᴴ).trace := Matrix.trace_mul_comm _ _
      _ = (vecMulVec u (star u) * (Ω.B * Yᵀ * Ω.Bᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Ω.B * Yᵀ * Ω.Bᴴ) * vecMulVec u (star u)).trace := Matrix.trace_mul_comm _ _
  rw [e, LinAlg.trace_mul_vecMulVec, dotProduct_comm]

theorem conjTranspose_sandwich {G : Matrix (Fin n) (Fin n) ℂ} (hG : Gᴴ = G) :
    (Ω.Bᴴ * G * Ω.B)ᴴ = Ω.Bᴴ * G * Ω.B := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hG, Matrix.mul_assoc]

theorem conjTranspose_sandwich_transpose {G : Matrix (Fin n) (Fin n) ℂ} (hG : Gᴴ = G) :
    (Ω.B * Gᵀ * Ω.Bᴴ)ᴴ = Ω.B * Gᵀ * Ω.Bᴴ := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, transpose_conjTranspose_swap,
    hG, Matrix.mul_assoc]

/-- Full support cancels the coefficients on both sides. -/
theorem eq_zero_of_sandwich (hB : Ω.B.det ≠ 0) {G : Matrix (Fin n) (Fin n) ℂ}
    (h : Ω.Bᴴ * G * Ω.B = 0) : G = 0 := by
  have hU : IsUnit Ω.B.det := isUnit_iff_ne_zero.2 hB
  have hUH : IsUnit Ω.Bᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact isUnit_iff_ne_zero.2 (star_ne_zero.2 hB)
  calc G = Ω.Bᴴ⁻¹ * (Ω.Bᴴ * G * Ω.B * Ω.B⁻¹) := by
        rw [Matrix.mul_nonsing_inv_cancel_right (A := Ω.B) (B := Ω.Bᴴ * G) hU,
          Matrix.nonsing_inv_mul_cancel_left (A := Ω.Bᴴ) (B := G) hUH]
    _ = 0 := by rw [h, Matrix.zero_mul, Matrix.mul_zero]

theorem eq_zero_of_sandwich' (hB : Ω.B.det ≠ 0) {G : Matrix (Fin n) (Fin n) ℂ}
    (h : Ω.B * G * Ω.Bᴴ = 0) : G = 0 := by
  have hU : IsUnit Ω.B.det := isUnit_iff_ne_zero.2 hB
  have hUH : IsUnit Ω.Bᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact isUnit_iff_ne_zero.2 (star_ne_zero.2 hB)
  calc G = Ω.B⁻¹ * (Ω.B * G * Ω.Bᴴ * Ω.Bᴴ⁻¹) := by
        rw [Matrix.mul_nonsing_inv_cancel_right (A := Ω.Bᴴ) (B := Ω.B * G) hUH,
          Matrix.nonsing_inv_mul_cancel_left (A := Ω.B) (B := G) hU]
    _ = 0 := by rw [h, Matrix.zero_mul, Matrix.mul_zero]

/-- Without full support a unit vector is sent to zero by `Bᴴ`. -/
theorem exists_unit_conjTranspose_mulVec (hdet : Ω.B.det = 0) :
    ∃ v : Fin n → ℂ, star v ⬝ᵥ v = 1 ∧ Ω.Bᴴ *ᵥ v = 0 := by
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2
    (show Ω.Bᴴ.det = 0 by rw [Matrix.det_conjTranspose, hdet, star_zero])
  obtain ⟨c0, -, hc0u⟩ := Problem.OneSpace.exists_unit_smul w hw0
  exact ⟨(c0 : ℂ) • w, hc0u, by rw [Matrix.mulVec_smul, hw, smul_zero]⟩

/-- Without full support a unit vector is sent to zero by `B`. -/
theorem exists_unit_mulVec (hdet : Ω.B.det = 0) :
    ∃ u : Fin n → ℂ, star u ⬝ᵥ u = 1 ∧ Ω.B *ᵥ u = 0 := by
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  obtain ⟨c0, -, hc0u⟩ := Problem.OneSpace.exists_unit_smul w hw0
  exact ⟨(c0 : ℂ) • w, hc0u, by rw [Matrix.mulVec_smul, hw, smul_zero]⟩

/-- **The first assumption on the answers of the first system is full support.** Two answers with the same
row are one exactly when the coefficients are invertible. -/
theorem asSystem_A1_iff : (Kind.asSystem Ω.answerTable).A1 ↔ Ω.B.det ≠ 0 := by
  constructor
  · intro hA hdet
    obtain ⟨v, hvu, hBv⟩ := Ω.exists_unit_conjTranspose_mulVec hdet
    have hrow : (Kind.asSystem Ω.answerTable).Indistinguishable
        ⟨vecMulVec v (star v), isEffect_vecMulVec hvu⟩ ⟨0, isEffect_zero⟩ := by
      intro F
      show Ω.jointProb (vecMulVec v (star v)) F.1 = Ω.jointProb 0 F.1
      have e1 : Ω.Bᴴ * vecMulVec v (star v) = 0 := by
        rw [Matrix.mul_vecMulVec, hBv, Matrix.zero_vecMulVec]
      rw [Ω.jointProb_zero_left]
      unfold PairState.jointProb
      simp only [e1, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
    have hE : vecMulVec v (star v) = 0 := congrArg Subtype.val (hA _ _ hrow)
    have ht := congrArg Matrix.trace hE
    rw [Matrix.trace_vecMulVec, dotProduct_comm, hvu, Matrix.trace_zero] at ht
    exact one_ne_zero ht
  · intro hdet E E' hEE'
    have hEH : E.1ᴴ = E.1 := E.2.1.isHermitian
    have hE'H : E'.1ᴴ = E'.1 := E'.2.1.isHermitian
    have hM : (Ω.Bᴴ * (E.1 - E'.1) * Ω.B)ᴴ = Ω.Bᴴ * (E.1 - E'.1) * Ω.B :=
      Ω.conjTranspose_sandwich (by rw [Matrix.conjTranspose_sub, hEH, hE'H])
    have hform : ∀ w : Fin n → ℂ, star w ⬝ᵥ w = 1 →
        (star w ⬝ᵥ ((Ω.Bᴴ * (E.1 - E'.1) * Ω.B) *ᵥ w)).re = 0 := by
      intro w hw
      have hwu : star (star w) ⬝ᵥ star w = 1 := by
        rw [star_star, dotProduct_comm]
        exact hw
      have hF : IsEffect (vecMulVec (star w) w) := by
        have h1 := isEffect_vecMulVec hwu
        rwa [star_star] at h1
      have e : Ω.jointProb E.1 (vecMulVec (star w) w) = Ω.jointProb E'.1 (vecMulVec (star w) w) :=
        hEE' ⟨_, hF⟩
      rw [← Ω.jointProb_ray_right, Ω.jointProb_sub_left, e, sub_self]
    have hzero := eq_zero_of_re_form hM hform
    exact Subtype.ext (sub_eq_zero.1 (Ω.eq_zero_of_sandwich hdet hzero))

/-- **The first assumption on the answers of the second system is full support.** -/
theorem asDetector_A1_iff : (Kind.asDetector Ω.answerTable).A1 ↔ Ω.B.det ≠ 0 := by
  constructor
  · intro hA hdet
    obtain ⟨u, huu, hBu⟩ := Ω.exists_unit_mulVec hdet
    have huu' : star (star u) ⬝ᵥ star u = 1 := by
      rw [star_star, dotProduct_comm]
      exact huu
    have hF : IsEffect (vecMulVec (star u) u) := by
      have h1 := isEffect_vecMulVec huu'
      rwa [star_star] at h1
    have hcol : (Kind.asDetector Ω.answerTable).Indistinguishable
        ⟨vecMulVec (star u) u, hF⟩ ⟨0, isEffect_zero⟩ := by
      intro E
      show Ω.jointProb E.1 (vecMulVec (star u) u) = Ω.jointProb E.1 0
      rw [Ω.jointProb_ray_right, Ω.jointProb_zero_right, ← Matrix.mulVec_mulVec, hBu,
        Matrix.mulVec_zero, dotProduct_zero, Complex.zero_re]
    have hF0 : vecMulVec (star u) u = 0 := congrArg Subtype.val (hA _ _ hcol)
    have ht := congrArg Matrix.trace hF0
    rw [Matrix.trace_vecMulVec, huu, Matrix.trace_zero] at ht
    exact one_ne_zero ht
  · intro hdet F F' hFF'
    have hFH : F.1ᴴ = F.1 := F.2.1.isHermitian
    have hF'H : F'.1ᴴ = F'.1 := F'.2.1.isHermitian
    have hN : (Ω.B * (F.1 - F'.1)ᵀ * Ω.Bᴴ)ᴴ = Ω.B * (F.1 - F'.1)ᵀ * Ω.Bᴴ :=
      Ω.conjTranspose_sandwich_transpose (by rw [Matrix.conjTranspose_sub, hFH, hF'H])
    have hform : ∀ u : Fin n → ℂ, star u ⬝ᵥ u = 1 →
        (star u ⬝ᵥ ((Ω.B * (F.1 - F'.1)ᵀ * Ω.Bᴴ) *ᵥ u)).re = 0 := by
      intro u hu
      have e : Ω.jointProb (vecMulVec u (star u)) F.1 = Ω.jointProb (vecMulVec u (star u)) F'.1 :=
        hFF' ⟨_, isEffect_vecMulVec hu⟩
      rw [← Ω.jointProb_ray_left, Ω.jointProb_sub_right, e, sub_self]
    have hzero := eq_zero_of_re_form hN hform
    have hT : (F.1 - F'.1)ᵀ = 0 := Ω.eq_zero_of_sandwich' hdet hzero
    exact Subtype.ext (sub_eq_zero.1 (Matrix.transpose_eq_zero.1 hT))

/-- **The table of the answers is closed exactly when the coefficients are invertible.** -/
theorem isClosedTable_iff : Kind.IsClosedTable Ω.answerTable ↔ Ω.B.det ≠ 0 := by
  constructor
  · rintro ⟨h1, -⟩
    exact Ω.asSystem_A1_iff.1 h1
  · intro h
    exact ⟨Ω.asSystem_A1_iff.2 h, Ω.asDetector_A1_iff.2 h⟩

/-- **The selection of the smallest unit closes the table of the answers.** -/
theorem isClosedTable_of_selects (hrec : Ω.Reciprocal) (hsel : Ω.SelectsSmallestUnit) :
    Kind.IsClosedTable Ω.answerTable :=
  Ω.isClosedTable_iff.2 (Ω.det_ne_zero_of_selects hrec hsel)

/-- **The first layer from the constraint and the selection, nothing else.** The constraint for the
exchange of the two systems of the pair and the selection of the smallest unit give four amplitudes, each
system alone in the uniform state, and an antisymmetric matrix of coefficients. -/
theorem four_amplitudes_of_A2_selection
    (hA2 : ((Ω.description Bool).swapChanges Participant.first Participant.second).A2)
    (hsel : Ω.SelectsSmallestUnit) :
    n = 4 ∧ Ω.B * Ω.Bᴴ = (1 / 4 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ∧ Ω.Bᵀ = -Ω.B :=
  Ω.four_amplitudes_of_selects (Ω.reciprocal_of_swapChanges_A2 hA2) hsel

/-- The same two hypotheses give the two hypotheses of every later theorem on the pair. -/
theorem reciprocal_smallest_of_A2_selection
    (hA2 : ((Ω.description Bool).swapChanges Participant.first Participant.second).A2)
    (hsel : Ω.SelectsSmallestUnit) : Ω.Reciprocal ∧ Ω.SmallestSharedMeasurement :=
  ⟨Ω.reciprocal_of_swapChanges_A2 hA2,
    Ω.smallest_of_selects (Ω.reciprocal_of_swapChanges_A2 hA2) hsel⟩

end PairState

/-! ## Parts of one kind -/

section PartsSupport

variable {ι : Type u} {S : Type v} {O : Type w} {P : Type*} [DecidableEq P]

/-- A renaming carries a record in which only the part `a` occurs to one in which only `π a` occurs. -/
theorem Parts.supp_act_subset (Q : Parts ι S O P) (π : Equiv.Perm P) {h : List (ι × S × O)} {a : P}
    (hs : Q.supp h ⊆ {a}) : Q.supp (Q.act π h) ⊆ {π a} := by
  rw [Q.supp_act]
  calc (Q.supp h).image π ⊆ ({a} : Finset P).image π := Finset.image_subset_image hs
    _ = {π a} := Finset.image_singleton π a

/-- A renaming acts on the records as a bijection; its inverse is the inverse renaming. -/
def Parts.actEquiv (Q : Parts ι S O P) (π : Equiv.Perm P) : List (ι × S × O) ≃ List (ι × S × O) where
  toFun := Q.act π
  invFun := Q.act π⁻¹
  left_inv h := by rw [← Q.act_mul, inv_mul_cancel, Q.act_one]
  right_inv h := by rw [← Q.act_mul, mul_inv_cancel, Q.act_one]

end PartsSupport

section Kinds

variable {ι : Type u} {S : Type v} {O : Type w} [Fintype O] {P : Type*} [DecidableEq P]
  (D : Description ι S O)

/-- **A part is the same alone as itself.** -/
theorem Description.aloneIndistinguishable_refl (Q : Parts ι S O P) (a : P) :
    D.AloneIndistinguishable Q a a := by
  intro h _
  have e : Equiv.swap a a = (1 : Equiv.Perm P) := Equiv.swap_self a
  rw [e, Q.act_one]

/-- **'The same alone' is symmetric**: the record of the second part alone is the exchange of a record of
the first alone, since a renaming renames the parts of a record. -/
theorem Description.aloneIndistinguishable_symm (Q : Parts ι S O P) {a b : P}
    (hab : D.AloneIndistinguishable Q a b) : D.AloneIndistinguishable Q b a := by
  intro h hs
  have hs' : Q.supp (Q.act (Equiv.swap a b) h) ⊆ {a} := by
    have h1 := Q.supp_act_subset (Equiv.swap a b) hs
    rwa [Equiv.swap_apply_right] at h1
  have e := hab _ hs'
  rw [Q.act_swap_swap] at e
  rw [Equiv.swap_comm]
  exact e.symm

/-- **'The same alone' is transitive**: for three different parts `swap a c = swap a b * swap b c * swap a b`;
the record with only `a` goes to one with only `b`, then to one with only `c`, which the last exchange
fixes. -/
theorem Description.aloneIndistinguishable_trans (Q : Parts ι S O P) {a b c : P}
    (hab : D.AloneIndistinguishable Q a b) (hbc : D.AloneIndistinguishable Q b c) :
    D.AloneIndistinguishable Q a c := by
  by_cases h1 : a = b
  · subst h1
    exact hbc
  by_cases h2 : b = c
  · subst h2
    exact hab
  by_cases h3 : a = c
  · subst h3
    exact D.aloneIndistinguishable_refl Q a
  have hca : c ≠ a := fun h => h3 h.symm
  have hcb : c ≠ b := fun h => h2 h.symm
  have hsw : Equiv.swap a c = Equiv.swap a b * Equiv.swap b c * Equiv.swap a b := by
    have e := Equiv.swap_apply_apply (Equiv.swap a b) b c
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hca hcb, Equiv.swap_inv] at e
    exact e
  intro h hs
  have hs1 : Q.supp (Q.act (Equiv.swap a b) h) ⊆ {b} := by
    have e := Q.supp_act_subset (Equiv.swap a b) hs
    rwa [Equiv.swap_apply_left] at e
  have hs2 : Q.supp (Q.act (Equiv.swap b c) (Q.act (Equiv.swap a b) h)) ⊆ {c} := by
    have e := Q.supp_act_subset (Equiv.swap b c) hs1
    rwa [Equiv.swap_apply_left] at e
  have hfix : Q.act (Equiv.swap a b) (Q.act (Equiv.swap b c) (Q.act (Equiv.swap a b) h)) =
      Q.act (Equiv.swap b c) (Q.act (Equiv.swap a b) h) := by
    apply Q.act_of_fix
    intro x hx
    rw [Finset.mem_singleton.1 (hs2 hx)]
    exact Equiv.swap_apply_of_ne_of_ne hca hcb
  rw [hsw, Q.act_mul, Q.act_mul, hfix, hbc _ hs1, hab _ hs]

/-- **The kind of a part**: 'the same alone' as an equivalence relation. -/
def Description.aloneSetoid (Q : Parts ι S O P) : Setoid P where
  r := D.AloneIndistinguishable Q
  iseqv := ⟨D.aloneIndistinguishable_refl Q, fun h => D.aloneIndistinguishable_symm Q h,
    fun h h' => D.aloneIndistinguishable_trans Q h h'⟩

/-- The exchange of two parts of one kind carries every part to a part of its own kind. -/
theorem Description.aloneIndistinguishable_swap (Q : Parts ι S O P) {a b : P}
    (hab : D.AloneIndistinguishable Q a b) (x : P) :
    D.AloneIndistinguishable Q x (Equiv.swap a b x) := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1
    exact hab
  · subst h2
    exact D.aloneIndistinguishable_symm Q hab
  · exact D.aloneIndistinguishable_refl Q x

/-- **The second assumption for all renamings of one kind.** For a finite sort, parts of one kind can be
exchanged everywhere exactly when every renaming that carries each part to a part of its own kind keeps the
probability of every record. -/
theorem Description.A2For_iff_forall_perm [Fintype P] (Q : Parts ι S O P) :
    D.A2For Q ↔ ∀ π : Equiv.Perm P, (∀ a, D.AloneIndistinguishable Q a (π a)) →
      ∀ h, D.prob (Q.act π h) = D.prob h := by
  constructor
  · intro H
    have key : ∀ (k : ℕ) (π : Equiv.Perm P), π.support.card ≤ k →
        (∀ a, D.AloneIndistinguishable Q a (π a)) → ∀ h, D.prob (Q.act π h) = D.prob h := by
      intro k
      induction k with
      | zero =>
        intro π hk _ h
        have hπ : π = 1 := Equiv.Perm.card_support_eq_zero.1 (Nat.le_zero.1 hk)
        rw [hπ, Q.act_one]
      | succ k ih =>
        intro π hk hπ h
        by_cases h1 : π = 1
        · rw [h1, Q.act_one]
        obtain ⟨a, ha⟩ : ∃ a, π a ≠ a := by
          by_contra hcon
          exact h1 (Equiv.ext fun x => not_not.1 fun hx => hcon ⟨x, hx⟩)
        have hlt := Equiv.Perm.card_support_swap_mul ha
        have hσk : (Equiv.swap a (π a) * π).support.card ≤ k := by omega
        have hσ : ∀ x, D.AloneIndistinguishable Q x ((Equiv.swap a (π a) * π) x) := fun x =>
          D.aloneIndistinguishable_trans Q (hπ x) (D.aloneIndistinguishable_swap Q (hπ a) (π x))
        have e : Q.act π h = Q.act (Equiv.swap a (π a)) (Q.act (Equiv.swap a (π a) * π) h) := by
          rw [← Q.act_mul, Equiv.swap_mul_self_mul]
        rw [e, H a (π a) (hπ a), ih _ hσk hσ h]
    exact fun π hπ h => key _ π le_rfl hπ h
  · intro H a b hab h
    exact H (Equiv.swap a b) (D.aloneIndistinguishable_swap Q hab) h

/-- The renamings that keep the kinds compose. -/
theorem Description.sameKind_mul (Q : Parts ι S O P) {π σ : Equiv.Perm P}
    (hπ : ∀ a, D.AloneIndistinguishable Q a (π a)) (hσ : ∀ a, D.AloneIndistinguishable Q a (σ a)) :
    ∀ a, D.AloneIndistinguishable Q a ((π * σ) a) := fun a =>
  D.aloneIndistinguishable_trans Q (hσ a) (hπ (σ a))

/-- The inverse of a renaming that keeps the kinds keeps them. -/
theorem Description.sameKind_inv (Q : Parts ι S O P) {π : Equiv.Perm P}
    (hπ : ∀ a, D.AloneIndistinguishable Q a (π a)) : ∀ a, D.AloneIndistinguishable Q a (π⁻¹ a) := by
  intro a
  have h := hπ (π⁻¹ a)
  have e : π (π⁻¹ a) = a := Equiv.apply_symm_apply π a
  rw [e] at h
  exact D.aloneIndistinguishable_symm Q h

/-- **The renamings that keep the kinds**: a subgroup of the renamings of the parts. -/
def Description.sameKind (Q : Parts ι S O P) : Subgroup (Equiv.Perm P) where
  carrier := {π | ∀ a, D.AloneIndistinguishable Q a (π a)}
  one_mem' := by
    show ∀ a, D.AloneIndistinguishable Q a ((1 : Equiv.Perm P) a)
    exact fun a => D.aloneIndistinguishable_refl Q a
  mul_mem' := by
    intro π σ hπ hσ
    exact D.sameKind_mul Q hπ hσ
  inv_mem' := by
    intro π hπ
    exact D.sameKind_inv Q hπ

theorem Description.mem_sameKind (Q : Parts ι S O P) (π : Equiv.Perm P) :
    π ∈ D.sameKind Q ↔ ∀ a, D.AloneIndistinguishable Q a (π a) :=
  Iff.rfl

/-- **The renamings that keep the kinds as changes**: each acts on the histories and on their
continuations by the renaming. -/
def Description.kindChanges (Q : Parts ι S O P) : D.states.Changes (D.sameKind Q) where
  onThings π := Q.actEquiv π.1
  onContexts π := (Q.actEquiv π.1 : List (ι × S × O) ≃ List (ι × S × O))

/-- The constraint for these changes is that every renaming that keeps the kinds keeps every probability. -/
theorem Description.kindChanges_A2_iff (Q : Parts ι S O P) :
    (D.kindChanges Q).A2 ↔ ∀ π ∈ D.sameKind Q, ∀ h, D.prob (Q.act π h) = D.prob h := by
  constructor
  · intro hA π hπ h
    have h1 : D.prob (Q.act π h ++ Q.act π []) = D.prob (h ++ []) :=
      hA ⟨π, hπ⟩ ([] : List (ι × S × O)) h
    rwa [Q.act_nil, List.append_nil, List.append_nil] at h1
  · intro H
    show ∀ (g : D.sameKind Q) (w h : List (ι × S × O)),
      D.prob (Q.act g.1 h ++ Q.act g.1 w) = D.prob (h ++ w)
    intro g w h
    rw [← Q.act_append]
    exact H g.1 g.2 (h ++ w)

/-- **The second assumption for a sort of parts is the constraint `p_{gb}((gC)[gx]) = p_b(C[x])` for all
`g`**, with `g` the changes that carry every part to a part of its own kind. -/
theorem Description.A2For_iff_kindChanges [Fintype P] (Q : Parts ι S O P) :
    D.A2For Q ↔ (D.kindChanges Q).A2 :=
  (D.A2For_iff_forall_perm Q).trans (D.kindChanges_A2_iff Q).symm

end Kinds

/-! ## Three joins -/

/-- **The observable of a direction is one formula** in the two chapters that use it. -/
theorem lineSum_eq_obs (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (x : Fin 5 → ℝ) :
    lineSum γ x = Step.obs γ x :=
  rfl

/-- **The two ways of saying that no renaming changes a direction are one**: for the even renamings that
carry the set `M` to itself (and fix nothing more), the observable is kept up to the names of its readings
exactly when the coefficients are kept up to a sign. -/
theorem Step.unchangedOn_iff_unchanged {J : Matrix (Fin 4) (Fin 4) ℂ}
    {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (hγ : IsFrame J γ) (M : Finset (Fin 5)) (x : Fin 5 → ℝ) :
    Step.UnchangedOn γ M x ↔ Unchanged M ∅ x := by
  constructor
  · intro h π hπ _ hM
    exact (comp_eq_iff_lineSum hγ π x).2 (h π hπ hM)
  · intro h π hπ hM
    exact (comp_eq_iff_lineSum hγ π x).1 (h π hπ (fun t ht => absurd ht (Finset.notMem_empty t)) hM)

namespace Reference

open Problem.Graph

/-- An exchange of the walk acts on an arrival and on the arrivals before and after it. -/
def walkChanges : arrivals.Changes walkExchanges where
  onThings φ := φ.1
  onContexts φ := Equiv.prodCongr φ.1 φ.1

/-- **The exchanges of the walk satisfy the constraint.** -/
theorem walkChanges_A2 : walkChanges.A2 := fun φ c a => (walkExchange φ.1 φ.2).keeps c a

/-- **Conversely, only the exchanges of the walk do**: a renaming of the arrivals that keeps every result
with the arrivals before and after renamed by itself is an exchange of the walk. -/
theorem isWalkExchange_of_keeps (φ : Equiv.Perm Flag)
    (h : ∀ (c : Flag × Flag) (a : Flag), arrivals.prob (Equiv.prodCongr φ φ c) (φ a) = arrivals.prob c a) :
    IsWalkExchange φ :=
  isWalkExchange_of_exchange ⟨φ, Equiv.prodCongr φ φ, h⟩ fun _ => rfl

/-- The exchanges of the walk that carry a set of arrivals to itself. -/
def walkChangesKeeping (A : Finset Flag) :
    arrivals.Changes {φ : Equiv.Perm Flag // IsWalkExchange φ ∧ ∀ x, φ x ∈ A ↔ x ∈ A} where
  onThings φ := φ.1
  onContexts φ := Equiv.prodCongr φ.1 φ.1

/-- **These families satisfy the constraint**, whatever the set. -/
theorem walkChangesKeeping_A2 (A : Finset Flag) : (walkChangesKeeping A).A2 :=
  fun φ c a => (walkExchange φ.1 φ.2.1).keeps c a

/-- What the changes that keep the point of a turn make of its arrival: the arrivals at the point. -/
theorem reach_atPoint (e : RestEnergy.Turn) :
    (walkChangesKeeping (atPoint e)).reach e.1.1 = (↑(atPoint e) : Set Flag) := by
  ext a
  simp only [Kind.Changes.reach, Set.mem_range, Finset.mem_coe]
  rw [← orbit_atPoint e a]
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨φ.1, φ.2.1, φ.2.2, rfl⟩
  · rintro ⟨φ, hφ, hA, rfl⟩
    exact ⟨⟨φ, hφ, hA⟩, rfl⟩

/-- What the changes that keep the line of a turn make of the arrival to which it leads: the two arrivals
along the line. -/
theorem reach_alongLine (e : RestEnergy.Turn) :
    (walkChangesKeeping (alongLine e)).reach e.target = (↑(alongLine e) : Set Flag) := by
  ext a
  simp only [Kind.Changes.reach, Set.mem_range, Finset.mem_coe]
  rw [← orbit_alongLine e a]
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨φ.1, φ.2.1, φ.2.2, rfl⟩
  · rintro ⟨φ, hφ, hA, rfl⟩
    exact ⟨⟨φ, hφ, hA⟩, rfl⟩

/-- **The reference of a turn is what the changes that keep its point, and those that keep its line, make
of it.** -/
theorem reference_eq_reach (e : RestEnergy.Turn) :
    (↑(reference e) : Set Flag) =
      (walkChangesKeeping (atPoint e)).reach e.1.1 ∪ (walkChangesKeeping (alongLine e)).reach e.target := by
  rw [reach_atPoint, reach_alongLine, reference_eq, Finset.coe_union]

end Reference

end ClosedDescription
