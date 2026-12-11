import Mathlib
import Problem.Tables
import Problem.Unit
import ClosedDescription.Assumptions.TwoAssumptions
import ClosedDescription.Turns.Step
import ClosedDescription.Ends.Reference
import ClosedDescription.Ends.EndpointWeights.Junction
import ClosedDescription.Ends.EndpointWeights.Walk

/-!
# One pattern: an unknown, a named change of the detector, the constraint, its solution

The derivation repeats one pattern. An unknown lies in a domain (the first assumption). A change of the
detector is named as a family of changes of one kind (`Kind.Changes`), and the second assumption is ONE
constraint for it, `Kind.Changes.A2`: the change keeps every outcome probability. The constraint has
exactly one solution, and a construction attains it. Three rows of the derivation are written here in
this form.

* **The pair.** The unknown is the state of the pair; the change is one system in place of the other
  (`Description.swapChanges`). The exchange transposes the coefficients after a record, up to the sign
  of the pairing, so a symmetric or an antisymmetric pair satisfies the constraint for every type of
  readings (`PairState.swapChanges_A2_of_transpose_eq_neg`, `PairState.swapChanges_A2_of_transpose_eq`).
  With the smallest shared measurement the constraint holds exactly for the antisymmetric pair, which
  has four amplitudes and the uniform marginal (`PairState.swapChanges_A2_iff`,
  `PairState.four_amplitudes_of_swapChanges_A2`). The explicit pair satisfies the constraint for both of
  its named changes (`examplePair_constraints`).
* **The junction.** The unknown is the matrix of amplitudes `Ξ` of a junction of `m` lines
  (`junctionKind`); the change is a renaming of the lines (`renameChanges`). A renaming `π` acts on the
  constraint through `Pᵀ Ξ P` (`rename_form`). Commuting with the permutation matrices gives the
  constraint (`renameChanges_A2_of_commutesPerm`). For a unitary `Ξ` each renaming that satisfies the
  constraint scales `Ξ` (`exists_scale_of_A2`); the vector `Ξ 1` then shows that on three or more lines
  every transposition leaves `Ξ` unchanged (`swap_scale_eq_one`), and the transpositions generate: the
  constraint is exactly `CommutesPerm` (`renameChanges_A2_iff_commutesPerm`), exactly the free phase
  (`renameChanges_A2_iff_freeXi`). On two lines it is not (`renameChanges_two_lines`). The junction of
  the step of both systems satisfies it (`junction_renameChanges_A2`).
* **The phase.** The change is the second system in place of the system itself as it was earlier
  (`detectorChange`); its constraint is that the outcome has one probability with both detectors
  (`detectorChange_A2_iff`). For the outcome 'the two ends register the same label', at five and at
  three lines, it fixes the phase of the junction to `π` (`phases_of_detectorChange_A2`,
  `detectorChange_A2_iff_phases`); the numbers on the side of the earlier system are those of the walk,
  the crossing-free first returns against the six arrivals of the reference (`earlierWeight_eq`). The
  step of both systems satisfies it with no phase left to choose, and the return probability at `π` is
  the weight of a repetition of that step (`step_detectorChange_five`, `step_detectorChange_three`,
  `retProb_pi_eq_nextLine`).

Thing: an unknown of the description with a named change of the detector: the state of the pair; the amplitudes of a junction; its phase.
Unknown: which unknown satisfies the constraint of the second assumption for that change.
Uses: `TwoAssumptions` (`Kind.Changes`, `Kind.Changes.A2`, `Description.swapChanges`, `Description.exchangeInvariant_iff_A2`, `PairState.reciprocal_of_swapChanges_A2`, `PairState.frameChanges`, `PairState.frameChanges_A2`); `Pairing` (`PairState`, `PairState.after`, `PairState.description`, `transpose_conjTranspose_swap`, `LinAlg.vecMulVec_mulVec`); `SharedMeasurement` (`PairState.transpose_eq_neg`, `PairState.four_amplitudes`, `examplePair`, `examplePair_transpose`, `LinAlg.eq_smul_one_of_eigen`); `Paths` (`operationOf_exchange`, `exchangeInvariant_of_antisymm`); `TwoDescriptions` (`IsFrame`); `Problem.Tables` (`CommutesPerm`, `commutesPerm_apply`); `Problem.Unit` (`freeXi`, `theorem2_free_angle`, `theorem2_free_angle_converse`); `Step` (`junction`, `junction_commutesPerm`, `nextLine`, `nextLine_self`, `UnchangedOn`); `EndpointWeights` (`retProb`, `retAmp_pi`, `retProb_eq_iff`, `junction_phases`, `cfCount`, `hasSum_crossingFree`); `Recurrence` (`sameOutcome`, `sameOutcome_eq`); `Reference` (`reference`, `card_reference`); `RestEnergy` (`Turn`); `Problem.Graph` (`Flag`, `vEmpty`); Mathlib (permutation matrices, `Equiv.Perm.swap_induction_on`, `Equiv.boolNot`).
Gives: `PairState.swapChanges_A2_of_transpose_eq_neg`, `PairState.swapChanges_A2_of_transpose_eq`, `PairState.swapChanges_A2_iff`, `PairState.four_amplitudes_of_swapChanges_A2`, `examplePair_constraints`; `junctionKind`, `renameChanges`, `renameChanges_A2_of_commutesPerm`, `renameChanges_A2_iff_commutesPerm`, `renameChanges_two_lines`, `renameChanges_A2_iff_freeXi`, `junction_renameChanges_A2`; `detectorKind`, `detectorChange`, `detectorChange_A2_iff`, `phases_of_detectorChange_A2`, `detectorChange_A2_at_pi`, `detectorChange_A2_iff_phases`, `earlierWeight_eq`, `step_detectorChange_five`, `step_detectorChange_three`, `retProb_pi_eq_nextLine`.
-/

namespace ClosedDescription

open Matrix

/-! ## A. The pair: the change is one system in place of the other -/

namespace PairState

variable {n : ℕ}

/-- For a symmetric matrix of coefficients the exchange of the two systems keeps the probability of every
record: the coefficients after the exchanged record are those after the record, transposed. -/
theorem description_exchange_of_symm (Ω : PairState n) (hB : Ω.Bᵀ = Ω.B) (O : Type) [Fintype O]
    (l : List (Participant × Instrument n O × O)) :
    (Ω.description O).prob (Description.exchange Participant.first Participant.second l) =
      (Ω.description O).prob l := by
  have e1 : Ω.after (Description.exchange Participant.first Participant.second l) =
      (Ω.after l)ᵀ := by
    unfold PairState.after
    rw [operationOf_exchange, operationOf_exchange, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hB]
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Matrix.mul_assoc]
  show (Ω.after (Description.exchange Participant.first Participant.second l) *
      (Ω.after (Description.exchange Participant.first Participant.second l))ᴴ).trace.re =
    (Ω.after l * (Ω.after l)ᴴ).trace.re
  rw [e1, transpose_conjTranspose_swap, ← Matrix.transpose_mul, Matrix.trace_transpose,
    Matrix.trace_mul_comm]

/-- **The constructed solution satisfies the constraint (antisymmetric).** A pair with `Bᵀ = -B`
satisfies the constraint for one system in place of the other, for every type of readings. -/
theorem swapChanges_A2_of_transpose_eq_neg (Ω : PairState n) (hT : Ω.Bᵀ = -Ω.B) (O : Type)
    [Fintype O] : ((Ω.description O).swapChanges Participant.first Participant.second).A2 :=
  ((Ω.description O).exchangeInvariant_iff_A2 Participant.first Participant.second).1
    (exchangeInvariant_of_antisymm Ω hT O Participant.first Participant.second)

/-- **The same for a symmetric pair** (`Bᵀ = B`), for every type of readings. -/
theorem swapChanges_A2_of_transpose_eq (Ω : PairState n) (hT : Ω.Bᵀ = Ω.B) (O : Type)
    [Fintype O] : ((Ω.description O).swapChanges Participant.first Participant.second).A2 :=
  ((Ω.description O).exchangeInvariant_iff_A2 Participant.first Participant.second).1
    (fun l => Ω.description_exchange_of_symm hT O l)

/-- **The constraint has exactly this solution.** For a pair with the smallest shared measurement, the
constraint for one system in place of the other holds exactly when the matrix of coefficients is
antisymmetric. -/
theorem swapChanges_A2_iff (Ω : PairState n) (hmin : Ω.SmallestSharedMeasurement) :
    ((Ω.description Bool).swapChanges Participant.first Participant.second).A2 ↔ Ω.Bᵀ = -Ω.B :=
  ⟨fun h => Ω.transpose_eq_neg (Ω.reciprocal_of_swapChanges_A2 h) hmin,
    fun hT => Ω.swapChanges_A2_of_transpose_eq_neg hT Bool⟩

/-- **The solution: four amplitudes.** Under the constraint (in the place of reciprocity) and the
smallest shared measurement: `n = 4`, each system alone in the uniform state `1/4`, `Bᵀ = -B`. -/
theorem four_amplitudes_of_swapChanges_A2 (Ω : PairState n) (hmin : Ω.SmallestSharedMeasurement)
    (h : ((Ω.description Bool).swapChanges Participant.first Participant.second).A2) :
    n = 4 ∧ Ω.B * Ω.Bᴴ = (1 / 4 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ∧ Ω.Bᵀ = -Ω.B :=
  Ω.four_amplitudes (Ω.reciprocal_of_swapChanges_A2 h) hmin

end PairState

/-- **The explicit pair satisfies both of its constraints**: one system in place of the other, and the
changes of frame that keep the pair, for every type of readings. -/
theorem examplePair_constraints (O : Type) [Fintype O] :
    ((examplePair.description O).swapChanges Participant.first Participant.second).A2 ∧
      (examplePair.frameChanges O).A2 :=
  ⟨examplePair.swapChanges_A2_of_transpose_eq_neg examplePair_transpose O,
    examplePair.frameChanges_A2 O⟩

/-! ## B. The junction: the change is a renaming of the lines -/

noncomputable section

/-- The lines of a junction as a kind: an element is a vector of amplitudes on the `m` lines, a measurement
is an operator read after the junction, the result its mean on the outgoing amplitudes. -/
def junctionKind {m : ℕ} (Ξ : Matrix (Fin m) (Fin m) ℂ) : Kind (Fin m → ℂ) where
  Context := Matrix (Fin m) (Fin m) ℂ
  prob E v := (star (Ξ *ᵥ v) ⬝ᵥ (E *ᵥ (Ξ *ᵥ v))).re

/-- A permutation matrix is orthogonal: `Pᵀ P = 1`. -/
theorem permMatrix_transpose_mul {m : ℕ} (π : Equiv.Perm (Fin m)) :
    (π.permMatrix ℂ)ᵀ * π.permMatrix ℂ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

/-- `P Pᵀ = 1`. -/
theorem permMatrix_mul_transpose {m : ℕ} (π : Equiv.Perm (Fin m)) :
    π.permMatrix ℂ * (π.permMatrix ℂ)ᵀ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

/-- A permutation matrix has real entries: `Pᴴ = Pᵀ`. -/
theorem permMatrix_conjTranspose_eq {m : ℕ} (π : Equiv.Perm (Fin m)) :
    (π.permMatrix ℂ)ᴴ = (π.permMatrix ℂ)ᵀ := by
  rw [Matrix.conjTranspose_permMatrix, Matrix.transpose_permMatrix]

/-- The amplitudes renamed by `π`: `v ↦ P v`, with the inverse `v ↦ Pᵀ v`. -/
def renameAmplitudes {m : ℕ} (π : Equiv.Perm (Fin m)) : (Fin m → ℂ) ≃ (Fin m → ℂ) where
  toFun v := π.permMatrix ℂ *ᵥ v
  invFun v := (π.permMatrix ℂ)ᵀ *ᵥ v
  left_inv v := by
    show (π.permMatrix ℂ)ᵀ *ᵥ (π.permMatrix ℂ *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, permMatrix_transpose_mul, Matrix.one_mulVec]
  right_inv v := by
    show π.permMatrix ℂ *ᵥ ((π.permMatrix ℂ)ᵀ *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, permMatrix_mul_transpose, Matrix.one_mulVec]

/-- A measurement renamed by `π`: `E ↦ P E Pᵀ`, with the inverse `E ↦ Pᵀ E P`. -/
def renameMeasurements {m : ℕ} (π : Equiv.Perm (Fin m)) :
    Matrix (Fin m) (Fin m) ℂ ≃ Matrix (Fin m) (Fin m) ℂ where
  toFun E := π.permMatrix ℂ * E * (π.permMatrix ℂ)ᵀ
  invFun E := (π.permMatrix ℂ)ᵀ * E * π.permMatrix ℂ
  left_inv E := by
    show (π.permMatrix ℂ)ᵀ * (π.permMatrix ℂ * E * (π.permMatrix ℂ)ᵀ) * π.permMatrix ℂ = E
    calc (π.permMatrix ℂ)ᵀ * (π.permMatrix ℂ * E * (π.permMatrix ℂ)ᵀ) * π.permMatrix ℂ
        = ((π.permMatrix ℂ)ᵀ * π.permMatrix ℂ) * E * ((π.permMatrix ℂ)ᵀ * π.permMatrix ℂ) := by
          simp only [Matrix.mul_assoc]
      _ = E := by rw [permMatrix_transpose_mul, Matrix.one_mul, Matrix.mul_one]
  right_inv E := by
    show π.permMatrix ℂ * ((π.permMatrix ℂ)ᵀ * E * π.permMatrix ℂ) * (π.permMatrix ℂ)ᵀ = E
    calc π.permMatrix ℂ * ((π.permMatrix ℂ)ᵀ * E * π.permMatrix ℂ) * (π.permMatrix ℂ)ᵀ
        = (π.permMatrix ℂ * (π.permMatrix ℂ)ᵀ) * E * (π.permMatrix ℂ * (π.permMatrix ℂ)ᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = E := by rw [permMatrix_mul_transpose, Matrix.one_mul, Matrix.mul_one]

/-- The renamings of the lines: a permutation `π` acts on the amplitudes by its matrix `P` and on a
measurement `E` as `P * E * Pᵀ`. -/
def renameChanges {m : ℕ} (Ξ : Matrix (Fin m) (Fin m) ℂ) : (junctionKind Ξ).Changes (Equiv.Perm (Fin m)) where
  onThings π := renameAmplitudes π
  onContexts π := renameMeasurements π

end

/-- The constraint for the renamings, written out. -/
theorem renameChanges_A2_iff {m : ℕ} (Ξ : Matrix (Fin m) (Fin m) ℂ) :
    (renameChanges Ξ).A2 ↔ ∀ (π : Equiv.Perm (Fin m)) (E : Matrix (Fin m) (Fin m) ℂ)
      (v : Fin m → ℂ),
      (star (Ξ *ᵥ (π.permMatrix ℂ *ᵥ v)) ⬝ᵥ
          ((π.permMatrix ℂ * E * (π.permMatrix ℂ)ᵀ) *ᵥ (Ξ *ᵥ (π.permMatrix ℂ *ᵥ v)))).re =
        (star (Ξ *ᵥ v) ⬝ᵥ (E *ᵥ (Ξ *ᵥ v))).re :=
  Iff.rfl

/-- A renamed measurement on renamed amplitudes is the measurement on the amplitudes. -/
theorem form_rename {m : ℕ} (π : Equiv.Perm (Fin m)) (E : Matrix (Fin m) (Fin m) ℂ)
    (w : Fin m → ℂ) :
    star (π.permMatrix ℂ *ᵥ w) ⬝ᵥ
        ((π.permMatrix ℂ * E * (π.permMatrix ℂ)ᵀ) *ᵥ (π.permMatrix ℂ *ᵥ w)) =
      star w ⬝ᵥ (E *ᵥ w) := by
  have h1 : (π.permMatrix ℂ * E * (π.permMatrix ℂ)ᵀ) *ᵥ (π.permMatrix ℂ *ᵥ w) =
      π.permMatrix ℂ *ᵥ (E *ᵥ w) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (π.permMatrix ℂ * E),
      permMatrix_transpose_mul, Matrix.mul_one]
  have h2 : star (π.permMatrix ℂ *ᵥ w) ⬝ᵥ (π.permMatrix ℂ *ᵥ (E *ᵥ w)) = star w ⬝ᵥ (E *ᵥ w) := by
    rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.vecMul_vecMul,
      permMatrix_conjTranspose_eq, permMatrix_transpose_mul, Matrix.vecMul_one]
  rw [h1, h2]

/-- **A renaming acts on the constraint through `Pᵀ Ξ P`**: the renamed measurement on the renamed
amplitudes after the junction is the measurement on `Pᵀ Ξ P v`. -/
theorem rename_form {m : ℕ} (Ξ : Matrix (Fin m) (Fin m) ℂ) (π : Equiv.Perm (Fin m))
    (E : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → ℂ) :
    star (Ξ *ᵥ (π.permMatrix ℂ *ᵥ v)) ⬝ᵥ
        ((π.permMatrix ℂ * E * (π.permMatrix ℂ)ᵀ) *ᵥ (Ξ *ᵥ (π.permMatrix ℂ *ᵥ v))) =
      star (((π.permMatrix ℂ)ᵀ * Ξ * π.permMatrix ℂ) *ᵥ v) ⬝ᵥ
        (E *ᵥ (((π.permMatrix ℂ)ᵀ * Ξ * π.permMatrix ℂ) *ᵥ v)) := by
  have hΞ : Ξ *ᵥ (π.permMatrix ℂ *ᵥ v) =
      π.permMatrix ℂ *ᵥ (((π.permMatrix ℂ)ᵀ * Ξ * π.permMatrix ℂ) *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      permMatrix_mul_transpose, Matrix.one_mul]
  rw [hΞ, form_rename]

/-- **Commuting with the renamings satisfies the constraint**, for every `Ξ`. -/
theorem renameChanges_A2_of_commutesPerm {m : ℕ} {Ξ : Matrix (Fin m) (Fin m) ℂ}
    (hc : Problem.Tables.CommutesPerm Ξ) : (renameChanges Ξ).A2 := by
  refine (renameChanges_A2_iff Ξ).2 fun π E v => ?_
  have hM : (π.permMatrix ℂ)ᵀ * Ξ * π.permMatrix ℂ = Ξ := by
    rw [Matrix.mul_assoc, hc π, ← Matrix.mul_assoc, permMatrix_transpose_mul, Matrix.one_mul]
  rw [rename_form, hM]

/-- If every renaming scales `Ξ` by a number of modulus one, the constraint holds. -/
theorem renameChanges_A2_of_scale {m : ℕ} {Ξ : Matrix (Fin m) (Fin m) ℂ}
    (h : ∀ π : Equiv.Perm (Fin m), ∃ c : ℂ, star c * c = 1 ∧
      (π.permMatrix ℂ)ᵀ * Ξ * π.permMatrix ℂ = c • Ξ) :
    (renameChanges Ξ).A2 := by
  refine (renameChanges_A2_iff Ξ).2 fun π E v => ?_
  obtain ⟨c, hc, hM⟩ := h π
  rw [rename_form, hM, Matrix.smul_mulVec, Matrix.mulVec_smul, star_smul, smul_dotProduct,
    dotProduct_smul, smul_smul, hc, one_smul]

/-- A unitary matrix: `Ξᴴ Ξ = 1` gives `Ξ Ξᴴ = 1`. -/
theorem mul_conjTranspose_of_unitary {m : ℕ} {Ξ : Matrix (Fin m) (Fin m) ℂ} (hu : Ξᴴ * Ξ = 1) :
    Ξ * Ξᴴ = 1 := by
  have h : Ξ ∈ Matrix.unitaryGroup (Fin m) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    exact hu
  have h2 := Matrix.mem_unitaryGroup_iff.1 h
  rwa [Matrix.star_eq_conjTranspose] at h2

/-- **Forms decide the outer product.** If two vectors give every measurement the same real part of the
form, then `a_j ā_i = b_j b̄_i` for all `i`, `j`. -/
theorem outer_eq_of_forms {m : ℕ} {a b : Fin m → ℂ}
    (h : ∀ E : Matrix (Fin m) (Fin m) ℂ, (star a ⬝ᵥ (E *ᵥ a)).re = (star b ⬝ᵥ (E *ᵥ b)).re)
    (i j : Fin m) : a j * star (a i) = b j * star (b i) := by
  have key : ∀ (c : ℂ) (x : Fin m → ℂ),
      star x ⬝ᵥ (vecMulVec (Pi.single i (1 : ℂ)) (Pi.single j c) *ᵥ x) = c * (x j * star (x i)) := by
    intro c x
    rw [LinAlg.vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, single_dotProduct, dotProduct_single,
      mul_one, Pi.star_apply]
    ring
  have h1 := h (vecMulVec (Pi.single i (1 : ℂ)) (Pi.single j 1))
  have h2 := h (vecMulVec (Pi.single i (1 : ℂ)) (Pi.single j Complex.I))
  rw [key, key, one_mul, one_mul] at h1
  rw [key, key] at h2
  have e : ∀ z : ℂ, (Complex.I * z).re = -z.im := fun z => by simp [Complex.mul_re]
  rw [e, e] at h2
  exact Complex.ext h1 (by linarith)

/-- **Equal outer products: one ray.** If `a_j ā_i = b_j b̄_i` for all `i`, `j` and `b ≠ 0`, then
`a = t b`. -/
theorem exists_smul_of_outer {m : ℕ} {a b : Fin m → ℂ}
    (h : ∀ i j, a j * star (a i) = b j * star (b i)) (hb : b ≠ 0) : ∃ t : ℂ, a = t • b := by
  obtain ⟨k, hk⟩ : ∃ k, b k ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    exact hb (funext hcon)
  have hkk := h k k
  have hak : a k ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hkk
    exact (mul_ne_zero hk (star_ne_zero.2 hk)) hkk.symm
  have hsa : star (a k) ≠ 0 := star_ne_zero.2 hak
  refine ⟨star (b k) / star (a k), funext fun j => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hsa, mul_comm (star (b k)) (b j)]
  exact h k j

/-- **Each renaming that satisfies the constraint scales a unitary junction**: `Pᵀ Ξ P = c Ξ`. -/
theorem exists_scale_of_A2 {m : ℕ} {Ξ : Matrix (Fin m) (Fin m) ℂ} (hu : Ξᴴ * Ξ = 1) (hm : 0 < m)
    (hA : (renameChanges Ξ).A2) (π : Equiv.Perm (Fin m)) :
    ∃ c : ℂ, (π.permMatrix ℂ)ᵀ * Ξ * π.permMatrix ℂ = c • Ξ := by
  have hu' : Ξ * Ξᴴ = 1 := mul_conjTranspose_of_unitary hu
  have hA' := (renameChanges_A2_iff Ξ).1 hA
  obtain ⟨M, hM⟩ : ∃ M, M = (π.permMatrix ℂ)ᵀ * Ξ * π.permMatrix ℂ := ⟨_, rfl⟩
  have heig : ∀ v : Fin m → ℂ, v ≠ 0 → ∃ t : ℂ, (M * Ξᴴ) *ᵥ v = t • v := by
    intro v hv
    have hw : Ξ *ᵥ (Ξᴴ *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, hu', Matrix.one_mulVec]
    have hforms : ∀ E : Matrix (Fin m) (Fin m) ℂ,
        (star (M *ᵥ (Ξᴴ *ᵥ v)) ⬝ᵥ (E *ᵥ (M *ᵥ (Ξᴴ *ᵥ v)))).re = (star v ⬝ᵥ (E *ᵥ v)).re := by
      intro E
      have h1 := hA' π E (Ξᴴ *ᵥ v)
      rw [rename_form, hw, ← hM] at h1
      exact h1
    obtain ⟨t, ht⟩ := exists_smul_of_outer (outer_eq_of_forms hforms) hv
    exact ⟨t, by rw [← Matrix.mulVec_mulVec]; exact ht⟩
  have hD := LinAlg.eq_smul_one_of_eigen heig ⟨0, hm⟩
  refine ⟨(M * Ξᴴ) ⟨0, hm⟩ ⟨0, hm⟩, ?_⟩
  rw [← hM]
  calc M = M * Ξᴴ * Ξ := by rw [Matrix.mul_assoc, hu, Matrix.mul_one]
    _ = ((M * Ξᴴ) ⟨0, hm⟩ ⟨0, hm⟩ • (1 : Matrix (Fin m) (Fin m) ℂ)) * Ξ := by rw [← hD]
    _ = (M * Ξᴴ) ⟨0, hm⟩ ⟨0, hm⟩ • Ξ := by rw [Matrix.smul_mul, Matrix.one_mul]

/-- A permutation matrix keeps the vector with all entries one. -/
theorem permMatrix_mulVec_ones {m : ℕ} (π : Equiv.Perm (Fin m)) :
    π.permMatrix ℂ *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
  rw [Matrix.permMatrix_mulVec]
  rfl

/-- **The vector `Ξ 1` carries the factor**: if `Pᵀ Ξ P = c Ξ`, then `y (π⁻¹ i) = c y i` for `y = Ξ 1`. -/
theorem scale_ones {m : ℕ} {Ξ : Matrix (Fin m) (Fin m) ℂ} {π : Equiv.Perm (Fin m)} {c : ℂ}
    (h : (π.permMatrix ℂ)ᵀ * Ξ * π.permMatrix ℂ = c • Ξ) (i : Fin m) :
    (Ξ *ᵥ fun _ => (1 : ℂ)) (π⁻¹ i) = c * (Ξ *ᵥ fun _ => (1 : ℂ)) i := by
  have h1 : (π.permMatrix ℂ)ᵀ *ᵥ (Ξ *ᵥ fun _ => (1 : ℂ)) = c • (Ξ *ᵥ fun _ => (1 : ℂ)) := by
    calc (π.permMatrix ℂ)ᵀ *ᵥ (Ξ *ᵥ fun _ => (1 : ℂ))
        = (π.permMatrix ℂ)ᵀ *ᵥ (Ξ *ᵥ (π.permMatrix ℂ *ᵥ fun _ => (1 : ℂ))) := by
          rw [permMatrix_mulVec_ones]
      _ = ((π.permMatrix ℂ)ᵀ * Ξ * π.permMatrix ℂ) *ᵥ fun _ => (1 : ℂ) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = c • (Ξ *ᵥ fun _ => (1 : ℂ)) := by rw [h, Matrix.smul_mulVec]
  rw [Matrix.transpose_permMatrix, Matrix.permMatrix_mulVec] at h1
  have e := congrFun h1 i
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at e
  exact e

/-- A unitary `Ξ` does not annihilate the vector with all entries one. -/
theorem mulVec_ones_ne_zero {m : ℕ} {Ξ : Matrix (Fin m) (Fin m) ℂ} (hu : Ξᴴ * Ξ = 1) (hm : 0 < m) :
    (Ξ *ᵥ fun _ => (1 : ℂ)) ≠ 0 := by
  intro h0
  have e : Ξᴴ *ᵥ (Ξ *ᵥ fun _ => (1 : ℂ)) = fun _ => 1 := by
    rw [Matrix.mulVec_mulVec, hu, Matrix.one_mulVec]
  rw [h0, Matrix.mulVec_zero] at e
  have e0 := congrFun e ⟨0, hm⟩
  simp at e0

/-- On three or more lines there is a line apart from any two. -/
theorem third_line {m : ℕ} (hm : 3 ≤ m) (a b : Fin m) : ∃ u : Fin m, u ≠ a ∧ u ≠ b := by
  by_contra hcon
  have key : ∀ u : Fin m, u.val = a.val ∨ u.val = b.val := by
    intro u
    by_cases ha : u = a
    · exact Or.inl (congrArg Fin.val ha)
    · by_cases hb : u = b
      · exact Or.inr (congrArg Fin.val hb)
      · exact absurd ⟨u, ha, hb⟩ hcon
  have h0 : 0 = a.val ∨ 0 = b.val := key ⟨0, by omega⟩
  have h1 : 1 = a.val ∨ 1 = b.val := key ⟨1, by omega⟩
  have h2 : 2 = a.val ∨ 2 = b.val := key ⟨2, by omega⟩
  omega

/-- **Every transposition has the factor one** (three or more lines): if a nonzero vector `y` is taken
by every transposition to a multiple of itself, `y (τ i) = c y i`, the multiple is one. -/
theorem swap_scale_eq_one {m : ℕ} {y : Fin m → ℂ} (hm : 3 ≤ m) (hy : y ≠ 0)
    (hc : ∀ s t : Fin m, s ≠ t → ∃ c : ℂ, ∀ i, y (Equiv.swap s t i) = c * y i)
    {s t : Fin m} (hst : s ≠ t) {c : ℂ} (h : ∀ i, y (Equiv.swap s t i) = c * y i) : c = 1 := by
  obtain ⟨i0, hi0⟩ : ∃ i0, y i0 ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    exact hy (funext hcon)
  -- a transposition that fixes `i0`
  have fix : ∀ a b : Fin m, i0 ≠ a → i0 ≠ b → ∀ c' : ℂ,
      (∀ i, y (Equiv.swap a b i) = c' * y i) → c' = 1 := by
    intro a b ha hb c' h'
    have e := h' i0
    rw [Equiv.swap_apply_of_ne_of_ne ha hb] at e
    have e2 : (c' - 1) * y i0 = 0 := by linear_combination -e
    exact sub_eq_zero.1 ((mul_eq_zero.1 e2).resolve_right hi0)
  -- a transposition that moves `i0`
  have move : ∀ j : Fin m, i0 ≠ j → ∀ c' : ℂ,
      (∀ i, y (Equiv.swap i0 j i) = c' * y i) → c' = 1 := by
    intro j hj c' h'
    obtain ⟨u, hu0, huj⟩ := third_line hm i0 j
    obtain ⟨c'', hc''⟩ := hc j u (Ne.symm huj)
    have hc1 : c'' = 1 := fix j u hj (Ne.symm hu0) c'' hc''
    have eu : y u = y j := by
      have e := hc'' j
      rw [Equiv.swap_apply_left, hc1, one_mul] at e
      exact e
    have e_u := h' u
    rw [Equiv.swap_apply_of_ne_of_ne hu0 huj] at e_u
    have e_i0 := h' i0
    rw [Equiv.swap_apply_left] at e_i0
    have e_j := h' j
    rw [Equiv.swap_apply_right] at e_j
    have hsq : c' * c' = 1 := by
      have e3 : (c' * c' - 1) * y i0 = 0 := by
        linear_combination (-1 : ℂ) * e_j - c' * e_i0
      exact sub_eq_zero.1 ((mul_eq_zero.1 e3).resolve_right hi0)
    rcases mul_self_eq_one_iff.1 hsq with h1 | hneg
    · exact h1
    · exfalso
      rw [hneg] at e_u
      have hu : y u = 0 := by linear_combination e_u / 2
      have hj0 : y j = 0 := by rw [← eu, hu]
      exact hi0 (by rw [e_j, hj0, mul_zero])
  by_cases hs : i0 = s
  · subst hs
    exact move t hst c h
  · by_cases ht : i0 = t
    · subst ht
      rw [Equiv.swap_comm] at h
      exact move s (Ne.symm hst) c h
    · exact fix s t hs ht c h

/-- **The constraint gives `CommutesPerm`** (three or more lines, unitary `Ξ`): each renaming scales `Ξ`,
the vector `Ξ 1` makes the factor of every transposition one, and the transpositions generate. -/
theorem commutesPerm_of_renameChanges_A2 {m : ℕ} {Ξ : Matrix (Fin m) (Fin m) ℂ} (hm : 3 ≤ m)
    (hu : Ξᴴ * Ξ = 1) (hA : (renameChanges Ξ).A2) : Problem.Tables.CommutesPerm Ξ := by
  have hm0 : 0 < m := by omega
  have hy := mulVec_ones_ne_zero hu hm0
  have hc : ∀ s t : Fin m, s ≠ t → ∃ c : ℂ, ∀ i,
      (Ξ *ᵥ fun _ => (1 : ℂ)) (Equiv.swap s t i) = c * (Ξ *ᵥ fun _ => (1 : ℂ)) i := by
    intro s t _
    obtain ⟨c, hcs⟩ := exists_scale_of_A2 hu hm0 hA (Equiv.swap s t)
    refine ⟨c, fun i => ?_⟩
    have e := scale_ones hcs i
    rwa [Equiv.swap_inv] at e
  have hswap : ∀ s t : Fin m, s ≠ t →
      Ξ * (Equiv.swap s t).permMatrix ℂ = (Equiv.swap s t).permMatrix ℂ * Ξ := by
    intro s t hst
    obtain ⟨c, hcs⟩ := exists_scale_of_A2 hu hm0 hA (Equiv.swap s t)
    have hc1 : c = 1 := swap_scale_eq_one hm hy hc hst (fun i => by
      have e := scale_ones hcs i
      rwa [Equiv.swap_inv] at e)
    rw [hc1, one_smul] at hcs
    calc Ξ * (Equiv.swap s t).permMatrix ℂ
        = (Equiv.swap s t).permMatrix ℂ *
            (((Equiv.swap s t).permMatrix ℂ)ᵀ * Ξ * (Equiv.swap s t).permMatrix ℂ) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, permMatrix_mul_transpose, Matrix.one_mul]
      _ = (Equiv.swap s t).permMatrix ℂ * Ξ := by rw [hcs]
  intro σ
  induction σ using Equiv.Perm.swap_induction_on with
  | one => rw [Matrix.permMatrix_one, Matrix.mul_one, Matrix.one_mul]
  | swap_mul f x y hxy ih =>
    rw [Matrix.permMatrix_mul, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hswap x y hxy,
      ← Matrix.mul_assoc]

/-- **The hypothesis of the library is this constraint.** For a unitary `Ξ` on three or more lines the
constraint for the renamings of the lines is exactly `CommutesPerm Ξ`. (On two lines it is not:
`renameChanges_two_lines`.) -/
theorem renameChanges_A2_iff_commutesPerm {m : ℕ} {Ξ : Matrix (Fin m) (Fin m) ℂ} (hm : 3 ≤ m)
    (hu : Ξᴴ * Ξ = 1) : (renameChanges Ξ).A2 ↔ Problem.Tables.CommutesPerm Ξ :=
  ⟨commutesPerm_of_renameChanges_A2 hm hu, renameChanges_A2_of_commutesPerm⟩

/-- The entries of `Pᵀ A P`: `A (π⁻¹ i) (π⁻¹ j)`. -/
theorem rename_entry {m : ℕ} (π : Equiv.Perm (Fin m)) (A : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    ((π.permMatrix ℂ)ᵀ * A * π.permMatrix ℂ) i j = A (π⁻¹ i) (π⁻¹ j) := by
  rw [Matrix.transpose_permMatrix]
  simp only [Equiv.Perm.permMatrix]
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  rfl

/-- The two permutations of two lines. -/
theorem perm_fin_two (π : Equiv.Perm (Fin 2)) : π = 1 ∨ π = Equiv.swap 0 1 := by
  have key : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
  rcases key (π 0) (π 1) (fun h => absurd (π.injective h) (by decide)) with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left
    refine Equiv.ext fun i => ?_
    fin_cases i
    · simpa using h0
    · simpa using h1
  · right
    refine Equiv.ext fun i => ?_
    fin_cases i
    · simpa using h0
    · simpa using h1

/-- **On two lines the constraint is not `CommutesPerm`.** `diag(1, -1)` is unitary and satisfies the
constraint for both renamings of two lines (the exchange of the lines changes its sign, which no
probability sees), and it does not commute with the exchange of the two lines. -/
theorem renameChanges_two_lines :
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * !![1, 0; 0, -1] = 1 ∧
      (renameChanges (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ)).A2 ∧
      ¬ Problem.Tables.CommutesPerm (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · apply renameChanges_A2_of_scale
    intro π
    rcases perm_fin_two π with rfl | rfl
    · exact ⟨1, by simp, by
        rw [Matrix.permMatrix_one, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul, one_smul]⟩
    · refine ⟨-1, by simp, ?_⟩
      ext i j
      rw [rename_entry, Equiv.swap_inv]
      fin_cases i <;> fin_cases j <;> simp
  · intro hc
    have e := Problem.Tables.commutesPerm_apply hc (Equiv.swap 0 1) 0 0
    rw [Equiv.swap_apply_left] at e
    norm_num at e

/-- **The constraint has exactly this solution, one free phase.** For a unitary `Ξ` on three or more
lines the constraint for the renamings holds exactly for `e^{iθ}(1 + (e^{iφ} - 1)/m 𝐉)`. -/
theorem renameChanges_A2_iff_freeXi {m : ℕ} {Ξ : Matrix (Fin m) (Fin m) ℂ} (hm : 3 ≤ m)
    (hu : Ξᴴ * Ξ = 1) : (renameChanges Ξ).A2 ↔ ∃ θ φ : ℝ, Ξ = Problem.Unit.freeXi m θ φ := by
  constructor
  · intro hA
    exact Problem.Unit.theorem2_free_angle (by omega) Ξ hu (commutesPerm_of_renameChanges_A2 hm hu hA)
  · rintro ⟨θ, φ, rfl⟩
    exact renameChanges_A2_of_commutesPerm (Problem.Unit.theorem2_free_angle_converse (by omega) θ φ).2

/-- **The constructed junction satisfies the constraint**: the junction of the step of both systems, on
three or five lines. -/
theorem junction_renameChanges_A2 {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (Ω : PairState 4)
    (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement) (h : IsFrame ((2 : ℂ) • Ω.B) γ)
    {M : Finset (Fin 5)} (hM : M.card = 3 ∨ M.card = 5) {x : Fin 5 → ℝ}
    (hx0 : ∀ t, t ∉ M → x t = 0) (hx1 : ∑ t, x t ^ 2 = 1) (hU : Step.UnchangedOn γ M x) :
    (renameChanges (Step.junction Ω h M x hx1)).A2 :=
  renameChanges_A2_of_commutesPerm (Step.junction_commutesPerm Ω hrec hmin h hM hx0 hx1 hU)

/-- The same with the pair's own constraint (one system in place of the other) in the place of
reciprocity: the constraint on the pair gives the constraint on the junction. -/
theorem junction_renameChanges_A2_of_swapChanges {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (Ω : PairState 4)
    (hA2 : ((Ω.description Bool).swapChanges Participant.first Participant.second).A2)
    (hmin : Ω.SmallestSharedMeasurement) (h : IsFrame ((2 : ℂ) • Ω.B) γ)
    {M : Finset (Fin 5)} (hM : M.card = 3 ∨ M.card = 5) {x : Fin 5 → ℝ}
    (hx0 : ∀ t, t ∉ M → x t = 0) (hx1 : ∑ t, x t ^ 2 = 1) (hU : Step.UnchangedOn γ M x) :
    (renameChanges (Step.junction Ω h M x hx1)).A2 :=
  junction_renameChanges_A2 Ω (Ω.reciprocal_of_swapChanges_A2 hA2) hmin h hM hx0 hx1 hU

/-! ## C. The phase of the junction: the change is 'the second system, or the system itself as it was
earlier' -/

noncomputable section

/-- One outcome registered with one of two detectors: the second system (`false`), where its probability is
`pSecond`, or the system itself as it was earlier (`true`), where it is `pEarlier`. -/
def detectorKind (pSecond pEarlier : ℝ) : Kind Bool where
  Context := Unit
  prob _ b := if b then pEarlier else pSecond

/-- The change of the detector from the one to the other. -/
def detectorChange (pSecond pEarlier : ℝ) : (detectorKind pSecond pEarlier).Changes Unit where
  onThings _ := Equiv.boolNot
  onContexts _ := Equiv.refl Unit

end

/-- The change sends the one detector to the other. -/
theorem detectorChange_prob (pSecond pEarlier : ℝ) (b : Bool) :
    (detectorKind pSecond pEarlier).prob ((detectorChange pSecond pEarlier).onContexts () ())
        ((detectorChange pSecond pEarlier).onThings () b) = if b then pSecond else pEarlier := by
  cases b <;> rfl

/-- **The constraint for this change: the outcome has the same probability with both detectors.** -/
theorem detectorChange_A2_iff (pSecond pEarlier : ℝ) :
    (detectorChange pSecond pEarlier).A2 ↔ pSecond = pEarlier := by
  constructor
  · intro h
    have e := h () () true
    rw [detectorChange_prob] at e
    exact e
  · intro h g c b
    cases g
    cases c
    rw [detectorChange_prob]
    cases b
    · exact h.symm
    · exact h

/-- **The two equalities of the library are this constraint, and it fixes the phase.** With the second
system the outcome 'the two ends register the same label' has the probability `retProb 5 δ5 / 10` at five
lines and `retProb 3 δ3 / 8` at three; with the system as it was earlier it has the probability that the
walk gives, `sameOutcome` and `(1/13)/(6 (1 - 1/13))`. The two constraints give `δ5 = δ3 = π` modulo
`2π`. -/
theorem phases_of_detectorChange_A2 (δ5 δ3 : ℝ)
    (h5 : (detectorChange (EndpointWeights.retProb 5 δ5 / 10) (Recurrence.sameOutcome : ℝ)).A2)
    (h3 : (detectorChange (EndpointWeights.retProb 3 δ3 / 8) ((1 / 13) / (6 * (1 - 1 / 13)))).A2) :
    EndpointWeights.retProb 5 δ5 = 9 / 25 ∧ EndpointWeights.retProb 3 δ3 = 1 / 9 ∧
      (∃ k : ℤ, δ5 = Real.pi + 2 * Real.pi * k) ∧ (∃ k : ℤ, δ3 = Real.pi + 2 * Real.pi * k) := by
  rw [detectorChange_A2_iff] at h5 h3
  have e5 : EndpointWeights.retProb 5 δ5 / 10 = 9 / 250 := by
    rw [h5, Recurrence.sameOutcome_eq]
    norm_num
  have e3 : EndpointWeights.retProb 3 δ3 / 8 = 1 / 72 := by
    rw [h3]
    norm_num
  exact EndpointWeights.junction_phases δ5 δ3 e5 e3

/-- **Conversely, at `δ5 = δ3 = π` both constraints hold.** -/
theorem detectorChange_A2_at_pi :
    (detectorChange (EndpointWeights.retProb 5 Real.pi / 10) (Recurrence.sameOutcome : ℝ)).A2 ∧
      (detectorChange (EndpointWeights.retProb 3 Real.pi / 8) ((1 / 13) / (6 * (1 - 1 / 13)))).A2 := by
  rw [detectorChange_A2_iff, detectorChange_A2_iff, Recurrence.sameOutcome_eq,
    (EndpointWeights.retProb_eq_iff 5 (by norm_num) Real.pi).2 ⟨0, by simp⟩,
    (EndpointWeights.retProb_eq_iff 3 (by norm_num) Real.pi).2 ⟨0, by simp⟩]
  constructor <;> norm_num

/-- **The two constraints hold exactly at the phase `π` modulo `2π`.** -/
theorem detectorChange_A2_iff_phases (δ5 δ3 : ℝ) :
    ((detectorChange (EndpointWeights.retProb 5 δ5 / 10) (Recurrence.sameOutcome : ℝ)).A2 ∧
      (detectorChange (EndpointWeights.retProb 3 δ3 / 8) ((1 / 13) / (6 * (1 - 1 / 13)))).A2) ↔
      (∃ k : ℤ, δ5 = Real.pi + 2 * Real.pi * k) ∧ (∃ k : ℤ, δ3 = Real.pi + 2 * Real.pi * k) := by
  constructor
  · rintro ⟨h5, h3⟩
    obtain ⟨-, -, k5, k3⟩ := phases_of_detectorChange_A2 δ5 δ3 h5 h3
    exact ⟨k5, k3⟩
  · rintro ⟨k5, k3⟩
    rw [detectorChange_A2_iff, detectorChange_A2_iff, Recurrence.sameOutcome_eq,
      (EndpointWeights.retProb_eq_iff 5 (by norm_num) δ5).2 k5,
      (EndpointWeights.retProb_eq_iff 3 (by norm_num) δ3).2 k3]
    constructor <;> norm_num

/-- **Where the numbers of the earlier system come from**: the probability `1/13` of a crossing-free
first return (the sum over the lengths, from an arrival at the origin) against the six arrivals of the
reference of a turn. -/
theorem earlierWeight_eq (e : RestEnergy.Turn) {a : Problem.Graph.Flag}
    (ha : a.1 = Problem.Graph.vEmpty) :
    (∑' n, (EndpointWeights.cfCount n a : ℝ) / 4 ^ n) /
        (((Reference.reference e).card : ℝ) * (1 - ∑' n, (EndpointWeights.cfCount n a : ℝ) / 4 ^ n)) =
      (1 / 13) / (6 * (1 - 1 / 13)) := by
  rw [(EndpointWeights.hasSum_crossingFree a ha).tsum_eq, Reference.card_reference]
  norm_num

/-- The two constraints with the numbers of the earlier system in the form that shows where they come
from: they give the phase `π`. -/
theorem phases_of_detectorChange_A2_walk (δ5 δ3 : ℝ) (e : RestEnergy.Turn) {a : Problem.Graph.Flag}
    (ha : a.1 = Problem.Graph.vEmpty)
    (h5 : (detectorChange (EndpointWeights.retProb 5 δ5 / 10) (Recurrence.sameOutcome : ℝ)).A2)
    (h3 : (detectorChange (EndpointWeights.retProb 3 δ3 / 8)
      ((∑' n, (EndpointWeights.cfCount n a : ℝ) / 4 ^ n) /
        (((Reference.reference e).card : ℝ) *
          (1 - ∑' n, (EndpointWeights.cfCount n a : ℝ) / 4 ^ n)))).A2) :
    (∃ k : ℤ, δ5 = Real.pi + 2 * Real.pi * k) ∧ (∃ k : ℤ, δ3 = Real.pi + 2 * Real.pi * k) := by
  rw [earlierWeight_eq e ha] at h3
  obtain ⟨-, -, k5, k3⟩ := phases_of_detectorChange_A2 δ5 δ3 h5 h3
  exact ⟨k5, k3⟩

/-- **The constructed step satisfies the constraint, five lines**, with no phase left to choose: the
weight of a repetition of the step of both systems among ten labels is the walk's `sameOutcome`. -/
theorem step_detectorChange_five {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (Ω : PairState 4)
    (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement) (h : IsFrame ((2 : ℂ) • Ω.B) γ)
    {x : Fin 5 → ℝ} (hx1 : ∑ t, x t ^ 2 = 1) (hU : Step.UnchangedOn γ Finset.univ x) (t : Fin 5) :
    (detectorChange (Step.nextLine Ω h x hx1 t t / 10) (Recurrence.sameOutcome : ℝ)).A2 := by
  rw [detectorChange_A2_iff, Recurrence.sameOutcome_eq,
    Step.nextLine_self Ω hrec hmin h (Or.inr (by simp)) (fun s hs => absurd (Finset.mem_univ s) hs)
      hx1 hU (Finset.mem_univ t), Finset.card_univ, Fintype.card_fin]
  norm_num

/-- **The constructed step satisfies the constraint, three lines**, with the numbers of the earlier
system written as their sources: the crossing-free first returns against the six arrivals of the
reference of a turn `e`. -/
theorem step_detectorChange_three {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (Ω : PairState 4)
    (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement) (h : IsFrame ((2 : ℂ) • Ω.B) γ)
    {M : Finset (Fin 5)} (hM : M.card = 3) {x : Fin 5 → ℝ} (hx0 : ∀ t, t ∉ M → x t = 0)
    (hx1 : ∑ t, x t ^ 2 = 1) (hU : Step.UnchangedOn γ M x) {t : Fin 5} (ht : t ∈ M)
    (e : RestEnergy.Turn) {a : Problem.Graph.Flag} (ha : a.1 = Problem.Graph.vEmpty) :
    (detectorChange (Step.nextLine Ω h x hx1 t t / 8)
      ((∑' n, (EndpointWeights.cfCount n a : ℝ) / 4 ^ n) /
        (((Reference.reference e).card : ℝ) *
          (1 - ∑' n, (EndpointWeights.cfCount n a : ℝ) / 4 ^ n)))).A2 := by
  rw [earlierWeight_eq e ha, detectorChange_A2_iff,
    Step.nextLine_self Ω hrec hmin h (Or.inl hM) hx0 hx1 hU ht, hM]
  norm_num

/-- The same, three lines, with the numbers of the earlier system as numbers. -/
theorem step_detectorChange_three_num {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (Ω : PairState 4)
    (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement) (h : IsFrame ((2 : ℂ) • Ω.B) γ)
    {M : Finset (Fin 5)} (hM : M.card = 3) {x : Fin 5 → ℝ} (hx0 : ∀ t, t ∉ M → x t = 0)
    (hx1 : ∑ t, x t ^ 2 = 1) (hU : Step.UnchangedOn γ M x) {t : Fin 5} (ht : t ∈ M) :
    (detectorChange (Step.nextLine Ω h x hx1 t t / 8) ((1 / 13) / (6 * (1 - 1 / 13)))).A2 := by
  rw [detectorChange_A2_iff, Step.nextLine_self Ω hrec hmin h (Or.inl hM) hx0 hx1 hU ht, hM]
  norm_num

/-- **The return probability at the phase `π` is the weight of a repetition of the constructed step**,
on five and on three lines. -/
theorem retProb_pi_eq_nextLine {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (Ω : PairState 4)
    (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement) (h : IsFrame ((2 : ℂ) • Ω.B) γ)
    {M : Finset (Fin 5)} (hM : M.card = 3 ∨ M.card = 5) {x : Fin 5 → ℝ}
    (hx0 : ∀ t, t ∉ M → x t = 0) (hx1 : ∑ t, x t ^ 2 = 1) (hU : Step.UnchangedOn γ M x)
    {t : Fin 5} (ht : t ∈ M) :
    EndpointWeights.retProb M.card Real.pi = Step.nextLine Ω h x hx1 t t := by
  have h1 : 1 ≤ M.card := by rcases hM with h3 | h5 <;> omega
  have hc : (1 - 2 / (M.card : ℂ)) = ((1 - 2 / (M.card : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.ofReal_natCast]
  rw [Step.nextLine_self Ω hrec hmin h hM hx0 hx1 hU ht, EndpointWeights.retProb,
    EndpointWeights.retAmp_pi M.card h1, hc, Complex.normSq_ofReal, sq]

end ClosedDescription
