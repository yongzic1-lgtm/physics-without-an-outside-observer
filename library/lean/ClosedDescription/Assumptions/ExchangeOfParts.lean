import Mathlib
import ClosedDescription.Assumptions.Assumptions
import ClosedDescription.Unit.Pairing
import ClosedDescription.Assumptions.TwoAssumptions
import ClosedDescription.Unit.SharedRecords

/-!
# What lies outside the domain; the exchange of parts that are indistinguishable alone

The first assumption delimits a domain: two elements of a kind are one when every outcome probability is
the same for both (`Kind.Indistinguishable`). It also delimits what lies outside the domain, that on which
no outcome probability depends: this belongs to the description, not to the things.

* **What lies outside the domain can be rearranged.** A rearrangement of a kind is a bijection under which
  every element is indistinguishable from its image (`Kind.IsRearrangement`). With the measurements left
  as they are it keeps every outcome probability (`Kind.IsRearrangement.prob_eq`), so the family of all
  rearrangements satisfies the constraint of the second assumption (`Kind.rearrangements_A2`). A bijection
  is a rearrangement exactly when it acts on the domain as the identity (`Kind.isRearrangement_iff`); in a
  domain nothing is left to rearrange (`Kind.isRearrangement_iff_eq_refl`); elements that give no response
  are outside the domain together (`Kind.isRearrangement_of_noResponse`).
* **The second assumption, in general.** A closed description has sorts of parts (`Parts`): things of
  one sort that occur in a record (the participants; the lines; the labels), with what a renaming of them
  does to a record. Two parts are indistinguishable alone when their exchange keeps the probability of
  every record in which no part but the first occurs (`Description.AloneIndistinguishable`); the second
  assumption for a sort is that such parts can be exchanged everywhere, every probability kept
  (`Description.A2For`). Judged in the whole description, 'indistinguishable' would make the exchange keep
  every probability by itself; the content is the step from the part alone to the whole. For the
  participants (`participantParts`) 'alone' is 'indistinguishable as detectors'
  (`Description.aloneIndistinguishable_participantParts_iff`), and the assumption is `Description.A2`
  (`Description.A2For_participantParts_iff`). For every sort the exchange of two parts is one change of
  the histories and of their continuations, and the assumption is the constraint for these changes
  (`Description.partsChanges_A2_iff`, `Description.A2For_iff_partsChanges`).
* **The assumption has content.** In the pair of systems with two amplitudes each and the coefficients
  `(1/2) [[1, 1], [i, -i]]` the two participants are indistinguishable alone and cannot be exchanged: the
  first assumption allows the pair and the second excludes it
  (`PairState.exists_alone_not_exchangeInvariant`, `PairState.exists_alone_not_A2For`).
* **The lines and the systems of the pair.** The lines of a frame are a sort of parts of the description
  of what the two systems of a pair register in common (`lineParts`). Every two lines are
  indistinguishable alone (`lineParts_aloneIndistinguishable`), and directly so for a single test of a
  line and for the line applied and then tested (`lineParts_alone_test`, `lineParts_alone_apply_test`);
  the lines can be exchanged everywhere (`sharedDescription_A2For_lineParts`). The two systems are a
  second sort of parts of the same description, and it satisfies the assumption for them as well
  (`sharedDescription_A2For_participantParts`).

Thing: a closed description (no thing yet): what lies outside its domain; its sorts of parts.
Unknown: none.
Uses: `Kind`, `Kind.Indistinguishable`, `Kind.indistinguishable_refl`, `Kind.toPhysical_eq_iff`, `Kind.NoResponse`, `Kind.NoResponse.indistinguishable`, `Description`, `Description.alone`, `Description.exchange`, `Description.exchange_alone`, `Description.detectors`, `Description.states`, `Description.ExchangeInvariant`, `Description.A2` (the first module); `Kind.A1`, `Kind.domain`, `Kind.domain_A1`, `Kind.toPhysical_surjective`, `Kind.Changes`, `Kind.Changes.A2`, `Kind.Changes.toDomain`, `Kind.Changes.toDomain_onThings`, `Description.swapChanges` (`TwoAssumptions`); `Participant`, `PairState`, `PairState.description`, `PairState.detectors_indistinguishable_iff`, `PairState.reciprocal_of_exchangeInvariant`, `PairState.transpose_eq_or_neg` (`Pairing`); `IsPairing`, `IsFrame`; `SharedSetting`, `Direction`, `Direction.rename`, `lineDir`, `lineSum_lineDir`, `renameSetting`, `sharedSign`, `PairState.sharedDescription`, `prob_eq`, `runFrom_cons`, `runFrom_singleton`, `runFrom_zero`, `sharedOp_first_apply`, `sharedOp_second_apply`, `sharedOp_apply_false`, `sharedOp_test_true`, `sharedOp_test_false`, `pairNorm_B`, `pairNorm_zero`, `pairNorm_mul_left`, `IsFrame.line_sq`, `IsFrame.line_unitary`, `IsFrame.B_mul_transpose`, `prob_rename`, `sharedDescription_exchangeInvariant` (`SharedRecords`); Mathlib.
Gives: `Kind.IsRearrangement`, `Kind.IsRearrangement.prob_eq`, `Kind.rearrangements`, `Kind.rearrangements_A2`, `Kind.isRearrangement_iff`, `Kind.rearrangements_toDomain`, `Kind.isRearrangement_iff_eq_refl`, `Kind.domain_isRearrangement_iff`, `Kind.isRearrangement_of_noResponse`, `Kind.isRearrangement_of_moves_noResponse`; `Parts`, `Description.AloneIndistinguishable`, `Description.A2For`, `participantParts`, `participantParts_act_swap`, `Description.aloneIndistinguishable_participantParts_iff`, `Description.A2For_participantParts_iff`, `Description.partsChanges`, `Description.partsChanges_A2_iff`, `Description.A2For_iff_partsChanges`, `Description.partsChanges_participantParts`; `PairState.exists_alone_not_exchangeInvariant`, `PairState.exists_alone_not_A2For`; `lineParts`, `lineParts_aloneIndistinguishable`, `lineParts_alone_test`, `lineParts_alone_apply_test`, `sharedDescription_A2For_lineParts`, `sharedDescription_A2For_participantParts`.
-/

namespace ClosedDescription

universe u v w

/-! ## What the first assumption leaves outside the domain -/

/-- A rearrangement of a kind: a bijection of its elements under which every element stays what it is (it
is indistinguishable from its image). It moves the elements only within what the first assumption leaves
outside the domain. -/
def Kind.IsRearrangement {X : Type u} (K : Kind.{u, v} X) (g : X ≃ X) : Prop :=
  ∀ x, K.Indistinguishable (g x) x

namespace Kind

section Rearrangements

variable {X : Type u}

/-- **With the measurements left as they are, a rearrangement keeps every outcome probability.** -/
theorem IsRearrangement.prob_eq {K : Kind.{u, v} X} {g : X ≃ X} :
    K.IsRearrangement g → ∀ c x, K.prob c (g x) = K.prob c x :=
  fun hg c x => hg x c

variable (K : Kind.{u, v} X)

/-- **All rearrangements of a kind**, each acting on the elements and leaving the measurements alone. -/
def rearrangements : K.Changes {g : X ≃ X // K.IsRearrangement g} where
  onThings g := g.1
  onContexts _ := Equiv.refl K.Context

theorem rearrangements_onThings (g : {g : X ≃ X // K.IsRearrangement g}) :
    K.rearrangements.onThings g = g.1 :=
  rfl

theorem rearrangements_onContexts (g : {g : X ≃ X // K.IsRearrangement g}) :
    K.rearrangements.onContexts g = Equiv.refl K.Context :=
  rfl

/-- **The family of all rearrangements satisfies the constraint of the second assumption.** -/
theorem rearrangements_A2 : K.rearrangements.A2 :=
  fun g c x => IsRearrangement.prob_eq g.2 c x

/-- **A bijection is a rearrangement exactly when it acts on the domain as the identity.** -/
theorem isRearrangement_iff (g : X ≃ X) :
    K.IsRearrangement g ↔ ∀ x, K.toPhysical (g x) = K.toPhysical x :=
  ⟨fun hg x => (K.toPhysical_eq_iff (g x) x).2 (hg x),
    fun hg x => (K.toPhysical_eq_iff (g x) x).1 (hg x)⟩

/-- The family of all rearrangements acts on the domain, and there each of them is the identity. -/
theorem rearrangements_toDomain (g : {g : X ≃ X // K.IsRearrangement g}) :
    (K.rearrangements.toDomain K.rearrangements_A2).onThings g = Equiv.refl K.Physical := by
  ext a
  obtain ⟨x, rfl⟩ := K.toPhysical_surjective a
  rw [Changes.toDomain_onThings, Equiv.refl_apply]
  exact (K.isRearrangement_iff g.1).1 g.2 x

/-- **In a domain nothing is left to rearrange.** -/
theorem isRearrangement_iff_eq_refl (g : X ≃ X) :
    K.A1 → (K.IsRearrangement g ↔ g = Equiv.refl X) := by
  intro hK
  constructor
  · intro hg
    ext x
    exact hK (g x) x (hg x)
  · rintro rfl x
    exact K.indistinguishable_refl x

/-- In the domain of a kind the identity is the only rearrangement. -/
theorem domain_isRearrangement_iff (g : K.Physical ≃ K.Physical) :
    K.domain.IsRearrangement g ↔ g = Equiv.refl K.Physical :=
  K.domain.isRearrangement_iff_eq_refl g K.domain_A1

/-- **Elements that give no response are outside the domain together**: a bijection that moves only
elements that give no response, and carries them to such elements, is a rearrangement. -/
theorem isRearrangement_of_noResponse (vacant : K.Context → ℝ) (g : X ≃ X)
    (hg : ∀ x, g x ≠ x → K.NoResponse vacant x ∧ K.NoResponse vacant (g x)) :
    K.IsRearrangement g := by
  intro x
  by_cases hx : g x = x
  · rw [hx]
    exact K.indistinguishable_refl x
  · obtain ⟨h1, h2⟩ := hg x hx
    exact NoResponse.indistinguishable K h2 h1

/-- A bijection that moves only elements that give no response carries them to such elements: what it
moves, it moves among themselves. -/
theorem noResponse_apply_of_moves (vacant : K.Context → ℝ) (g : X ≃ X)
    (hg : ∀ x, g x ≠ x → K.NoResponse vacant x) (x : X) (hx : g x ≠ x) :
    K.NoResponse vacant (g x) :=
  hg (g x) fun h => hx (g.injective h)

/-- So a bijection that moves only elements that give no response is a rearrangement. -/
theorem isRearrangement_of_moves_noResponse (vacant : K.Context → ℝ) (g : X ≃ X)
    (hg : ∀ x, g x ≠ x → K.NoResponse vacant x) : K.IsRearrangement g :=
  K.isRearrangement_of_noResponse vacant g fun x hx =>
    ⟨hg x hx, K.noResponse_apply_of_moves vacant g hg x hx⟩

end Rearrangements

end Kind

/-! ## Sorts of parts, and the second assumption in general -/

/-- A sort of parts of the records with participants `ι`, settings `S` and readings `O`: things of one
sort that occur in a record (the participants; the lines; the labels), with what a renaming of them does
to a record. -/
structure Parts (ι : Type u) (S : Type v) (O : Type w) (P : Type*) [DecidableEq P] where
  /-- a renaming of the parts, applied to a record -/
  act : Equiv.Perm P → List (ι × S × O) → List (ι × S × O)
  act_one : ∀ h, act 1 h = h
  act_mul : ∀ π σ h, act (π * σ) h = act π (act σ h)
  act_append : ∀ π h w, act π (h ++ w) = act π h ++ act π w
  /-- the parts that occur in a record -/
  supp : List (ι × S × O) → Finset P
  /-- a renaming that fixes every part of a record fixes the record -/
  act_of_fix : ∀ π h, (∀ a ∈ supp h, π a = a) → act π h = h
  /-- a renaming of a record renames the parts that occur in it -/
  supp_act : ∀ (π : Equiv.Perm P) (h : List (ι × S × O)), supp (act π h) = (supp h).image π

section TheAssumption

variable {ι : Type u} {S : Type v} {O : Type w} {P : Type*}

/-- **The first assumption on the parts taken alone.** Two parts are indistinguishable alone when
exchanging them keeps the probability of every record in which no part but the first occurs. -/
def Description.AloneIndistinguishable [Fintype O] (D : Description ι S O) [DecidableEq P]
    (Q : Parts ι S O P) (a b : P) : Prop :=
  ∀ h, Q.supp h ⊆ {a} → D.prob (Q.act (Equiv.swap a b) h) = D.prob h

/-- **The second assumption, in general.** Parts that are indistinguishable alone can be exchanged
everywhere: the exchange keeps the probability of every record. -/
def Description.A2For [Fintype O] (D : Description ι S O) [DecidableEq P] (Q : Parts ι S O P) : Prop :=
  ∀ a b : P, D.AloneIndistinguishable Q a b → ∀ h, D.prob (Q.act (Equiv.swap a b) h) = D.prob h

end TheAssumption

namespace Parts

variable {ι : Type u} {S : Type v} {O : Type w} {P : Type*} [DecidableEq P] (Q : Parts ι S O P)

/-- A renaming leaves the empty record empty. -/
theorem act_nil (π : Equiv.Perm P) : Q.act π [] = [] := by
  have h := Q.act_append π [] []
  rw [List.nil_append] at h
  have hl := congrArg List.length h
  rw [List.length_append] at hl
  exact List.eq_nil_of_length_eq_zero (by omega)

/-- The exchange of two parts is its own inverse. -/
theorem act_swap_swap (a b : P) (h : List (ι × S × O)) :
    Q.act (Equiv.swap a b) (Q.act (Equiv.swap a b) h) = h := by
  rw [← Q.act_mul, Equiv.swap_mul_self, Q.act_one]

/-- The exchange of two parts as a bijection of the records, its own inverse. -/
def swapEquiv (a b : P) : List (ι × S × O) ≃ List (ι × S × O) where
  toFun := Q.act (Equiv.swap a b)
  invFun := Q.act (Equiv.swap a b)
  left_inv := Q.act_swap_swap a b
  right_inv := Q.act_swap_swap a b

theorem swapEquiv_apply (a b : P) (h : List (ι × S × O)) :
    Q.swapEquiv a b h = Q.act (Equiv.swap a b) h :=
  rfl

end Parts

/-- **The participants as a sort of parts.** A renaming of the participants acts on a record by renaming
the participant of every operation; the parts that occur in a record are the participants of its
operations. -/
def participantParts {ι : Type u} {S : Type v} {O : Type w} [DecidableEq ι] : Parts ι S O ι where
  act π h := h.map fun x => (π x.1, x.2)
  act_one h := by
    show (h.map fun x => ((1 : Equiv.Perm ι) x.1, x.2)) = h
    simp
  act_mul π σ h := by
    show (h.map fun x => ((π * σ) x.1, x.2)) = (h.map fun x => (σ x.1, x.2)).map fun x => (π x.1, x.2)
    rw [List.map_map]
    exact List.map_congr_left fun x _ => rfl
  act_append π h w := by
    show ((h ++ w).map fun x => (π x.1, x.2)) =
      (h.map fun x => (π x.1, x.2)) ++ w.map fun x => (π x.1, x.2)
    rw [List.map_append]
  supp h := (h.map fun x => x.1).toFinset
  act_of_fix π h hfix := by
    show (h.map fun x => (π x.1, x.2)) = h
    conv_rhs => rw [← List.map_id h]
    refine List.map_congr_left fun x hx => ?_
    have hmem : x.1 ∈ (h.map fun x => x.1).toFinset :=
      List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, rfl⟩)
    exact Prod.ext (hfix x.1 hmem) rfl
  supp_act π h := by
    show ((h.map fun x => (π x.1, x.2)).map fun x => x.1).toFinset = (h.map fun x => x.1).toFinset.image π
    ext a
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨b, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨(π x.1, x.2), ⟨x, hx, rfl⟩, rfl⟩

/-- **The exchange of two participants is that of the first module.** -/
theorem participantParts_act_swap {ι : Type u} {S : Type v} {O : Type w} [DecidableEq ι] (a b : ι)
    (h : List (ι × S × O)) : participantParts.act (Equiv.swap a b) h = Description.exchange a b h :=
  rfl

namespace Description

section Alone

variable {ι : Type u} {S : Type v} {O : Type w} [DecidableEq ι]

/-- In the record of one participant alone no other participant occurs. -/
theorem supp_alone_subset (a : ι) (l : List (S × O)) :
    (participantParts : Parts ι S O ι).supp (alone a l) ⊆ {a} := by
  intro x hx
  have hx' : x ∈ ((alone a l).map fun y => y.1).toFinset := hx
  rw [List.mem_toFinset, List.mem_map] at hx'
  obtain ⟨y, hy, rfl⟩ := hx'
  unfold alone at hy
  rw [List.mem_map] at hy
  obtain ⟨z, -, rfl⟩ := hy
  exact Finset.mem_singleton_self a

/-- **A record in which no participant but `a` occurs is the record of `a` alone.** -/
theorem eq_alone_of_supp_subset {a : ι} {h : List (ι × S × O)}
    (hs : (participantParts : Parts ι S O ι).supp h ⊆ {a}) : h = alone a (h.map fun x => x.2) := by
  have key : ∀ x ∈ h, x.1 = a := by
    intro x hx
    have hmem : x.1 ∈ (participantParts : Parts ι S O ι).supp h :=
      List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, rfl⟩)
    exact Finset.mem_singleton.1 (hs hmem)
  have e : (h.map fun x => x.2).map (fun y => (a, y)) = h := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id h]
    refine List.map_congr_left fun x hx => ?_
    exact Prod.ext (key x hx).symm rfl
  exact e.symm

end Alone

section Participants

variable {ι : Type u} {S : Type v} {O : Type w} [Fintype O] [DecidableEq ι] (D : Description ι S O)

/-- **Alone.** Two participants are indistinguishable alone exactly when they are indistinguishable as
detectors: a record in which only `a` occurs is the record of `a` alone. -/
theorem aloneIndistinguishable_participantParts_iff (a b : ι) :
    D.AloneIndistinguishable participantParts a b ↔ D.detectors.Indistinguishable a b := by
  constructor
  · intro H
    show ∀ l : List (S × O), D.prob (alone a l) = D.prob (alone b l)
    intro l
    have h1 := H (alone a l) (supp_alone_subset a l)
    rw [participantParts_act_swap, exchange_alone] at h1
    exact h1.symm
  · intro H h hs
    rw [participantParts_act_swap, eq_alone_of_supp_subset hs, exchange_alone]
    exact (H _).symm

/-- **The first module's A2 is the second assumption for the participants.** -/
theorem A2For_participantParts_iff : D.A2For participantParts ↔ D.A2 := by
  constructor
  · intro H a b hab h
    have h1 := H a b ((D.aloneIndistinguishable_participantParts_iff a b).2 hab) h
    rwa [participantParts_act_swap] at h1
  · intro H a b hab h
    rw [participantParts_act_swap]
    exact H a b ((D.aloneIndistinguishable_participantParts_iff a b).1 hab) h

end Participants

section Changes

variable {ι : Type u} {S : Type v} {O : Type w} [Fintype O] {P : Type*} [DecidableEq P]
  (D : Description ι S O)

/-- **The exchange of two parts as a change of the histories and of their continuations**: both are
renamed by the exchange, which is its own inverse. -/
def partsChanges (Q : Parts ι S O P) (a b : P) : D.states.Changes Unit where
  onThings _ := Q.swapEquiv a b
  onContexts _ := (Q.swapEquiv a b : List (ι × S × O) ≃ List (ι × S × O))

theorem partsChanges_onThings (Q : Parts ι S O P) (a b : P) (h : List (ι × S × O)) :
    (D.partsChanges Q a b).onThings () h = Q.act (Equiv.swap a b) h :=
  rfl

/-- **The constraint for the exchange of two parts** is that the exchange keeps the probability of every
record. -/
theorem partsChanges_A2_iff (Q : Parts ι S O P) (a b : P) :
    (D.partsChanges Q a b).A2 ↔ ∀ h, D.prob (Q.act (Equiv.swap a b) h) = D.prob h := by
  constructor
  · intro hA h
    have h1 : D.prob (Q.act (Equiv.swap a b) h ++ Q.act (Equiv.swap a b) []) = D.prob (h ++ []) :=
      hA () ([] : List (ι × S × O)) h
    rwa [Q.act_nil, List.append_nil, List.append_nil] at h1
  · intro H
    show ∀ (_ : Unit) (w h : List (ι × S × O)),
      D.prob (Q.act (Equiv.swap a b) h ++ Q.act (Equiv.swap a b) w) = D.prob (h ++ w)
    intro _ w h
    rw [← Q.act_append]
    exact H (h ++ w)

/-- **The second assumption for a sort of parts is the constraint** for the exchanges of two parts that
are indistinguishable alone. -/
theorem A2For_iff_partsChanges (Q : Parts ι S O P) :
    D.A2For Q ↔ ∀ a b, D.AloneIndistinguishable Q a b → (D.partsChanges Q a b).A2 :=
  ⟨fun H a b hab => (D.partsChanges_A2_iff Q a b).2 (H a b hab),
    fun H a b hab => (D.partsChanges_A2_iff Q a b).1 (H a b hab)⟩

/-- For the participants the change is one participant in place of another. -/
theorem partsChanges_participantParts [DecidableEq ι] (a b : ι) :
    D.partsChanges participantParts a b = D.swapChanges a b :=
  rfl

end Changes

end Description

/-! ## The second assumption has content: a pair that the first allows and the second excludes -/

namespace PairState

open Matrix

/-- The matrix `[[1, 1], [i, -i]]`. -/
noncomputable def exampleMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 1; Complex.I, -Complex.I]

theorem exampleMatrix_mul_conjTranspose :
    exampleMatrix * exampleMatrixᴴ = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exampleMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.ext_iff] <;> norm_num

theorem exampleMatrix_conjTranspose_mul :
    exampleMatrixᴴ * exampleMatrix = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exampleMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.ext_iff] <;> norm_num

/-- The coefficients `(1/2) [[1, 1], [i, -i]]`. -/
noncomputable def exampleCoefficients : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • exampleMatrix

theorem star_half_complex : star (1 / 2 : ℂ) = 1 / 2 := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
  exact Complex.conj_ofReal _

/-- The first marginal is `1/2`. -/
theorem exampleCoefficients_mul_conjTranspose :
    exampleCoefficients * exampleCoefficientsᴴ = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  unfold exampleCoefficients
  rw [Matrix.conjTranspose_smul, star_half_complex, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    exampleMatrix_mul_conjTranspose, smul_smul]
  norm_num

/-- The second marginal is `1/2`. -/
theorem exampleCoefficients_conjTranspose_mul :
    exampleCoefficientsᴴ * exampleCoefficients = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  unfold exampleCoefficients
  rw [Matrix.conjTranspose_smul, star_half_complex, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    exampleMatrix_conjTranspose_mul, smul_smul]
  norm_num

/-- The pair of systems with these coefficients. -/
noncomputable def examplePair : PairState 2 where
  B := exampleCoefficients
  normalized := by
    rw [exampleCoefficients_mul_conjTranspose, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    norm_num

/-- **The first assumption allows the exchange**: the two systems are indistinguishable as detectors (the
two marginals are equal). -/
theorem examplePair_detectors :
    (examplePair.description Bool).detectors.Indistinguishable Participant.first Participant.second := by
  rw [detectors_indistinguishable_iff]
  show exampleCoefficients * exampleCoefficientsᴴ = (exampleCoefficientsᴴ * exampleCoefficients)ᵀ
  rw [exampleCoefficients_mul_conjTranspose, exampleCoefficients_conjTranspose_mul, Matrix.transpose_smul,
    Matrix.transpose_one]

/-- The coefficients are neither symmetric nor antisymmetric. -/
theorem examplePair_transpose :
    ¬ (examplePair.Bᵀ = examplePair.B ∨ examplePair.Bᵀ = -examplePair.B) := by
  rintro (h | h)
  · have e : examplePair.B 1 0 = examplePair.B 0 1 := by
      have := congrFun (congrFun h 0) 1
      rwa [Matrix.transpose_apply] at this
    have e2 : (1 / 2 : ℂ) * Complex.I = 1 / 2 := by
      simpa [examplePair, exampleCoefficients, exampleMatrix] using e
    have e3 : Complex.I = 1 := by linear_combination 2 * e2
    have e4 := Complex.I_mul_I
    rw [e3] at e4
    norm_num at e4
  · have e : examplePair.B 0 0 = -examplePair.B 0 0 := by
      have := congrFun (congrFun h 0) 0
      rwa [Matrix.transpose_apply, Matrix.neg_apply] at this
    have e2 : (1 / 2 : ℂ) = -(1 / 2) := by
      simpa [examplePair, exampleCoefficients, exampleMatrix] using e
    norm_num at e2

/-- **The second assumption excludes it**: the exchange of the two systems does not keep every
probability. -/
theorem examplePair_not_exchangeInvariant :
    ¬ (examplePair.description Bool).ExchangeInvariant Participant.first Participant.second := fun h =>
  examplePair_transpose (examplePair.transpose_eq_or_neg (examplePair.reciprocal_of_exchangeInvariant h))

/-- **There is a pair of systems whose two participants are indistinguishable alone and cannot be
exchanged.** -/
theorem exists_alone_not_exchangeInvariant : ∃ Ω : PairState 2,
    (Ω.description Bool).detectors.Indistinguishable Participant.first Participant.second ∧
      ¬ (Ω.description Bool).ExchangeInvariant Participant.first Participant.second :=
  ⟨examplePair, examplePair_detectors, examplePair_not_exchangeInvariant⟩

/-- The description of that pair does not satisfy the second assumption for its participants. -/
theorem examplePair_not_A2For : ¬ (examplePair.description Bool).A2For participantParts := by
  rw [Description.A2For_participantParts_iff]
  exact fun h => examplePair_not_exchangeInvariant (h _ _ examplePair_detectors)

/-- **Hence the second assumption has content**: a pair that the first assumption allows and the second
excludes. -/
theorem exists_alone_not_A2For : ∃ Ω : PairState 2,
    (Ω.description Bool).detectors.Indistinguishable Participant.first Participant.second ∧
      ¬ (Ω.description Bool).A2For participantParts :=
  ⟨examplePair, examplePair_detectors, examplePair_not_A2For⟩

end PairState

/-! ## The lines of the pair are a sort of parts -/

/-- The lines that occur in a setting: for the application of a direction the lines with a coefficient
that is not zero; for the test of a line, that line. -/
noncomputable def settingLines : SharedSetting → Finset (Fin 5)
  | SharedSetting.apply x => Finset.univ.filter fun t => x.1 t ≠ 0
  | SharedSetting.test s => {s}

/-- The lines that occur in a record: all the lines of its settings. -/
noncomputable def recordLines : List (Participant × SharedSetting × Bool) → Finset (Fin 5)
  | [] => ∅
  | a :: h => settingLines a.2.1 ∪ recordLines h

theorem Direction.rename_one (x : Direction) : x.rename 1 = x := by
  apply Subtype.ext
  rfl

theorem renameSetting_one (s : SharedSetting) : renameSetting 1 s = s := by
  cases s with
  | apply x => exact congrArg SharedSetting.apply (Direction.rename_one x)
  | test s => rfl

theorem renameSetting_mul (π σ : Equiv.Perm (Fin 5)) (s : SharedSetting) :
    renameSetting (π * σ) s = renameSetting π (renameSetting σ s) := by
  cases s with
  | apply x => exact congrArg SharedSetting.apply (Subtype.ext rfl)
  | test s => rfl

/-- A renaming of the lines that fixes every line with a coefficient that is not zero fixes the
direction. -/
theorem Direction.rename_eq_of_fix (π : Equiv.Perm (Fin 5)) (x : Direction)
    (h : ∀ t, x.1 t ≠ 0 → π t = t) : x.rename π = x := by
  apply Subtype.ext
  funext t
  show x.1 (π.symm t) = x.1 t
  by_cases ht : x.1 t = 0
  · by_contra hne
    have h1 : x.1 (π.symm t) ≠ 0 := fun h0 => hne (h0.trans ht.symm)
    have h2 := h _ h1
    rw [Equiv.apply_symm_apply] at h2
    rw [← h2] at h1
    exact h1 ht
  · have h2 : π.symm t = t := by
      rw [Equiv.symm_apply_eq]
      exact (h t ht).symm
    rw [h2]

theorem renameSetting_eq_of_fix (π : Equiv.Perm (Fin 5)) (s : SharedSetting)
    (h : ∀ t ∈ settingLines s, π t = t) : renameSetting π s = s := by
  cases s with
  | apply x =>
    show SharedSetting.apply (x.rename π) = SharedSetting.apply x
    rw [Direction.rename_eq_of_fix π x fun t ht => h t (Finset.mem_filter.2 ⟨Finset.mem_univ t, ht⟩)]
  | test s =>
    show SharedSetting.test (π s) = SharedSetting.test s
    rw [h s (Finset.mem_singleton_self s)]

theorem renameRecord_eq_of_fix (π : Equiv.Perm (Fin 5)) (h : List (Participant × SharedSetting × Bool))
    (hfix : ∀ t ∈ recordLines h, π t = t) :
    (h.map fun a => (a.1, renameSetting π a.2.1, a.2.2)) = h := by
  induction h with
  | nil => rfl
  | cons a h ih =>
    have h1 : ∀ t ∈ settingLines a.2.1, π t = t := fun t ht =>
      hfix t (Finset.mem_union_left _ ht)
    have h2 : ∀ t ∈ recordLines h, π t = t := fun t ht =>
      hfix t (Finset.mem_union_right _ ht)
    simp only [List.map_cons, ih h2, renameSetting_eq_of_fix π a.2.1 h1, Prod.mk.eta]

/-- **The lines of the pair as a sort of parts.** A renaming of the lines acts on a record by renaming
the lines in every setting; the lines that occur in a record are those of its settings. -/
noncomputable def lineParts : Parts Participant SharedSetting Bool (Fin 5) where
  act π h := h.map fun a => (a.1, renameSetting π a.2.1, a.2.2)
  act_one h := by
    show (h.map fun a => (a.1, renameSetting 1 a.2.1, a.2.2)) = h
    conv_rhs => rw [← List.map_id h]
    refine List.map_congr_left fun a _ => ?_
    exact Prod.ext rfl (Prod.ext (renameSetting_one _) rfl)
  act_mul π σ h := by
    show (h.map fun a => (a.1, renameSetting (π * σ) a.2.1, a.2.2)) =
      (h.map fun a => (a.1, renameSetting σ a.2.1, a.2.2)).map fun a => (a.1, renameSetting π a.2.1, a.2.2)
    rw [List.map_map]
    refine List.map_congr_left fun a _ => ?_
    show (a.1, renameSetting (π * σ) a.2.1, a.2.2) = (a.1, renameSetting π (renameSetting σ a.2.1), a.2.2)
    rw [renameSetting_mul]
  act_append π h w := by
    show ((h ++ w).map fun a => (a.1, renameSetting π a.2.1, a.2.2)) =
      (h.map fun a => (a.1, renameSetting π a.2.1, a.2.2)) ++
        w.map fun a => (a.1, renameSetting π a.2.1, a.2.2)
    rw [List.map_append]
  supp := recordLines
  act_of_fix π h hfix := renameRecord_eq_of_fix π h hfix
  supp_act π h := by
    show recordLines (h.map fun a => (a.1, renameSetting π a.2.1, a.2.2)) = (recordLines h).image π
    have hs : ∀ s : SharedSetting, settingLines (renameSetting π s) = (settingLines s).image π := by
      intro s
      cases s with
      | apply x =>
        ext t
        simp only [renameSetting, settingLines, Direction.rename, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_image, Function.comp_apply]
        constructor
        · intro ht
          exact ⟨π.symm t, ht, Equiv.apply_symm_apply π t⟩
        · rintro ⟨u, hu, rfl⟩
          rwa [Equiv.symm_apply_apply]
      | test s =>
        show ({π s} : Finset (Fin 5)) = ({s} : Finset (Fin 5)).image π
        rw [Finset.image_singleton]
    induction h with
    | nil => exact (Finset.image_empty _).symm
    | cons x h ih =>
      show settingLines (renameSetting π x.2.1) ∪
          recordLines (h.map fun a => (a.1, renameSetting π a.2.1, a.2.2)) =
        (settingLines x.2.1 ∪ recordLines h).image π
      rw [Finset.image_union, hs, ih]

section Lines

variable {Ω : PairState 4} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-- **Every two lines are indistinguishable alone.** -/
theorem lineParts_aloneIndistinguishable (hJ : IsPairing ((2 : ℂ) • Ω.B))
    (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (a b : Fin 5) :
    (Ω.sharedDescription γ hγ).AloneIndistinguishable lineParts a b :=
  fun h _ => prob_rename hJ hγ (Equiv.swap a b) h

/-- **The lines can be exchanged everywhere**: the description of what the two systems of a pair
register in common satisfies the second assumption for its lines. -/
theorem sharedDescription_A2For_lineParts (hJ : IsPairing ((2 : ℂ) • Ω.B))
    (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) : (Ω.sharedDescription γ hγ).A2For lineParts :=
  fun a b _ h => prob_rename hJ hγ (Equiv.swap a b) h

/-! ### 'Alone' directly: a single test of a line; the line applied and then tested -/

/-- On the pair the shared sign of a line keeps the coefficients. -/
theorem sharedSign_pair (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (s : Fin 5) : sharedSign γ s Ω.B = Ω.B := by
  unfold sharedSign
  rw [Matrix.mul_assoc, hγ.B_mul_transpose s, ← Matrix.mul_assoc, hγ.line_sq s, Matrix.one_mul]

/-- After the line applied at one end the shared sign of the same line keeps the coefficients. -/
theorem sharedSign_line_pair (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (s : Fin 5) :
    sharedSign γ s (γ s * Ω.B) = γ s * Ω.B := by
  unfold sharedSign
  rw [← Matrix.mul_assoc, hγ.line_sq s, Matrix.one_mul, hγ.B_mul_transpose s]

theorem half_smul_add_self (X : Matrix (Fin 4) (Fin 4) ℂ) : (1 / 2 : ℂ) • (X + X) = X := by
  module

/-- The line applied at either end gives the coefficients `γ_s B`. -/
theorem sharedOp_lineDir_pair (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (p : Participant) (s : Fin 5) :
    sharedOp γ (p, SharedSetting.apply (lineDir s), true) Ω.B = γ s * Ω.B := by
  cases p with
  | first => rw [sharedOp_first_apply, lineSum_lineDir]
  | second => rw [sharedOp_second_apply, lineSum_lineDir, hγ.B_mul_transpose s]

/-- A single test of a line: the two systems agree with certainty. -/
theorem prob_test_true (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (p : Participant) (s : Fin 5) :
    (Ω.sharedDescription γ hγ).prob [(p, SharedSetting.test s, true)] = 1 := by
  rw [prob_eq, runFrom_singleton, sharedOp_test_true, sharedSign_pair hγ s, half_smul_add_self,
    pairNorm_B]

theorem prob_test_false (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (p : Participant) (s : Fin 5) :
    (Ω.sharedDescription γ hγ).prob [(p, SharedSetting.test s, false)] = 0 := by
  rw [prob_eq, runFrom_singleton, sharedOp_test_false, sharedSign_pair hγ s, sub_self, smul_zero,
    pairNorm_zero]

/-- The line applied once and then tested: the two systems agree with certainty. -/
theorem prob_apply_test_true (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (p q : Participant) (s : Fin 5) :
    (Ω.sharedDescription γ hγ).prob
      [(p, SharedSetting.apply (lineDir s), true), (q, SharedSetting.test s, true)] = 1 := by
  rw [prob_eq, runFrom_cons, runFrom_singleton, sharedOp_lineDir_pair hγ p s, sharedOp_test_true,
    sharedSign_line_pair hγ s, half_smul_add_self, pairNorm_mul_left _ _ (hγ.line_unitary s), pairNorm_B]

theorem prob_apply_test_false (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (p q : Participant) (s : Fin 5) :
    (Ω.sharedDescription γ hγ).prob
      [(p, SharedSetting.apply (lineDir s), true), (q, SharedSetting.test s, false)] = 0 := by
  rw [prob_eq, runFrom_cons, runFrom_singleton, sharedOp_lineDir_pair hγ p s, sharedOp_test_false,
    sharedSign_line_pair hγ s, sub_self, smul_zero, pairNorm_zero]

/-- The application with the reading that does not occur has the probability zero, with whatever
follows. -/
theorem prob_apply_false_test (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (p q : Participant) (x : Direction)
    (s : Fin 5) (r : Bool) :
    (Ω.sharedDescription γ hγ).prob [(p, SharedSetting.apply x, false), (q, SharedSetting.test s, r)] =
      0 := by
  rw [prob_eq, runFrom_cons, sharedOp_apply_false, runFrom_zero, pairNorm_zero]

/-- The direction of the line `a` renamed by the exchange of `a` and `b` is that of the line `b`. -/
theorem lineDir_rename_swap (a b : Fin 5) : (lineDir a).rename (Equiv.swap a b) = lineDir b := by
  apply Subtype.ext
  funext t
  show (Pi.single a 1 : Fin 5 → ℝ) ((Equiv.swap a b).symm t) = (Pi.single b 1 : Fin 5 → ℝ) t
  rw [Equiv.symm_swap]
  simp only [Pi.single_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]

theorem settingLines_lineDir (a : Fin 5) : settingLines (SharedSetting.apply (lineDir a)) = {a} := by
  ext t
  show t ∈ Finset.univ.filter (fun t => (Pi.single a 1 : Fin 5 → ℝ) t ≠ 0) ↔ t ∈ ({a} : Finset (Fin 5))
  rw [Finset.mem_filter, Finset.mem_singleton]
  by_cases h : t = a
  · subst h
    simp
  · simp [h]

/-- In a single test of the line `a` the line `a` alone occurs. -/
theorem lineParts_supp_test (a : Fin 5) (p : Participant) (r : Bool) :
    lineParts.supp [(p, SharedSetting.test a, r)] = {a} :=
  Finset.union_empty ({a} : Finset (Fin 5))

/-- In the line `a` applied and then tested the line `a` alone occurs. -/
theorem lineParts_supp_apply_test (a : Fin 5) (p q : Participant) (c r : Bool) :
    lineParts.supp [(p, SharedSetting.apply (lineDir a), c), (q, SharedSetting.test a, r)] = {a} := by
  show settingLines (SharedSetting.apply (lineDir a)) ∪ (settingLines (SharedSetting.test a) ∪ ∅) = {a}
  rw [settingLines_lineDir, Finset.union_empty]
  exact Finset.union_self ({a} : Finset (Fin 5))

theorem lineParts_act_test (a b : Fin 5) (p : Participant) (r : Bool) :
    lineParts.act (Equiv.swap a b) [(p, SharedSetting.test a, r)] = [(p, SharedSetting.test b, r)] := by
  show [(p, SharedSetting.test (Equiv.swap a b a), r)] = _
  rw [Equiv.swap_apply_left]

theorem lineParts_act_apply_test (a b : Fin 5) (p q : Participant) (c r : Bool) :
    lineParts.act (Equiv.swap a b)
        [(p, SharedSetting.apply (lineDir a), c), (q, SharedSetting.test a, r)] =
      [(p, SharedSetting.apply (lineDir b), c), (q, SharedSetting.test b, r)] := by
  show [(p, SharedSetting.apply ((lineDir a).rename (Equiv.swap a b)), c),
      (q, SharedSetting.test (Equiv.swap a b a), r)] = _
  rw [lineDir_rename_swap, Equiv.swap_apply_left]

/-- **Alone, directly: a single test.** The exchange of two lines keeps the probability of a single
test of the first, computed on both sides. -/
theorem lineParts_alone_test (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (a b : Fin 5) (p : Participant) (r : Bool) :
    (Ω.sharedDescription γ hγ).prob (lineParts.act (Equiv.swap a b) [(p, SharedSetting.test a, r)]) =
      (Ω.sharedDescription γ hγ).prob [(p, SharedSetting.test a, r)] := by
  rw [lineParts_act_test]
  cases r
  · rw [prob_test_false hγ, prob_test_false hγ]
  · rw [prob_test_true hγ, prob_test_true hγ]

/-- **Alone, directly: the line applied once and then tested.** -/
theorem lineParts_alone_apply_test (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (a b : Fin 5) (p q : Participant)
    (c r : Bool) :
    (Ω.sharedDescription γ hγ).prob (lineParts.act (Equiv.swap a b)
        [(p, SharedSetting.apply (lineDir a), c), (q, SharedSetting.test a, r)]) =
      (Ω.sharedDescription γ hγ).prob
        [(p, SharedSetting.apply (lineDir a), c), (q, SharedSetting.test a, r)] := by
  rw [lineParts_act_apply_test]
  cases c
  · rw [prob_apply_false_test hγ, prob_apply_false_test hγ]
  · cases r
    · rw [prob_apply_test_false hγ, prob_apply_test_false hγ]
    · rw [prob_apply_test_true hγ, prob_apply_test_true hγ]

/-! ### The two systems: a second sort of parts of the same description -/

/-- **The two systems can be exchanged as well**: the same description satisfies the second assumption
for its participants. -/
theorem sharedDescription_A2For_participantParts (hJ : IsPairing ((2 : ℂ) • Ω.B))
    (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) : (Ω.sharedDescription γ hγ).A2For participantParts := by
  intro a b _ h
  rw [participantParts_act_swap]
  cases a <;> cases b
  · simp [Description.exchange]
  · exact sharedDescription_exchangeInvariant hJ hγ h
  · rw [show Description.exchange Participant.second Participant.first h =
        Description.exchange Participant.first Participant.second h by
      unfold Description.exchange
      rw [Equiv.swap_comm]]
    exact sharedDescription_exchangeInvariant hJ hγ h
  · simp [Description.exchange]

end Lines

end ClosedDescription
