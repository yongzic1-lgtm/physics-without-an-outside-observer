import Mathlib
import Problem.Graph
import Problem.System
import ClosedDescription.Assumptions.Assumptions
import ClosedDescription.Assumptions.TwoAssumptions
import ClosedDescription.Assumptions.ExchangeOfParts
import ClosedDescription.Ends.EndpointWeights.Labels
import ClosedDescription.Ends.EndpointWeights.Junction
import ClosedDescription.History.Recurrence

/-!
# The unresolved end: what the two ends of a return register

At an end of a return one thing is read: a label among `n` labels. A state of the end is a complex
`n × n` matrix, and the probability of the label `y` is the real part of its diagonal entry (`labels`).

* **The domain of an end.** Two states are one element of what exists exactly when every label has the
  same probability in both (`labels_indistinguishable_iff`): the domain is the real diagonal. What lies
  outside it (the entries off the diagonal, the imaginary parts on it, the sign of the state of each label)
  can be changed at will: such a change is a rearrangement (`labels_isRearrangement_iff`,
  `signFlip_isRearrangement`, `addRight_isRearrangement_iff`).
* **The labels are alike.** A renaming of the labels, acting on the states and on the label that is read,
  keeps every probability: the second assumption holds for this family (`labelChanges_A2`), which therefore
  acts on the domain.
* **The unresolved end.** In the domain a state is kept by every renaming exactly when all its labels have
  the same probability (`fixed_iff`). With the total weight `a` every label then has `a / n` (`fixed_diag`),
  and the state is, in the domain, the uniform end `(a / n) 1` (`fixed_indistinguishable_uniformEnd`), which
  every renaming keeps (`uniformEnd_fixed`): in the domain there is exactly one such element for each total
  weight (`existsUnique_fixed`). As matrices the renamings keep more: the uniform superposition `J/n`
  and the uniform state `1/n` differ for `n ≥ 2`, both are kept, and in the domain they are one
  (`uniformSuperposition_and_uniformState`); the uniform state is the uniform end of total one
  (`uniformState_eq_uniformEnd`).
* **At two lines the uniform end is a law of records of the walk.** From a stationary arrival of the layer
  of the ten two-line outcomes, the next change of line (the law `B/4` of the next arrival, `next_arrival`)
  reaches each two-line outcome with `3/50`, each four-line outcome with `2/25` and the empty outcome never;
  every arrival goes somewhere (`destWeight_two`, `destWeight_four`, `destWeight_empty`, `sum_destWeight`).
  The ten weights add up to `3/5`, the return modulus of five lines, and their squares to the probability
  of the same outcome (`sum_destWeight_two`, `sameOutcome_eq_sum_sq`); each is the diagonal entry of the
  uniform end of ten labels with that modulus (`uniformEnd_eq_destWeight`, `retModulus_eq_sum_destWeight`).
* **The numbers of labels are counts on the sixteen outcomes.** Ten outcomes have two lines; for every
  three lines the outcomes show eight patterns on them, each pattern on two outcomes (`card_two_lines`,
  `patterns_three`).

Thing: one end of a return, with its labels; the walk from the layer of the two-line outcomes.
Unknown: the state of an unresolved end; the law of the next outcome.
Uses: `Kind`, `Kind.Indistinguishable`, `Kind.Physical`, `Kind.toPhysical`, `Kind.toPhysical_eq_iff`, `Kind.IsPhysical.lift` (the first module); `Kind.toPhysical_surjective`, `Kind.Changes`, `Kind.Changes.A2`, `Kind.Changes.toDomain`, `Kind.Changes.toDomain_onThings`, `Kind.Changes.Fixed` (`TwoAssumptions`); `Kind.IsRearrangement` (`ExchangeOfParts`); `EndpointWeights.uniformEnd` (`EndpointWeights.Labels`); `EndpointWeights.retModulus`, `EndpointWeights.retModulus_values` (`EndpointWeights.Junction`); `Recurrence.sameOutcome`, `Recurrence.sameOutcome_eq` (`Recurrence`); `Vtx`, `Flag`, `B`, `column_sums`, `vEmpty` (`Problem.Graph`); `Problem.System.over2`, `Problem.System.card_over2`, `Problem.System.arrive`, `Problem.System.arrive_eq`, `Problem.System.card_two_sets` (`Problem.System`); Mathlib (matrices, permutations, units of the integers, finite sums).
Gives: `labels`, `labelChanges`, `signFlip`; `labels_indistinguishable_iff`; `labels_isRearrangement_iff`, `signFlip_isRearrangement`; `labelChanges_A2`; `fixed_iff`, `fixed_diag`, `fixed_indistinguishable_uniformEnd`, `uniformEnd_fixed`, `unresolved_end`, `totalWeight`, `existsUnique_fixed`; `uniformSuperposition_and_uniformState`; `destWeight`, `destWeight_two`, `destWeight_four`, `destWeight_empty`, `sum_destWeight`; `sum_destWeight_two`, `sameOutcome_eq_sum_sq`, `uniformEnd_eq_destWeight`, `retModulus_eq_sum_destWeight`; `card_two_lines`, `patterns_three`.
-/

namespace ClosedDescription.EndStates

open Problem.Graph

noncomputable section

/-! ## A. The domain of an end, and the state that every renaming keeps -/

/-- An end with `n` labels: its states, and the one thing that is read at it, a label. -/
def labels (n : ℕ) : Kind (Matrix (Fin n) (Fin n) ℂ) where
  Context := Fin n
  prob y ρ := (ρ y y).re

/-- The renamings of the labels, on a state and on the label that is read. On a state `π` acts by
`ρ ↦ ρ.submatrix π.symm π.symm` (the entry `(π i, π j)` of the image is the entry `(i, j)` of `ρ`), with the
inverse `ρ ↦ ρ.submatrix π π`. -/
def labelChanges (n : ℕ) : (labels n).Changes (Equiv.Perm (Fin n)) where
  onThings π :=
    { toFun := fun ρ => ρ.submatrix π.symm π.symm
      invFun := fun ρ => ρ.submatrix π π
      left_inv := fun ρ => by
        ext i j
        simp
      right_inv := fun ρ => by
        ext i j
        simp }
  onContexts π := π

theorem labelChanges_onThings (n : ℕ) (π : Equiv.Perm (Fin n)) (ρ : Matrix (Fin n) (Fin n) ℂ) :
    (labelChanges n).onThings π ρ = ρ.submatrix π.symm π.symm :=
  rfl

/-- A sign squares to one. -/
theorem units_cast_mul_self (u : ℤˣ) : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- The change of the signs of the states of the labels: the entry `(i, j)` is multiplied by `ε i * ε j`.
It is its own inverse. -/
def signFlip {n : ℕ} (ε : Fin n → ℤˣ) : Matrix (Fin n) (Fin n) ℂ ≃ Matrix (Fin n) (Fin n) ℂ where
  toFun ρ := Matrix.of fun i j => ((ε i : ℤ) : ℂ) * ((ε j : ℤ) : ℂ) * ρ i j
  invFun ρ := Matrix.of fun i j => ((ε i : ℤ) : ℂ) * ((ε j : ℤ) : ℂ) * ρ i j
  left_inv ρ := by
    ext i j
    simp only [Matrix.of_apply]
    linear_combination (((ε j : ℤ) : ℂ) * ((ε j : ℤ) : ℂ) * ρ i j) * units_cast_mul_self (ε i) +
      ρ i j * units_cast_mul_self (ε j)
  right_inv ρ := by
    ext i j
    simp only [Matrix.of_apply]
    linear_combination (((ε j : ℤ) : ℂ) * ((ε j : ℤ) : ℂ) * ρ i j) * units_cast_mul_self (ε i) +
      ρ i j * units_cast_mul_self (ε j)

theorem signFlip_apply {n : ℕ} (ε : Fin n → ℤˣ) (ρ : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    signFlip ε ρ i j = ((ε i : ℤ) : ℂ) * ((ε j : ℤ) : ℂ) * ρ i j :=
  rfl

/-- **The domain of an end.** Two states are indistinguishable exactly when every label has the same
probability in both: the domain is the real diagonal. -/
theorem labels_indistinguishable_iff {n : ℕ} (ρ ρ' : Matrix (Fin n) (Fin n) ℂ) :
    (labels n).Indistinguishable ρ ρ' ↔ ∀ y, (ρ y y).re = (ρ' y y).re :=
  Iff.rfl

/-- **What lies outside the domain can be rearranged.** A bijection of the states is a rearrangement
exactly when it keeps the probability of every label. -/
theorem labels_isRearrangement_iff {n : ℕ}
    (g : Matrix (Fin n) (Fin n) ℂ ≃ Matrix (Fin n) (Fin n) ℂ) :
    (labels n).IsRearrangement g ↔ ∀ ρ y, ((g ρ) y y).re = (ρ y y).re :=
  Iff.rfl

/-- **The sign of the state of each label lies outside the domain**: every change of the signs is a
rearrangement. -/
theorem signFlip_isRearrangement {n : ℕ} (ε : Fin n → ℤˣ) :
    (labels n).IsRearrangement (signFlip ε) :=
  (labels_isRearrangement_iff (signFlip ε)).2 fun ρ y => by
    rw [signFlip_apply, units_cast_mul_self, one_mul]

/-- **Everything off the real diagonal lies outside the domain**: adding a matrix is a rearrangement
exactly when the real parts of its diagonal vanish. -/
theorem addRight_isRearrangement_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (labels n).IsRearrangement (Equiv.addRight M) ↔ ∀ y, (M y y).re = 0 := by
  rw [labels_isRearrangement_iff]
  constructor
  · intro h y
    have h0 := h 0 y
    simpa using h0
  · intro h ρ y
    simp [h y]

/-- **The labels are alike**: every renaming of the labels keeps every probability (the second assumption
holds for this family of changes). -/
theorem labelChanges_A2 (n : ℕ) : (labelChanges n).A2 := by
  show ∀ (π : Equiv.Perm (Fin n)) (y : Fin n) (ρ : Matrix (Fin n) (Fin n) ℂ),
    ((ρ.submatrix π.symm π.symm) (π y) (π y)).re = (ρ y y).re
  intro π y ρ
  rw [Matrix.submatrix_apply, Equiv.symm_apply_apply]

/-- **The unresolved end.** In the domain a state is kept by every renaming of the labels exactly when all
its labels have the same probability. -/
theorem fixed_iff {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) :
    ((labelChanges n).toDomain (labelChanges_A2 n)).Fixed ((labels n).toPhysical ρ) ↔
      ∀ y y', (ρ y y).re = (ρ y' y').re := by
  constructor
  · intro h y y'
    have h1 := h (Equiv.swap y y')
    rw [Kind.Changes.toDomain_onThings, Kind.toPhysical_eq_iff, labels_indistinguishable_iff] at h1
    have h2 := h1 y
    rw [labelChanges_onThings, Matrix.submatrix_apply, Equiv.symm_swap, Equiv.swap_apply_left] at h2
    exact h2.symm
  · intro h π
    rw [Kind.Changes.toDomain_onThings, Kind.toPhysical_eq_iff, labels_indistinguishable_iff]
    intro y
    rw [labelChanges_onThings, Matrix.submatrix_apply]
    exact h _ _

/-- **With the total weight `a`, each label of an unresolved end has the probability `a / n`.** -/
theorem fixed_diag {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ} {a : ℝ}
    (hρ : ((labelChanges n).toDomain (labelChanges_A2 n)).Fixed ((labels n).toPhysical ρ))
    (ha : ∑ y, (ρ y y).re = a) (y : Fin n) : (ρ y y).re = a / n := by
  have hc := (fixed_iff ρ).1 hρ
  have hn : (n : ℝ) ≠ 0 := by
    have : 0 < n := lt_of_le_of_lt (Nat.zero_le _) y.isLt
    exact_mod_cast this.ne'
  have hall : ∀ y' ∈ (Finset.univ : Finset (Fin n)), (ρ y' y').re = (ρ y y).re := fun y' _ => hc y' y
  have hsum : ∑ y', (ρ y' y').re = n * (ρ y y).re := by
    rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [eq_div_iff hn, ← ha, hsum]
  ring

/-- The probability of a label at the library's uniform end `(a / n) 1`, read as a complex matrix entry by
entry (`Matrix.map Complex.ofReal`). -/
theorem uniformEnd_diag (n : ℕ) (a : ℝ) (y : Fin n) :
    (((EndpointWeights.uniformEnd n a).map Complex.ofReal) y y).re = a / n := by
  rw [Matrix.map_apply, EndpointWeights.uniformEnd, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one, Complex.ofReal_re]

/-- **An unresolved end of total weight `a` is, in the domain, the uniform end.** -/
theorem fixed_indistinguishable_uniformEnd {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ} {a : ℝ}
    (hρ : ((labelChanges n).toDomain (labelChanges_A2 n)).Fixed ((labels n).toPhysical ρ))
    (ha : ∑ y, (ρ y y).re = a) :
    (labels n).Indistinguishable ρ ((EndpointWeights.uniformEnd n a).map Complex.ofReal) :=
  (labels_indistinguishable_iff _ _).2 fun y => by rw [fixed_diag hρ ha y, uniformEnd_diag]

/-- **The uniform end is unresolved**: every renaming keeps it in the domain. -/
theorem uniformEnd_fixed (n : ℕ) (a : ℝ) :
    ((labelChanges n).toDomain (labelChanges_A2 n)).Fixed
      ((labels n).toPhysical ((EndpointWeights.uniformEnd n a).map Complex.ofReal)) :=
  (fixed_iff _).2 fun y y' => by rw [uniformEnd_diag, uniformEnd_diag]

/-- **The unresolved end, the whole statement**: kept in the domain by every renaming exactly when the
labels have one probability; with the total weight `a` that probability is `a / n` and the state is, in the
domain, the uniform end; and the uniform end is kept. -/
theorem unresolved_end {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) (a : ℝ) :
    (((labelChanges n).toDomain (labelChanges_A2 n)).Fixed ((labels n).toPhysical ρ) ↔
        ∀ y y', (ρ y y).re = (ρ y' y').re) ∧
      (((labelChanges n).toDomain (labelChanges_A2 n)).Fixed ((labels n).toPhysical ρ) →
        ∑ y, (ρ y y).re = a →
          (∀ y, (ρ y y).re = a / n) ∧
            (labels n).Indistinguishable ρ ((EndpointWeights.uniformEnd n a).map Complex.ofReal)) ∧
      ((labelChanges n).toDomain (labelChanges_A2 n)).Fixed
        ((labels n).toPhysical ((EndpointWeights.uniformEnd n a).map Complex.ofReal)) :=
  ⟨fixed_iff ρ, fun hρ ha => ⟨fixed_diag hρ ha, fixed_indistinguishable_uniformEnd hρ ha⟩,
    uniformEnd_fixed n a⟩

/-- The uniform end has the total weight `a` (for `n ≥ 1`). -/
theorem uniformEnd_total {n : ℕ} (hn : n ≠ 0) (a : ℝ) :
    ∑ y, (((EndpointWeights.uniformEnd n a).map Complex.ofReal) y y).re = a := by
  simp only [uniformEnd_diag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp

/-- **In the domain there is one unresolved end of each total weight.** -/
theorem fixed_unique {n : ℕ} {ρ ρ' : Matrix (Fin n) (Fin n) ℂ} {a : ℝ}
    (hρ : ((labelChanges n).toDomain (labelChanges_A2 n)).Fixed ((labels n).toPhysical ρ))
    (hρ' : ((labelChanges n).toDomain (labelChanges_A2 n)).Fixed ((labels n).toPhysical ρ'))
    (ha : ∑ y, (ρ y y).re = a) (ha' : ∑ y, (ρ' y y).re = a) :
    (labels n).toPhysical ρ = (labels n).toPhysical ρ' :=
  ((labels n).toPhysical_eq_iff ρ ρ').2 ((labels_indistinguishable_iff _ _).2 fun y => by
    rw [fixed_diag hρ ha y, fixed_diag hρ' ha' y])

/-- The total weight of a state, the sum of the probabilities of its labels: a quantity of the domain. -/
def totalWeight (n : ℕ) : (labels n).Physical → ℝ :=
  Kind.IsPhysical.lift (labels n) (f := fun ρ => ∑ y, (ρ y y).re) fun _ _ h =>
    Finset.sum_congr rfl fun y _ => h y

theorem totalWeight_toPhysical (n : ℕ) (ρ : Matrix (Fin n) (Fin n) ℂ) :
    totalWeight n ((labels n).toPhysical ρ) = ∑ y, (ρ y y).re :=
  rfl

/-- **In the domain there is exactly one unresolved end of each total weight, the uniform end.** -/
theorem existsUnique_fixed {n : ℕ} (hn : n ≠ 0) (a : ℝ) :
    ∃! e : (labels n).Physical,
      ((labelChanges n).toDomain (labelChanges_A2 n)).Fixed e ∧ totalWeight n e = a := by
  refine ⟨(labels n).toPhysical ((EndpointWeights.uniformEnd n a).map Complex.ofReal),
    ⟨uniformEnd_fixed n a, uniformEnd_total hn a⟩, ?_⟩
  rintro e ⟨he, hw⟩
  obtain ⟨ρ, rfl⟩ := (labels n).toPhysical_surjective e
  exact fixed_unique he (uniformEnd_fixed n a) hw (uniformEnd_total hn a)

/-- The uniform superposition of the `n` labels, `J/n` with `J` the matrix of ones. -/
def uniformSuperposition (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / (n : ℂ)) • Matrix.of fun _ _ => (1 : ℂ)

/-- The uniform state of the `n` labels, `1/n`. -/
def uniformState (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / (n : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ)

/-- For two labels or more the uniform superposition is not the uniform state. -/
theorem uniformSuperposition_ne {n : ℕ} (hn : 2 ≤ n) : uniformSuperposition n ≠ uniformState n := by
  intro h
  have h01 := congrFun (congrFun h ⟨0, by omega⟩) ⟨1, by omega⟩
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro e
    have := congrArg Fin.val e
    simp at this
  simp only [uniformSuperposition, uniformState, Matrix.smul_apply, Matrix.of_apply,
    Matrix.one_apply_ne hne, smul_eq_mul, mul_one, mul_zero] at h01
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  exact one_div_ne_zero hn0 h01

/-- Every renaming carries the uniform superposition to itself. -/
theorem labelChanges_uniformSuperposition (n : ℕ) (π : Equiv.Perm (Fin n)) :
    (labelChanges n).onThings π (uniformSuperposition n) = uniformSuperposition n := by
  ext i j
  rw [labelChanges_onThings, Matrix.submatrix_apply]
  simp only [uniformSuperposition, Matrix.smul_apply, Matrix.of_apply]

/-- Every renaming carries the uniform state to itself. -/
theorem labelChanges_uniformState (n : ℕ) (π : Equiv.Perm (Fin n)) :
    (labelChanges n).onThings π (uniformState n) = uniformState n := by
  ext i j
  rw [labelChanges_onThings, Matrix.submatrix_apply]
  simp only [uniformState, Matrix.smul_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]

/-- In the domain the uniform superposition and the uniform state are one element. -/
theorem uniformSuperposition_indistinguishable (n : ℕ) :
    (labels n).Indistinguishable (uniformSuperposition n) (uniformState n) :=
  (labels_indistinguishable_iff _ _).2 fun y => by
    simp only [uniformSuperposition, uniformState, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply_eq]

/-- **A matrix that every renaming keeps need not be the uniform state; in the domain it is.** For
`n ≥ 2` the uniform superposition `J/n` and the uniform state `1/n` differ, every renaming carries each of
them to itself, and they are indistinguishable. -/
theorem uniformSuperposition_and_uniformState {n : ℕ} (hn : 2 ≤ n) :
    uniformSuperposition n ≠ uniformState n ∧
      (∀ π : Equiv.Perm (Fin n),
        (labelChanges n).onThings π (uniformSuperposition n) = uniformSuperposition n ∧
          (labelChanges n).onThings π (uniformState n) = uniformState n) ∧
      (labels n).Indistinguishable (uniformSuperposition n) (uniformState n) :=
  ⟨uniformSuperposition_ne hn,
    fun π => ⟨labelChanges_uniformSuperposition n π, labelChanges_uniformState n π⟩,
    uniformSuperposition_indistinguishable n⟩

/-- The uniform state is, as a matrix, the library's uniform end of total weight one. -/
theorem uniformState_eq_uniformEnd (n : ℕ) :
    uniformState n = (EndpointWeights.uniformEnd n 1).map Complex.ofReal := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [uniformState, EndpointWeights.uniformEnd]
  · simp [uniformState, EndpointWeights.uniformEnd, Matrix.one_apply_ne h]

/-! ## B. At two lines the uniform end is a law of records of the walk -/

/-- The probability that the walk, from a stationary arrival of the layer of the ten two-line outcomes
(each of its arrivals alike), reaches the outcome `y` at its next change of line (every other line alike:
the law `B/4` of the next arrival given a change of line, `next_arrival`). -/
def destWeight (y : Vtx) : ℚ :=
  ∑ s : Fin 5, ∑ x ∈ Problem.System.over2,
    (1 / (Problem.System.over2.card : ℚ)) * ((B (y, s) x : ℚ) / ((Finset.univ.erase x.2).card : ℚ))

/-- From every arrival the line can change to four other lines. -/
theorem card_erase_line : ∀ t : Fin 5, (Finset.univ.erase t).card = 4 := by
  decide +kernel

/-- The destination law as the mass that one step of `B/4` carries from the uniform weight on the fifty
arrivals over the two-line outcomes. -/
theorem destWeight_eq_mass (y : Vtx) :
    destWeight y =
      ∑ s : Fin 5, ∑ x ∈ Problem.System.over2, (1 / 4 : ℚ) * (B (y, s) x : ℚ) * (1 / 50) := by
  unfold destWeight
  rw [Problem.System.card_over2]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ => ?_
  rw [card_erase_line x.2]
  push_cast
  ring

/-- The destination law is the count of the arrivals at `y` over two hundred. -/
theorem destWeight_eq_arrive (y : Vtx) : destWeight y = (Problem.System.arrive y : ℚ) / 200 := by
  rw [destWeight_eq_mass]
  unfold Problem.System.arrive
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- Sixteen arrivals reach each four-line outcome. -/
theorem arrive_four : ∀ y : Vtx, y.1.card = 4 → Problem.System.arrive y = 16 := by
  decide +kernel

/-- No arrival reaches the empty outcome. -/
theorem arrive_empty : Problem.System.arrive vEmpty = 0 := by
  decide +kernel

/-- **Each two-line outcome is reached with `3/50`.** -/
theorem destWeight_two (y : Vtx) (hy : y.1.card = 2) : destWeight y = 3 / 50 := by
  rw [destWeight_eq_arrive, Problem.System.arrive_eq y hy]
  norm_num

/-- **Each four-line outcome is reached with `2/25`.** -/
theorem destWeight_four (y : Vtx) (hy : y.1.card = 4) : destWeight y = 2 / 25 := by
  rw [destWeight_eq_arrive, arrive_four y hy]
  norm_num

/-- **The empty outcome is never reached.** -/
theorem destWeight_empty : destWeight vEmpty = 0 := by
  rw [destWeight_eq_arrive, arrive_empty]
  norm_num

/-- **Every arrival goes somewhere**: the destinations have the total weight one, because every column of
`B` adds up to four. -/
theorem sum_destWeight : ∑ y : Vtx, destWeight y = 1 := by
  have hcol : ∀ x : Flag, ∑ z : Flag, (B z x : ℚ) = 4 := fun x => by
    exact_mod_cast column_sums x
  calc ∑ y : Vtx, destWeight y
      = ∑ y : Vtx, ∑ s : Fin 5, ∑ x ∈ Problem.System.over2, (B (y, s) x : ℚ) / 200 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [destWeight_eq_mass]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ => ?_
        ring
    _ = ∑ z : Flag, ∑ x ∈ Problem.System.over2, (B z x : ℚ) / 200 :=
        (Fintype.sum_prod_type' (fun y s => ∑ x ∈ Problem.System.over2, (B (y, s) x : ℚ) / 200)).symm
    _ = ∑ x ∈ Problem.System.over2, ∑ z : Flag, (B z x : ℚ) / 200 := Finset.sum_comm
    _ = ∑ x ∈ Problem.System.over2, (4 : ℚ) / 200 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_div, hcol x]
    _ = 1 := by
        rw [Finset.sum_const, Problem.System.card_over2]
        norm_num

/-- **The ten two-line outcomes together are reached with `3/5`.** -/
theorem sum_destWeight_two :
    ∑ y ∈ Finset.univ.filter (fun y : Vtx => y.1.card = 2), destWeight y = 3 / 5 := by
  have h : ∀ y ∈ Finset.univ.filter (fun y : Vtx => y.1.card = 2), destWeight y = 3 / 50 :=
    fun y hy => destWeight_two y (Finset.mem_filter.1 hy).2
  rw [Finset.sum_congr rfl h, Finset.sum_const, Problem.System.card_two_sets]
  norm_num

/-- **The probability of the same outcome is the sum of the squares of the law of destinations.** -/
theorem sameOutcome_eq_sum_sq :
    Recurrence.sameOutcome =
      ∑ y ∈ Finset.univ.filter (fun y : Vtx => y.1.card = 2), destWeight y ^ 2 := by
  unfold Recurrence.sameOutcome
  exact Finset.sum_congr rfl fun y _ => by rw [destWeight_eq_mass]

/-- The squares of the ten weights add up to `9/250`. -/
theorem sum_sq_destWeight_two :
    ∑ y ∈ Finset.univ.filter (fun y : Vtx => y.1.card = 2), destWeight y ^ 2 = 9 / 250 :=
  sameOutcome_eq_sum_sq.symm.trans Recurrence.sameOutcome_eq

/-- **The end state of two lines is the law of destinations**: the diagonal entry of the uniform end of ten
labels with the return modulus of five lines is the weight of each two-line outcome. -/
theorem uniformEnd_eq_destWeight (i : Fin 10) (y : Vtx) (hy : y.1.card = 2) :
    EndpointWeights.uniformEnd 10 (EndpointWeights.retModulus 5 Real.pi) i i = (destWeight y : ℝ) := by
  rw [destWeight_two y hy, EndpointWeights.uniformEnd, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, EndpointWeights.retModulus_values.2.1]
  norm_num

/-- **The return modulus of five lines is the total weight of the ten two-line outcomes.** -/
theorem retModulus_eq_sum_destWeight :
    EndpointWeights.retModulus 5 Real.pi =
      ((∑ y ∈ Finset.univ.filter (fun y : Vtx => y.1.card = 2), destWeight y : ℚ) : ℝ) := by
  rw [sum_destWeight_two, EndpointWeights.retModulus_values.2.1]
  norm_num

/-! ## C. The numbers of labels are counts on the sixteen outcomes -/

/-- **Ten of the sixteen outcomes have two lines.** -/
theorem card_two_lines : (Finset.univ.filter fun y : Vtx => y.1.card = 2).card = 10 :=
  Problem.System.card_two_sets

/-- **For every three lines, eight patterns, each on two outcomes**: the outcomes, read on three lines,
show eight patterns, and each pattern is shown by two of the sixteen outcomes. -/
theorem patterns_three (C : Finset (Fin 5)) (hC : C.card = 3) :
    (Finset.univ.image fun y : Vtx => y.1 ∩ C).card = 8 ∧
      ∀ p ∈ Finset.univ.image (fun y : Vtx => y.1 ∩ C),
        (Finset.univ.filter fun y : Vtx => y.1 ∩ C = p).card = 2 := by
  revert C
  decide +kernel

end

end ClosedDescription.EndStates
