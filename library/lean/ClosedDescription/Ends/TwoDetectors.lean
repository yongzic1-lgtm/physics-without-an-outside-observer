import Mathlib
import Problem.Graph
import Problem.FirstSteps
import Problem.Words
import Problem.Unit
import ClosedDescription.Return.RestEnergy
import ClosedDescription.Ends.Reference
import ClosedDescription.Assumptions.ClosedDomain
import ClosedDescription.Unit.EarlierRecord
import ClosedDescription.Unit.Comparison
import ClosedDescription.Ends.EndpointWeights
import ClosedDescription.Assumptions.Constraints
import ClosedDescription.Ends.EndStates
import ClosedDescription.History.Recurrence
import ClosedDescription.Ends.RegisteredStrengths
import ClosedDescription.Return.Reading
import ClosedDescription.Ends.Detection

/-!
# The detection of a transition, by the other system or by the system itself as it was earlier

One outcome of a measurement against the rest is the smallest unit. Applied once it is a step; a step that
follows a step is a transition, a turn of the walk. This file states the detection of a transition in one
place: what is there, which of it is one element, the constraint on the probability with which a transition
is detected, and its solution.

* **What is there.** The transitions are the entries one of the walk; in a first return to a turn every
  transition occurs once on average and the return has `320` of them on average (`transitions_once`). For a set
  `T` of transitions the number of times a first return takes one of them has the mean `|T|`, so `|T|/320` per
  transition (`found_in_records`).
* **One element.** The exchanges of the walk carry every transition to every transition; the reference of a turn
  is what the changes that keep its point and its line make of it; `24` transitions start in it and `296`
  outside; a share that the exchanges keep gives them `24/320` and `296/320` (`one_element`). In each frame the
  transitions on which no outcome probability tells the frames apart: `296, 60, 0, 0` (`unchanged_transitions`).
* **One event or two.** For a unitary `K` and `Θ v = K v̄`, the amplitude `⟨Θ v | v⟩` vanishes for every `v`
  exactly when `K K̄ = -1` (`form_eq_zero_iff`); when `K K̄ = 1` some `v ≠ 0` has `Θ v = v`, and there the
  amplitude is `⟨v | v⟩` (`exists_fixed`; on an empty space there is no such `v`: `exists_fixed_empty`,
  `exists_fixed_fails`). In the
  frame of `d` marked lines `K K̄ = -(-1)^{d(d-1)/2}`: a system is never found in the state of its own earlier
  state for `d = 0, 1`, and it can be for `d = 2, 3` (`frame_events`, `frame_events_lines`; with no state at all
  there is no such state: `frame_events_empty`). This gives the test of the two ends (`frameTest`), and the four
  registered weights are written with it (`weights_frameTest`).
* **The constraint.** A share that the exchanges keep is `1/320` on each transition; for a second system it is
  the residue of the simple pole of the walk, for the system itself the shift of that pole and, in its records,
  the mean count over the mean length; one denominator (`one_share`). The two outcomes of the test sum to one
  and are forced; an end that is not resolved is uniform (`two_outcomes`). Every scattering that obeys the
  constraint for the renamings returns on every line with the probability `|m - 1 + e^{iδ}|²/m²`
  (`return_probability`). The two kinds of detector give one probability (`one_probability`).
* **The solution.** At every solution of the two equalities the three weights are the registered ones; the
  phase enters up to its period (`retModulus_add_two_pi`, `weights_at_solution`). At one marked line and at two
  the two systems meet on the same two lines (`same_two_lines`). The weights that the two ends register are the
  strengths of the four laws; the count of a turn is a mean on the pair; a first return has `1836` detections on
  average and its mean reading is the rest energy, the slope of the root of the series of returns times `320`
  being `i` times it (`two_terms`).

Thing: a step that follows a step, a transition; its detection by the other system or by the system itself as it was earlier.
Unknown: the probability of the detection.
Uses: `Detection` (`entry_eq_one_iff`, `exists_exchange`, `KeptByExchanges`, `kept_eq_share`, `kept_sum_share`, `offPole`, `uniformProj`, `resolvent_pole`, `tendsto_residue`, `weighted`, `law`, `zero_rate`, `residue_eq_div`, `shift_eq_div`); `Reading` (`Exc`, `Word`, `count`, `turns`, `wordSum`, `wordSum_add`, `wordSum_const_mul`, `wordSum_count`, `returnPMF`, `integral_return_of_nonneg`, `mean_turns`, `detectionsOf`, `mean_detections_return`, `readY`, `mean_readY`, `root_slope_walk`); `Reference` (`IsWalkExchange`, `reference`, `atPoint`, `alongLine`, `walkChangesKeeping`, `reference_eq_reach`, `card_reference`, `counts_outside`); `EarlierRecord` (`endpoint_share`, `turnCount`); `Comparison` (`pairVec`, `L`, `count_of_turn`); `EndpointWeights` (`conjM`, `thetaSign`, `thetaSign_values`, `thetaD_sq`, `conj_mul_eq_iff_transpose`, `coeffVec`, `theta_marked`, `theta_orthogonal`, `theta_fixed`, `theta_fixed_i`, `plusEffect`, `LabelTest` with `LabelTest.plus_eq` and `LabelTest.minus_eq`, `share`, `registeredWeight`, `weightZero` to `weightThree`, `retAmp`, `retProb`, `retModulus`, `junction_diag`, `joint_solution`, `unchangedTurns`, `card_unchangedTurns`, `mem_unchangedTurns_three` to `mem_unchangedTurns_zero`, `R0` to `R3`, `FixesReading`, `turnSet`, `presSub`, `markedLines`, `R1_preserves_hk`, `R2_preserves_hk`, `markedWalk`, `Nmat`, `Rreg`, `trace_marked_resolvent`, `cfCount`); `Constraints` (`renameChanges`, `renameChanges_A2_iff_freeXi`, `detectorChange`, `detectorChange_A2_iff_phases`, `step_detectorChange_five`, `step_detectorChange_three`); `EndStates` (`labels`, `labelChanges`, `labelChanges_A2`, `totalWeight`, `existsUnique_fixed`); `RegisteredStrengths.strengths_registered`; `Recurrence.sameOutcome`; `RestEnergy` (`Turn`, `turnWalk`, `restEnergyRatio`); `Problem.Words.P`; `Problem.FirstSteps.firstSteps`; Mathlib (matrices, finite sums, the integral of a probability space, the complex exponential).
Gives: `transitions_once`, `found_in_records`, `one_element`, `unchanged_transitions`, `form_eq_zero_iff`, `exists_fixed`, `frame_events`, `frame_events_lines`, `frameTest`, `weights_frameTest`, `one_share`, `two_outcomes`, `return_probability`, `one_probability`, `weights_at_solution`, `same_two_lines`, `two_terms`.
-/

namespace ClosedDescription.TwoDetectors

open Problem.Graph
open Matrix
open scoped Kronecker ENNReal

noncomputable section

/-! ## A. What is there: a step that follows a step -/

/-- **The transitions, and how often a first return takes them.** The transitions are exactly the entries one
of the walk; in a first return to the reference turn every transition occurs once on average; a first return
has `320` transitions on average. -/
theorem transitions_once (h k : Fin 5) (hk : h ≠ k) :
    (∀ x y : Flag, B x y = 1 ↔ ∃ τ : RestEnergy.Turn, τ.target = x ∧ τ.1.1 = y) ∧
      (∀ τ : RestEnergy.Turn, Reading.wordSum h k (fun l => (Reading.count h τ l : ℝ≥0∞)) = 1) ∧
      ∫ ω, (Reading.turns ω.1 : ℝ) ∂(Reading.returnPMF h k hk).toMeasure = 320 :=
  ⟨Detection.entry_eq_one_iff, Reading.wordSum_count h k hk, Reading.mean_turns h k hk⟩

/-- The sum over the first returns is additive over a finite set of quantities. -/
theorem wordSum_finsetSum (h k : Fin 5) (T : Finset RestEnergy.Turn)
    (F : RestEnergy.Turn → List Reading.Exc → ℝ≥0∞) :
    Reading.wordSum h k (fun l => ∑ τ ∈ T, F τ l) = ∑ τ ∈ T, Reading.wordSum h k (F τ) := by
  refine Finset.induction_on T ?_ ?_
  · simp only [Finset.sum_empty]
    have h0 := Reading.wordSum_const_mul h k 0 (fun _ => 0)
    simp only [zero_mul] at h0
    exact h0
  · intro a s ha ih
    simp only [Finset.sum_insert ha]
    rw [Reading.wordSum_add, ih]

/-- **Found by the system itself, in its records.** For every set `T` of transitions, the number of times a
first return takes a transition of `T` is integrable and has the mean `|T|`; over the mean number of
transitions of a first return it is `|T|/320`. -/
theorem found_in_records (h k : Fin 5) (hk : h ≠ k) (T : Finset RestEnergy.Turn) :
    MeasureTheory.Integrable (fun ω : Reading.Word h k => ((∑ τ ∈ T, Reading.count h τ ω.1 : ℕ) : ℝ))
        (Reading.returnPMF h k hk).toMeasure ∧
      ∫ ω, ((∑ τ ∈ T, Reading.count h τ ω.1 : ℕ) : ℝ) ∂(Reading.returnPMF h k hk).toMeasure = (T.card : ℝ) ∧
      (∫ ω, ((∑ τ ∈ T, Reading.count h τ ω.1 : ℕ) : ℝ) ∂(Reading.returnPMF h k hk).toMeasure) /
          (∫ ω, (Reading.turns ω.1 : ℝ) ∂(Reading.returnPMF h k hk).toMeasure) = T.card / 320 := by
  have hsum : Reading.wordSum h k
      (fun l => ENNReal.ofReal (((∑ τ ∈ T, Reading.count h τ l : ℕ) : ℝ))) = ENNReal.ofReal (T.card : ℝ) := by
    have e : (fun l => ENNReal.ofReal (((∑ τ ∈ T, Reading.count h τ l : ℕ) : ℝ))) =
        fun l => ∑ τ ∈ T, (Reading.count h τ l : ℝ≥0∞) := by
      funext l
      rw [ENNReal.ofReal_natCast, Nat.cast_sum]
    rw [e, wordSum_finsetSum]
    simp only [Reading.wordSum_count h k hk, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [ENNReal.ofReal_natCast]
  obtain ⟨hi, he⟩ := Reading.integral_return_of_nonneg h k hk
    (fun l => ((∑ τ ∈ T, Reading.count h τ l : ℕ) : ℝ)) (fun l => Nat.cast_nonneg _) (T.card : ℝ)
    (Nat.cast_nonneg _) hsum
  refine ⟨hi, he, ?_⟩
  rw [he, Reading.mean_turns h k hk]

/-! ## B. Which transitions are one element (the first assumption) -/

/-- **The transitions are one element.** The exchanges of the walk carry every transition to every
transition; the reference of a turn is what the changes that keep its point and those that keep its line make
of it, six arrivals; `24` transitions start in it, `4` of them end in it, `296` start outside, `60` of these
along the line of the turn and `59` along each other line. A share that the exchanges keep, with sum one, gives
the transitions that start in the reference `24/320` and those that start outside `296/320`, together one. -/
theorem one_element (e : RestEnergy.Turn) :
    (∀ τ τ' : RestEnergy.Turn, ∃ φ : Equiv.Perm Flag,
      Reference.IsWalkExchange φ ∧ φ τ.1.1 = τ'.1.1 ∧ φ τ.target = τ'.target) ∧
    (↑(Reference.reference e) : Set Flag) =
      (Reference.walkChangesKeeping (Reference.atPoint e)).reach e.1.1 ∪
        (Reference.walkChangesKeeping (Reference.alongLine e)).reach e.target ∧
    (Reference.reference e).card = 6 ∧
    ((Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.1 ∈ Reference.reference e).card = 24 ∧
      (Finset.univ.filter fun τ : RestEnergy.Turn =>
          τ.1.1 ∈ Reference.reference e ∧ τ.target ∈ Reference.reference e).card = 4 ∧
      ∀ τ : RestEnergy.Turn, τ.1.1 ∈ Reference.reference e →
        (τ.target ∈ Reference.reference e ↔
          τ.1.1.1 = e.1.1.1 ∧ τ.1.1.2 ≠ e.1.2 ∧ τ.1.2 = e.1.2)) ∧
    ((Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.1 ∉ Reference.reference e).card = 296 ∧
      ((Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.1 ∉ Reference.reference e).filter
          fun τ => τ.1.2 = e.1.2).card = 60 ∧
      ∀ s : Fin 5, s ≠ e.1.2 →
        ((Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.1 ∉ Reference.reference e).filter
          fun τ => τ.1.2 = s).card = 59) ∧
    ∀ f : RestEnergy.Turn → ℝ, Detection.KeptByExchanges f → ∑ τ, f τ = 1 →
      ∑ τ ∈ Finset.univ.filter (fun τ : RestEnergy.Turn => τ.1.1 ∈ Reference.reference e), f τ = 24 / 320 ∧
      ∑ τ ∈ Finset.univ.filter (fun τ : RestEnergy.Turn => τ.1.1 ∉ Reference.reference e), f τ = 296 / 320 ∧
      ∑ τ ∈ Finset.univ.filter (fun τ : RestEnergy.Turn => τ.1.1 ∈ Reference.reference e), f τ +
        ∑ τ ∈ Finset.univ.filter (fun τ : RestEnergy.Turn => τ.1.1 ∉ Reference.reference e), f τ = 1 := by
  refine ⟨Detection.exists_exchange, Reference.reference_eq_reach e, Reference.card_reference e,
    EarlierRecord.endpoint_share e, Reference.counts_outside e, fun f hf hsum => ?_⟩
  have h24 : ∑ τ ∈ Finset.univ.filter (fun τ : RestEnergy.Turn => τ.1.1 ∈ Reference.reference e), f τ =
      24 / 320 := by
    rw [Detection.kept_sum_share hf hsum, (EarlierRecord.endpoint_share e).1]
    norm_num
  have h296 : ∑ τ ∈ Finset.univ.filter (fun τ : RestEnergy.Turn => τ.1.1 ∉ Reference.reference e), f τ =
      296 / 320 := by
    rw [Detection.kept_sum_share hf hsum, (Reference.counts_outside e).1]
    norm_num
  refine ⟨h24, h296, ?_⟩
  rw [h24, h296]
  norm_num

/-- **In each frame, the transitions on which no outcome probability tells the frames of the two systems
apart**: all `296` retained transitions in the frame of three marked lines, the `60` along the line of the turn
in the frame of two, none in the frames of one and of none; a first step is one of them exactly when every
generator of the frame leaves the reading of the set of lines that the turn tells apart unchanged. -/
theorem unchanged_transitions (h : Fin 5) :
    ((EndpointWeights.unchangedTurns h 3).card = 296 ∧ (EndpointWeights.unchangedTurns h 2).card = 60 ∧
      (EndpointWeights.unchangedTurns h 1).card = 0 ∧ (EndpointWeights.unchangedTurns h 0).card = 0) ∧
    ∀ k : Fin 5, h ≠ k → ∀ q : Flag × Fin 5,
      (q ∈ EndpointWeights.unchangedTurns h 3 ↔ q ∈ Problem.FirstSteps.firstSteps h ∧
        ∀ X ∈ EndpointWeights.R3 h k, EndpointWeights.FixesReading X (EndpointWeights.turnSet h k q.2)) ∧
      (q ∈ EndpointWeights.unchangedTurns h 2 ↔ q ∈ Problem.FirstSteps.firstSteps h ∧
        ∀ X ∈ EndpointWeights.R2 h k, EndpointWeights.FixesReading X (EndpointWeights.turnSet h k q.2)) ∧
      (q ∈ EndpointWeights.unchangedTurns h 1 ↔ q ∈ Problem.FirstSteps.firstSteps h ∧
        ∀ X ∈ EndpointWeights.R1 h k, EndpointWeights.FixesReading X (EndpointWeights.turnSet h k q.2)) ∧
      (q ∈ EndpointWeights.unchangedTurns h 0 ↔ q ∈ Problem.FirstSteps.firstSteps h ∧
        ∀ X ∈ EndpointWeights.R0, EndpointWeights.FixesReading X (EndpointWeights.turnSet h k q.2)) :=
  ⟨EndpointWeights.card_unchangedTurns h, fun k hk q =>
    ⟨EndpointWeights.mem_unchangedTurns_three h k hk q, EndpointWeights.mem_unchangedTurns_two h k hk q,
      EndpointWeights.mem_unchangedTurns_one h k hk q, EndpointWeights.mem_unchangedTurns_zero h k hk q⟩⟩

/-! ### One event or two -/

/-- **A quadratic form that vanishes identically has an antisymmetric matrix**: if `Σ_ij A_ij v_j v_i = 0`
for every `v`, then `A_ab + A_ba = 0`. (Polarization at the unit vectors.) -/
theorem antisymm_of_form_eq_zero {N : Type*} [Fintype N] [DecidableEq N] (A : N → N → ℂ)
    (hA : ∀ v : N → ℂ, ∑ i, ∑ j, A i j * v j * v i = 0) (a b : N) : A a b + A b a = 0 := by
  have hB : ∀ v w : N → ℂ, ∑ i, ∑ j, A i j * (v + w) j * (v + w) i =
      ∑ i, ∑ j, A i j * v j * v i + ∑ i, ∑ j, A i j * w j * w i +
        (∑ i, ∑ j, A i j * w j * v i + ∑ i, ∑ j, A i j * v j * w i) := by
    intro v w
    simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    ring
  have hab := hB (Pi.single a 1) (Pi.single b 1)
  rw [hA (Pi.single a 1 + Pi.single b 1), hA (Pi.single a 1), hA (Pi.single b 1), zero_add,
    zero_add] at hab
  have e1 : ∑ i, ∑ j, A i j * (Pi.single b (1 : ℂ) : N → ℂ) j * (Pi.single a (1 : ℂ) : N → ℂ) i =
      A a b := by
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · rw [Pi.single_eq_same, Pi.single_eq_same, mul_one, mul_one]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, mul_zero, zero_mul]
    · intro hb
      exact absurd (Finset.mem_univ b) hb
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Pi.single_eq_of_ne hi, mul_zero]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  have e2 : ∑ i, ∑ j, A i j * (Pi.single a (1 : ℂ) : N → ℂ) j * (Pi.single b (1 : ℂ) : N → ℂ) i =
      A b a := by
    rw [Finset.sum_eq_single b, Finset.sum_eq_single a]
    · rw [Pi.single_eq_same, Pi.single_eq_same, mul_one, mul_one]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, mul_zero, zero_mul]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Pi.single_eq_of_ne hi, mul_zero]
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  rw [e1, e2] at hab
  exact hab.symm

/-- **One event or two, (i)**: for a unitary `K`, the amplitude `⟨Θ v | v⟩` (`Θ v = K v̄`) vanishes for every
`v` exactly when `K K̄ = -1`. From left to right: a quadratic form that vanishes identically has an
antisymmetric matrix (`antisymm_of_form_eq_zero`), and a unitary antisymmetric `K` has `K K̄ = -1`. -/
theorem form_eq_zero_iff {N : Type*} [Fintype N] [DecidableEq N] (K : Matrix N N ℂ) (hu : K * Kᴴ = 1) :
    (∀ v : N → ℂ, star (K *ᵥ star v) ⬝ᵥ v = 0) ↔ K * EndpointWeights.conjM K = -1 := by
  constructor
  · intro hv
    have hform : ∀ v : N → ℂ, ∑ i, ∑ j, star (K i j) * v j * v i = 0 := by
      intro v
      have hS : star (K *ᵥ star v) ⬝ᵥ v = ∑ i, ∑ j, star (K i j) * v j * v i := by
        simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul', star_star, Finset.sum_mul]
      rw [← hS]
      exact hv v
    have hT : Kᵀ = (-1 : ℂ) • K := by
      ext i j
      have h := antisymm_of_form_eq_zero (fun i j => star (K i j)) hform i j
      have h' : K i j + K j i = 0 := by
        have h2 := congrArg star h
        simpa using h2
      simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination h'
    rw [(EndpointWeights.conj_mul_eq_iff_transpose K hu (-1) (Or.inr rfl)).2 hT, neg_one_smul]
  · intro hK v
    exact EndpointWeights.theta_orthogonal K hu hK v

/-- **One event or two, (ii)**: if `K K̄ = 1`, on a space that has a vector at all, some `v ≠ 0` has
`Θ v = v` (`v + Θ v`, or `i v` when `Θ v = -v`), and at such a `v` the amplitude `⟨Θ v | v⟩` is `⟨v | v⟩`. -/
theorem exists_fixed {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N] (K : Matrix N N ℂ)
    (hK : K * EndpointWeights.conjM K = 1) :
    (∃ v : N → ℂ, v ≠ 0 ∧ K *ᵥ star v = v) ∧
      ∀ v : N → ℂ, K *ᵥ star v = v → star (K *ᵥ star v) ⬝ᵥ v = star v ⬝ᵥ v := by
  refine ⟨?_, fun v hv => by rw [hv]⟩
  obtain ⟨a⟩ := ‹Nonempty N›
  by_cases hs : (Pi.single a (1 : ℂ) : N → ℂ) + K *ᵥ star (Pi.single a (1 : ℂ) : N → ℂ) = 0
  · refine ⟨Complex.I • (Pi.single a (1 : ℂ) : N → ℂ), ?_, ?_⟩
    · intro h0
      have h1 := congrFun h0 a
      simp at h1
    · apply EndpointWeights.theta_fixed_i
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact hs
  · exact ⟨_, hs, EndpointWeights.theta_fixed K hK _⟩

/-- **(ii) needs a vector at all**: on the empty space the one matrix is unitary with `K K̄ = 1`, and no
`v ≠ 0` exists. -/
theorem exists_fixed_empty :
    ∃ K : Matrix (Fin 0) (Fin 0) ℂ, K * Kᴴ = 1 ∧ K * EndpointWeights.conjM K = 1 ∧
      ¬ ∃ v : Fin 0 → ℂ, v ≠ 0 ∧ K *ᵥ star v = v := by
  refine ⟨1, ?_, ?_, ?_⟩
  · ext i j
    exact i.elim0
  · ext i j
    exact i.elim0
  · rintro ⟨v, hv, -⟩
    exact hv (funext fun i => i.elim0)

/-- **(ii) for every finite space, even with `K` unitary, is false**: the empty space is a counterexample. -/
theorem exists_fixed_fails :
    ¬ ∀ (N : Type) [Fintype N] [DecidableEq N] (K : Matrix N N ℂ), K * Kᴴ = 1 →
      K * EndpointWeights.conjM K = 1 → ∃ v : N → ℂ, v ≠ 0 ∧ K *ᵥ star v = v := by
  intro H
  obtain ⟨K, hu, hK, hno⟩ := exists_fixed_empty
  exact hno (H (Fin 0) K hu hK)

/-- **One event or two, (iii): the lines of a frame.** Under the relations of the frame and of the pairing,
`K = γ_D J` for the lines `l` (`d = |l|`) has `K K̄ = -(-1)^{d(d-1)/2}`. The amplitude with which the system
is found in `v` and its own earlier state in `v` is `2⟨(γ_D ⊗ 1) Ω | v ⊗ v⟩`, `Ω` with the coefficient matrix
`J/2`. If the sign is `-1` and `K` is unitary, it vanishes for every `v`: one event. If the sign is `1`, with at
least one state, some `v ≠ 0` has `Θ v = v`, and there the amplitude is `⟨v | v⟩`: two events. -/
theorem frame_events {n m : ℕ} (γ : Fin m → Matrix (Fin n) (Fin n) ℂ) (J : Matrix (Fin n) (Fin n) ℂ)
    (hsq : ∀ s, γ s * γ s = 1) (hanti : ∀ s t, s ≠ t → γ s * γ t = -1 * (γ t * γ s))
    (hJ : J * EndpointWeights.conjM J = -1) (hγJ : ∀ t, γ t * J = J * EndpointWeights.conjM (γ t))
    (l : List (Fin m)) (hl : l.Nodup)
    (hu : (Problem.Words.P γ l * J) * (Problem.Words.P γ l * J)ᴴ = 1) :
    (EndpointWeights.thetaSign l.length = -1 → ∀ v : Fin n → ℂ,
      2 * (star ((Problem.Words.P γ l ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ
          EndpointWeights.coeffVec ((1 / 2 : ℂ) • J)) ⬝ᵥ fun p => v p.1 * v p.2) = 0) ∧
    (EndpointWeights.thetaSign l.length = 1 → n ≠ 0 → ∃ v : Fin n → ℂ, v ≠ 0 ∧
      (Problem.Words.P γ l * J) *ᵥ star v = v ∧
      2 * (star ((Problem.Words.P γ l ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ
          EndpointWeights.coeffVec ((1 / 2 : ℂ) • J)) ⬝ᵥ fun p => v p.1 * v p.2) = star v ⬝ᵥ v) := by
  have hsg := EndpointWeights.thetaD_sq γ J hsq hanti hJ hγJ l hl
  constructor
  · intro hs v
    have hK : (Problem.Words.P γ l * J) * EndpointWeights.conjM (Problem.Words.P γ l * J) = -1 := by
      rw [hsg, hs]
      simp
    rw [EndpointWeights.theta_marked]
    exact EndpointWeights.theta_orthogonal _ hu hK v
  · intro hs hn
    have hK : (Problem.Words.P γ l * J) * EndpointWeights.conjM (Problem.Words.P γ l * J) = 1 := by
      rw [hsg, hs]
      simp
    have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    obtain ⟨⟨v, hv0, hv⟩, hq⟩ := exists_fixed (Problem.Words.P γ l * J) hK
    refine ⟨v, hv0, hv, ?_⟩
    rw [EndpointWeights.theta_marked]
    exact hq v hv

/-- **With the values of the sign**: a system is never found in the state of its own earlier state at none
and at one marked line; at two and at three marked lines (with at least one state) it can be. -/
theorem frame_events_lines {n m : ℕ} (γ : Fin m → Matrix (Fin n) (Fin n) ℂ) (J : Matrix (Fin n) (Fin n) ℂ)
    (hsq : ∀ s, γ s * γ s = 1) (hanti : ∀ s t, s ≠ t → γ s * γ t = -1 * (γ t * γ s))
    (hJ : J * EndpointWeights.conjM J = -1) (hγJ : ∀ t, γ t * J = J * EndpointWeights.conjM (γ t))
    (l : List (Fin m)) (hl : l.Nodup)
    (hu : (Problem.Words.P γ l * J) * (Problem.Words.P γ l * J)ᴴ = 1) :
    (l.length = 0 ∨ l.length = 1 → ∀ v : Fin n → ℂ,
      2 * (star ((Problem.Words.P γ l ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ
          EndpointWeights.coeffVec ((1 / 2 : ℂ) • J)) ⬝ᵥ fun p => v p.1 * v p.2) = 0) ∧
    (l.length = 2 ∨ l.length = 3 → n ≠ 0 → ∃ v : Fin n → ℂ, v ≠ 0 ∧
      (Problem.Words.P γ l * J) *ᵥ star v = v ∧
      2 * (star ((Problem.Words.P γ l ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ
          EndpointWeights.coeffVec ((1 / 2 : ℂ) • J)) ⬝ᵥ fun p => v p.1 * v p.2) = star v ⬝ᵥ v) := by
  obtain ⟨t0, t1, t2, t3⟩ := EndpointWeights.thetaSign_values
  have H := frame_events γ J hsq hanti hJ hγJ l hl hu
  refine ⟨fun hd => H.1 ?_, fun hd => H.2 ?_⟩
  · rcases hd with hd | hd <;> rw [hd] <;> assumption
  · rcases hd with hd | hd <;> rw [hd] <;> assumption

/-- **(iii) needs a state at all**: on the empty space the relations of a frame of two lines and of the pairing
hold, `K` is unitary, the sign of the two lines is `1`, and no `v ≠ 0` exists. -/
theorem frame_events_empty :
    ∃ (γ : Fin 2 → Matrix (Fin 0) (Fin 0) ℂ) (J : Matrix (Fin 0) (Fin 0) ℂ),
      (∀ s, γ s * γ s = 1) ∧ (∀ s t, s ≠ t → γ s * γ t = -1 * (γ t * γ s)) ∧
      J * EndpointWeights.conjM J = -1 ∧ (∀ t, γ t * J = J * EndpointWeights.conjM (γ t)) ∧
      ([0, 1] : List (Fin 2)).Nodup ∧
      (Problem.Words.P γ [0, 1] * J) * (Problem.Words.P γ [0, 1] * J)ᴴ = 1 ∧
      EndpointWeights.thetaSign ([0, 1] : List (Fin 2)).length = 1 ∧
      ¬ ∃ v : Fin 0 → ℂ, v ≠ 0 ∧ (Problem.Words.P γ [0, 1] * J) *ᵥ star v = v := by
  refine ⟨fun _ => 1, 1, fun _ => ?_, fun _ _ _ => ?_, ?_, fun _ => ?_, by decide, ?_,
    EndpointWeights.thetaSign_values.2.2.1, ?_⟩
  · ext i j
    exact i.elim0
  · ext i j
    exact i.elim0
  · ext i j
    exact i.elim0
  · ext i j
    exact i.elim0
  · ext i j
    exact i.elim0
  · rintro ⟨v, hv, -⟩
    exact hv (funext fun i => i.elim0)

/-- The test of the two ends in the frame `d` among `n` states: 'the same state' where a system can be found in
the state of its own earlier state, its complement where it cannot; with one state the two are not two. -/
def frameTest (d : ℕ) (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  if EndpointWeights.thetaSign d = 1 then EndpointWeights.plusEffect n ℝ
  else if n = 1 then 1 else 1 - EndpointWeights.plusEffect n ℝ

/-- With one state, in the frame of no marked line, the test is the identity. -/
theorem frameTest_zero_one : frameTest 0 1 = 1 := by
  have h0 : EndpointWeights.thetaSign 0 ≠ 1 := by
    rw [EndpointWeights.thetaSign_values.1]
    decide
  rw [frameTest, ite_eq_right h0, ite_eq_left (rfl : (1 : ℕ) = 1)]

/-- In the frame of one marked line the test is 'unequal labels'. -/
theorem frameTest_one (n : ℕ) (hn : n ≠ 1) : frameTest 1 n = 1 - EndpointWeights.plusEffect n ℝ := by
  have h1 : EndpointWeights.thetaSign 1 ≠ 1 := by
    rw [EndpointWeights.thetaSign_values.2.1]
    decide
  rw [frameTest, ite_eq_right h1, ite_eq_right hn]

/-- In the frame of two marked lines the test is 'equal labels'. -/
theorem frameTest_two (n : ℕ) : frameTest 2 n = EndpointWeights.plusEffect n ℝ := by
  rw [frameTest, ite_eq_left EndpointWeights.thetaSign_values.2.2.1]

/-- In the frame of three marked lines the test is 'equal labels'. -/
theorem frameTest_three (n : ℕ) : frameTest 3 n = EndpointWeights.plusEffect n ℝ := by
  rw [frameTest, ite_eq_left EndpointWeights.thetaSign_values.2.2.2]

/-- **The four registered weights, written with the test of the two ends.** -/
theorem weights_frameTest (a c : ℝ) :
    EndpointWeights.weightZero a c =
        EndpointWeights.registeredWeight (EndpointWeights.share 0) 1 (frameTest 0 1) a c ∧
      EndpointWeights.weightOne c = EndpointWeights.registeredWeight (EndpointWeights.share 1) 10
        (frameTest 1 10) (EndpointWeights.retModulus 1 Real.pi) c ∧
      EndpointWeights.weightTwo c = EndpointWeights.registeredWeight (EndpointWeights.share 2) 10
        (frameTest 2 10) (EndpointWeights.retModulus 5 Real.pi) c ∧
      EndpointWeights.weightThree c = EndpointWeights.registeredWeight (EndpointWeights.share 3) 8
        (frameTest 3 8) (EndpointWeights.retModulus 3 Real.pi) c := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [frameTest_zero_one]
    rfl
  · rw [frameTest_one 10 (by norm_num)]
    rfl
  · rw [frameTest_two]
    rfl
  · rw [frameTest_three]
    rfl

/-! ## C. The constraint on the unknown (the second assumption) -/

/-- **One share.** Every transition has the same share, `1/320`, and a set `T` the share `|T|/320`, which is
also the mean count of `T` over the mean length of a first return. For a second system it is the residue of the
simple pole of the walk at `u = 1/4` (also as the coefficient of the pole of the marked trace of the resolvent);
for the system itself it is the shift of that pole, and in its records the mean count over the mean length; the
two are minus the derivatives of one law over one denominator. -/
theorem one_share (h k : Fin 5) (hk : h ≠ k) (T : Finset RestEnergy.Turn) :
    (∀ f : RestEnergy.Turn → ℝ, Detection.KeptByExchanges f → ∑ τ, f τ = 1 →
      (∀ τ : RestEnergy.Turn, f τ = 1 / 320) ∧ ∑ τ ∈ T, f τ = T.card / 320 ∧
      ∑ τ ∈ T, f τ =
        (∫ ω, ((∑ τ ∈ T, Reading.count h τ ω.1 : ℕ) : ℝ) ∂(Reading.returnPMF h k hk).toMeasure) /
          (∫ ω, (Reading.turns ω.1 : ℝ) ∂(Reading.returnPMF h k hk).toMeasure)) ∧
    (∀ u : ℝ, u ≠ 1 / 4 → IsUnit (Detection.offPole u) →
      ((1 : Matrix Flag Flag ℝ) - u • B.map (Nat.cast : ℕ → ℝ))⁻¹ =
        (u - 1 / 4)⁻¹ • (-(1 / 320 : ℝ) • Matrix.of fun _ _ : Flag => (1 : ℝ)) +
          (Detection.offPole u)⁻¹ * (1 - Detection.uniformProj)) ∧
    Filter.Tendsto
      (fun u : ℝ => (u - 1 / 4) • ((1 : Matrix Flag Flag ℝ) - u • B.map (Nat.cast : ℕ → ℝ))⁻¹)
      (nhdsWithin (1 / 4) {1 / 4}ᶜ) (nhds (-(1 / 320 : ℝ) • Matrix.of fun _ _ : Flag => (1 : ℝ))) ∧
    (∀ z : ℚ, z ≠ 1 → IsUnit (EndpointWeights.Nmat RestEnergy.turnWalk z).det →
      Matrix.trace (EndpointWeights.markedWalk T * (1 - z • RestEnergy.turnWalk)⁻¹) =
        (T.card / 320) * (1 - z)⁻¹ +
          Matrix.trace (EndpointWeights.markedWalk T * EndpointWeights.Rreg RestEnergy.turnWalk z)) ∧
    (∀ (lam : ℝ → ℝ) (v : ℝ → Flag → ℝ), DifferentiableAt ℝ lam 0 → DifferentiableAt ℝ v 0 →
      lam 0 = 4 → v 0 = (fun _ => 1) →
      (∀ᶠ j in nhds (0 : ℝ), Detection.weighted T (Real.exp j) *ᵥ v j = lam j • v j) →
      -(deriv (fun j => 1 / lam j) 0) / (1 / lam 0) = T.card / 320) ∧
    (MeasureTheory.Integrable (fun ω : Reading.Word h k => ((∑ τ ∈ T, Reading.count h τ ω.1 : ℕ) : ℝ))
        (Reading.returnPMF h k hk).toMeasure ∧
      ∫ ω, ((∑ τ ∈ T, Reading.count h τ ω.1 : ℕ) : ℝ) ∂(Reading.returnPMF h k hk).toMeasure = (T.card : ℝ) ∧
      (∫ ω, ((∑ τ ∈ T, Reading.count h τ ω.1 : ℕ) : ℝ) ∂(Reading.returnPMF h k hk).toMeasure) /
          (∫ ω, (Reading.turns ω.1 : ℝ) ∂(Reading.returnPMF h k hk).toMeasure) = T.card / 320) ∧
    (∀ (u₀ : ℝ) (D : Matrix Flag Flag ℝ), (∀ x y, HasDerivAt (fun u => Detection.law T u 0 x y) (D x y) u₀) →
      -(1 / 320 : ℝ) • (Matrix.of fun _ _ : Flag => (1 : ℝ)) =
        ((fun _ => (1 : ℝ)) ⬝ᵥ (D *ᵥ fun _ => (1 : ℝ)))⁻¹ •
          Matrix.vecMulVec (fun _ : Flag => (1 : ℝ)) (fun _ : Flag => (1 : ℝ))) ∧
    (∀ (lam : ℝ → ℝ) (v : ℝ → Flag → ℝ), DifferentiableAt ℝ lam 0 → DifferentiableAt ℝ v 0 →
      lam 0 = 4 → v 0 = (fun _ => 1) →
      (∀ᶠ j in nhds (0 : ℝ), Detection.weighted T (Real.exp j) *ᵥ v j = lam j • v j) →
      ∀ (u₀ : ℝ) (D E : Matrix Flag Flag ℝ),
        (∀ x y, HasDerivAt (fun u => Detection.law T u 0 x y) (D x y) u₀) →
        (∀ x y, HasDerivAt (fun j => Detection.law T (1 / 4) j x y) (E x y) 0) →
        deriv (fun j => 1 / lam j) 0 =
          -((fun _ => (1 : ℝ)) ⬝ᵥ (E *ᵥ fun _ => (1 : ℝ))) /
            ((fun _ => (1 : ℝ)) ⬝ᵥ (D *ᵥ fun _ => (1 : ℝ)))) := by
  refine ⟨fun f hf hsum => ⟨Detection.kept_eq_share hf hsum, Detection.kept_sum_share hf hsum T, ?_⟩,
    Detection.resolvent_pole, Detection.tendsto_residue, EndpointWeights.trace_marked_resolvent T,
    fun lam v hlam hv hlam0 hv0 heig => Detection.zero_rate T lam v hlam hv hlam0 hv0 heig,
    found_in_records h k hk T, fun u₀ D hD => Detection.residue_eq_div T u₀ D hD,
    fun lam v hlam hv hlam0 hv0 heig u₀ D E hD hE =>
      Detection.shift_eq_div T lam v hlam hv hlam0 hv0 heig u₀ D E hD hE⟩
  rw [Detection.kept_sum_share hf hsum T, (found_in_records h k hk T).2.2]

/-- **The test of the two ends**: its two outcomes sum to one and are forced, `Π₊ = Σ_p |pp⟩⟨pp|` and
`Π₋ = 1 - Π₊`; an end that is not resolved is, in the domain, the one uniform end of its total weight. -/
theorem two_outcomes (n : ℕ) :
    (∀ T : EndpointWeights.LabelTest n, T.plus + T.minus = 1 ∧
      T.plus = EndpointWeights.plusEffect n ℂ ∧ T.minus = 1 - EndpointWeights.plusEffect n ℂ) ∧
    (n ≠ 0 → ∀ a : ℝ, ∃! e : (EndStates.labels n).Physical,
      ((EndStates.labelChanges n).toDomain (EndStates.labelChanges_A2 n)).Fixed e ∧
        EndStates.totalWeight n e = a) :=
  ⟨fun T => ⟨T.add_eq, EndpointWeights.LabelTest.plus_eq T, EndpointWeights.LabelTest.minus_eq T⟩,
    fun hn a => EndStates.existsUnique_fixed hn a⟩

/-- **The return probability of every scattering that obeys the constraint for the renamings**: on three or
more lines a unitary scattering that the renamings of the lines leave unchanged in every outcome returns on
every line with the probability `|m - 1 + e^{iδ}|²/m²` for one phase `δ`. -/
theorem return_probability (m : ℕ) (hm : 3 ≤ m) (Ξ : Matrix (Fin m) (Fin m) ℂ) (hu : Ξᴴ * Ξ = 1)
    (hA : (renameChanges Ξ).A2) :
    ∃ δ : ℝ, ∀ t, Complex.normSq (Ξ t t) = EndpointWeights.retProb m δ := by
  obtain ⟨θ, φ, hΞ⟩ := (renameChanges_A2_iff_freeXi hm hu).1 hA
  refine ⟨φ, fun t => ?_⟩
  rw [hΞ, EndpointWeights.junction_diag m (by omega) θ φ t, Complex.normSq_mul,
    Complex.normSq_eq_norm_sq (Complex.exp (θ * Complex.I)), Complex.norm_exp_ofReal_mul_I, one_pow,
    one_mul]
  rfl

/-- **The two kinds of detector give one probability.** For the pair with a frame: the two constraints (the
outcome 'the same label at the two ends' has one probability with the second system and with the system itself
as it was earlier) hold exactly at the phase `π`; the step of both systems satisfies them on five lines and on
three; and with the numbers of lines and of labels unknown, one common phase forces the phase `π` and the
numbers `(5, 10)` and `(3, 8)`. -/
theorem one_probability {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (Ω : PairState 4) (hrec : Ω.Reciprocal)
    (hmin : Ω.SmallestSharedMeasurement) (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) :
    (∀ δ5 δ3 : ℝ,
      ((detectorChange (EndpointWeights.retProb 5 δ5 / 10) (Recurrence.sameOutcome : ℝ)).A2 ∧
        (detectorChange (EndpointWeights.retProb 3 δ3 / 8) ((1 / 13) / (6 * (1 - 1 / 13)))).A2) ↔
        (∃ k : ℤ, δ5 = Real.pi + 2 * Real.pi * k) ∧ (∃ k : ℤ, δ3 = Real.pi + 2 * Real.pi * k)) ∧
    (∀ {x : Fin 5 → ℝ} (hx1 : ∑ t, x t ^ 2 = 1), Step.UnchangedOn γ Finset.univ x → ∀ t : Fin 5,
      (detectorChange (Step.nextLine Ω hγ x hx1 t t / 10) (Recurrence.sameOutcome : ℝ)).A2) ∧
    (∀ {M : Finset (Fin 5)}, M.card = 3 → ∀ {x : Fin 5 → ℝ}, (∀ t, t ∉ M → x t = 0) →
      ∀ (hx1 : ∑ t, x t ^ 2 = 1), Step.UnchangedOn γ M x → ∀ {t : Fin 5}, t ∈ M →
      ∀ (e : RestEnergy.Turn) {a : Flag}, a.1 = vEmpty →
        (detectorChange (Step.nextLine Ω hγ x hx1 t t / 8)
          ((∑' n, (EndpointWeights.cfCount n a : ℝ) / 4 ^ n) /
            (((Reference.reference e).card : ℝ) *
              (1 - ∑' n, (EndpointWeights.cfCount n a : ℝ) / 4 ^ n)))).A2) ∧
    (∀ (δ : ℝ) (m2 n2 m3 n3 : ℕ), m2 ∈ Finset.Icc 2 5 → n2 ∈ Finset.Icc 1 16 → m3 ∈ Finset.Icc 2 5 →
      n3 ∈ Finset.Icc 1 16 → EndpointWeights.retProb m2 δ / n2 = ((9 / 250 : ℚ) : ℝ) →
      EndpointWeights.retProb m3 δ / n3 = ((1 / 72 : ℚ) : ℝ) →
      (∃ k : ℤ, δ = Real.pi + 2 * Real.pi * k) ∧ (m2, n2) = (5, 10) ∧ (m3, n3) = (3, 8)) :=
  ⟨detectorChange_A2_iff_phases,
    fun hx1 hU t => step_detectorChange_five Ω hrec hmin hγ hx1 hU t,
    fun {_} hM {_} hx0 hx1 hU {_} ht e {_} ha =>
      step_detectorChange_three Ω hrec hmin hγ hM hx0 hx1 hU ht e ha,
    EndpointWeights.joint_solution⟩

/-! ## D. The solution -/

/-- The phase factor has the period `2π`. -/
theorem exp_add_two_pi (δ : ℝ) (k : ℤ) :
    Complex.exp (((δ + 2 * Real.pi * k : ℝ) : ℂ) * Complex.I) = Complex.exp ((δ : ℂ) * Complex.I) := by
  have e : ((δ + 2 * Real.pi * k : ℝ) : ℂ) * Complex.I =
      (δ : ℂ) * Complex.I + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The return amplitude has the period `2π` in the phase. -/
theorem retAmp_add_two_pi (m : ℕ) (δ : ℝ) (k : ℤ) :
    EndpointWeights.retAmp m (δ + 2 * Real.pi * k) = EndpointWeights.retAmp m δ := by
  unfold EndpointWeights.retAmp
  rw [exp_add_two_pi]

/-- **The return modulus at `δ + 2πk` is the return modulus at `δ`.** -/
theorem retModulus_add_two_pi (m : ℕ) (δ : ℝ) (k : ℤ) :
    EndpointWeights.retModulus m (δ + 2 * Real.pi * k) = EndpointWeights.retModulus m δ := by
  unfold EndpointWeights.retModulus
  rw [retAmp_add_two_pi]

/-- **The weights at the solution.** At every solution of the two equalities (one phase, the numbers of lines
and of labels unknown within their ranges), the weights that the two ends register with the test of the two
ends are the library's three weights: the numbers of lines and of labels are those of the solution, and the
phase is that of the solution up to its period. -/
theorem weights_at_solution (δ : ℝ) (m2 n2 m3 n3 : ℕ) (hm2 : m2 ∈ Finset.Icc 2 5)
    (hn2 : n2 ∈ Finset.Icc 1 16) (hm3 : m3 ∈ Finset.Icc 2 5) (hn3 : n3 ∈ Finset.Icc 1 16)
    (h2 : EndpointWeights.retProb m2 δ / n2 = ((9 / 250 : ℚ) : ℝ))
    (h3 : EndpointWeights.retProb m3 δ / n3 = ((1 / 72 : ℚ) : ℝ)) (c : ℝ) :
    EndpointWeights.registeredWeight (EndpointWeights.share 2) n2 (frameTest 2 n2)
        (EndpointWeights.retModulus m2 δ) c = EndpointWeights.weightTwo c ∧
      EndpointWeights.registeredWeight (EndpointWeights.share 3) n3 (frameTest 3 n3)
        (EndpointWeights.retModulus m3 δ) c = EndpointWeights.weightThree c ∧
      EndpointWeights.registeredWeight (EndpointWeights.share 1) n2 (frameTest 1 n2)
        (EndpointWeights.retModulus 1 δ) c = EndpointWeights.weightOne c := by
  obtain ⟨⟨k, hk⟩, h52, h38⟩ := EndpointWeights.joint_solution δ m2 n2 m3 n3 hm2 hn2 hm3 hn3 h2 h3
  simp only [Prod.mk.injEq] at h52 h38
  obtain ⟨rfl, rfl⟩ := h52
  obtain ⟨rfl, rfl⟩ := h38
  subst hk
  refine ⟨?_, ?_, ?_⟩
  · rw [retModulus_add_two_pi, frameTest_two]
    rfl
  · rw [retModulus_add_two_pi, frameTest_three]
    rfl
  · rw [retModulus_add_two_pi, frameTest_one 10 (by norm_num)]
    rfl

/-- **At one marked line and at two the two systems meet on the same two lines**, `{h, k}`, which the
generators of both frames keep. -/
theorem same_two_lines (h k : Fin 5) :
    EndpointWeights.markedLines h k 1 = EndpointWeights.markedLines h k 2 ∧
      EndpointWeights.markedLines h k 1 = {h, k} ∧
      (∀ X ∈ EndpointWeights.R1 h k, X ∈ EndpointWeights.presSub (EndpointWeights.markedLines h k 1)) ∧
      (∀ X ∈ EndpointWeights.R2 h k, X ∈ EndpointWeights.presSub (EndpointWeights.markedLines h k 2)) := by
  have e1 : EndpointWeights.markedLines h k 1 = {h, k} := rfl
  have e2 : EndpointWeights.markedLines h k 2 = {h, k} := rfl
  refine ⟨e1.trans e2.symm, e1, ?_, ?_⟩
  · rw [e1]
    exact EndpointWeights.R1_preserves_hk h k
  · rw [e2]
    exact EndpointWeights.R2_preserves_hk h k

/-- **The two terms.** The weights that the two ends register are the strengths of the four laws; the count of
a turn is the mean on the pair of what the changes of frame and of the roles keep; the mean of the detections
over a first return is `1836`; the mean reading of a first return is the rest energy, and the slope of the root
of the series of first returns, times `320`, is `i` times it. -/
theorem two_terms (e : ZMod 2) (h k : Fin 5) (hk : h ≠ k) :
    (∀ m : Flag → ℝ, (∀ x : Flag, x.1 = vEmpty → m x = 1 / 5) →
      (∀ x : Flag, x.1 ≠ vEmpty → m x = (1 / 4) * ∑ y, (B x y : ℝ) * m y) →
      EndpointWeights.weightZero (Real.exp (Recurrence.meanLogTransmission h m)) 1 = Strengths.strengthZero ∧
        EndpointWeights.weightOne Strengths.stepNorm = Strengths.strengthOne ∧
        EndpointWeights.weightTwo
            ((Recurrence.historyMatrix Recurrence.roundTrip (Recurrence.historyLength e))⁻¹ 0 0) =
          Strengths.strengthTwo e ∧
        EndpointWeights.weightThree 1 = Strengths.strengthThree ^ 2) ∧
    (∀ {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} {Ω : PairState 4} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (s : Fin 5),
      EarlierRecord.turnCount Ω hγ [] h s =
          (star (Comparison.pairVec Ω) ⬝ᵥ ((Comparison.L γ + γ h ⊗ₖ γ s) *ᵥ Comparison.pairVec Ω)).re ∧
        (star (Comparison.pairVec Ω) ⬝ᵥ ((γ h ⊗ₖ γ s) *ᵥ Comparison.pairVec Ω)).re = if h = s then 1 else 0) ∧
    ∫ ω, (Reading.detectionsOf h ω.1 : ℝ) ∂(Reading.returnPMF h k hk).toMeasure = 1836 ∧
    (MeasureTheory.Integrable (fun ω : Reading.Word h k => Reading.readY e h k ω.1)
        (Reading.returnPMF h k hk).toMeasure ∧
      ∫ ω, Reading.readY e h k ω.1 ∂(Reading.returnPMF h k hk).toMeasure = RestEnergy.restEnergyRatio) ∧
    ∃ z : ℝ → ℂ, ∃ z' : ℂ, z 0 = 1 ∧ HasDerivAt z z' 0 ∧
      (∀ᶠ v in nhds (0 : ℝ), ∫ ω, z v ^ Reading.turns ω.1 *
        Complex.exp (-(Complex.I * (v : ℂ) * (Reading.readY e h k ω.1 : ℂ)))
          ∂(Reading.returnPMF h k hk).toMeasure = 1) ∧
      z' * ((∫ ω, (Reading.turns ω.1 : ℝ) ∂(Reading.returnPMF h k hk).toMeasure : ℝ) : ℂ) =
        Complex.I * ((∫ ω, Reading.readY e h k ω.1 ∂(Reading.returnPMF h k hk).toMeasure : ℝ) : ℂ) ∧
      z' * 320 = Complex.I * RestEnergy.restEnergyRatio :=
  ⟨fun m hY hE => RegisteredStrengths.strengths_registered e h m hY hE,
    fun hγ s => Comparison.count_of_turn hγ h s, Reading.mean_detections_return h k hk,
    Reading.mean_readY e h k hk, Reading.root_slope_walk e h k hk⟩

end

end ClosedDescription.TwoDetectors
