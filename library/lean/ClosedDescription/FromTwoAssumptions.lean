import Mathlib
import ClosedDescription.Assumptions.ClosedDomain
import ClosedDescription.Unit.SmallestUnit
import ClosedDescription.Unit.Uniqueness
import ClosedDescription.Unit.TwoDescriptions
import ClosedDescription.Turns.Step
import ClosedDescription.Unit.SharedRecords
import ClosedDescription.Return.RestEnergy
import ClosedDescription.Ends.Reference
import ClosedDescription.Unit.EarlierRecord
import ClosedDescription.Unit.Comparison
import ClosedDescription.Ends.EndpointWeights
import ClosedDescription.History.RepeatedReturns
import ClosedDescription.History.Strengths
import ClosedDescription.History.Recurrence
import ClosedDescription.Ends.Detection
import ClosedDescription.Ends.RegisteredStrengths
import ClosedDescription.Return.Reading
import ClosedDescription.Turns.WalkNumbers
import ClosedDescription.Return.ReadingNumbers
import ClosedDescription.History.OneShift
import ClosedDescription.Ends.DetectionRecords
import ClosedDescription.Return.RecurrencePhase

/-!
# From the two assumptions to the numbers

A pair of systems, each the detector of the other, with two hypotheses on the pair and no other: the
constraint for the exchange of the two systems (`hA2`) and the selection of the smallest unit (`hsel`).
This chapter states in one place the line from these two hypotheses to the strengths of the four laws and to
the rest energy. Every theorem is a composition of theorems of the library; every number in the two results
is a quantity constructed from the pair, or from the walk whose entries are probabilities of the
description of the pair.

* **The pair and its frame.** Four amplitudes, the reciprocity, the smallest shared measurement, `B Bᴴ = 1/4`
  and `Bᵀ = -B`, for every number of amplitudes (`the_pair`). Twice the coefficients is a pairing, a frame of
  it exists, every frame has a unit direction that the even renamings of the five lines leave unchanged, and
  the junction of the five lines keeps `3/5` of each line and passes `2/5` to each other one (`the_frame`).
* **The walk.** The entry of the walk on the transitions is what passes to one other line over all that does
  not stay, `(2/5)²/(1 - (3/5)²) = 1/4`; it is the probability, in the shared description of the pair and
  given a change of line, that the next transition is that one (`the_walk`).
* **The strength of the law of two marked lines** (`second_strength`): the share of the transitions along
  the line among those that start outside the reference, times what stays at the junction squared over the
  number of joint outcomes with two lines, times the sum over the recurrences; the weight of one recurrence
  is the probability of the same outcome per mean step of a first return, times the overlap, over the norm
  of a recurrence; on records of a detection the weight of the events of the frame, summed over the
  recurrences, is the strength; its inverse lies in `(137.035999177079, 137.035999177080)`.
* **The four strengths on records** (`four_strengths`): three marked lines give the square of the strength,
  two the strength as above, one the strength with the norm of one step, none the strength with the mean
  logarithm of the transmission; the totals are what stays at the junction of five and of three lines.
* **The rest energy** (`rest_energy`): the count of a transition is a mean on the pair; the rest energy is
  the mean count of a first return, plus the share of the endpoint times the mean of the closed returns, plus
  the one negative root of the level equation; the powers of the amplitude of a recurrence at the level
  turn with it; it is the mean reading; it lies in `(1836.152673412073, 1836.152673412075)`.
* **One statement** (`from_two_assumptions`), and the same for every number of amplitudes
  (`from_two_assumptions_every_number`, with the pair read at four amplitudes).

Thing: a pair of systems, each the detector of the other, under the two assumptions.
Unknown: the strengths of the four laws and the rest energy.
Uses: `PairState.four_amplitudes_of_A2_selection`, `PairState.reciprocal_smallest_of_A2_selection`, `PairState.SelectsSmallestUnit`; `PairState.isPairing_of_solution`; `IsFrame`, `IsPairing.exists_isFrame`; `Step.junction`, `Step.UnchangedOn`, `Step.exists_unchanged`; `WalkNumbers.card_univ_five`, `WalkNumbers.cast_turnWalk_of_target`, `WalkNumbers.turnWalk_eq_prob`, `WalkNumbers.norm_junction_five_ne`, `WalkNumbers.norm_junction_five_self`, `WalkNumbers.norm_junction_three_self`; `DetectionRecords.outside`, `DetectionRecords.outsideAlong`, `DetectionRecords.card_outside`, `DetectionRecords.card_outsideAlong`, `DetectionRecords.card_vtx_two`, `DetectionRecords.three_at_solution`, `DetectionRecords.two_at_solution`, `DetectionRecords.one_at_solution`, `DetectionRecords.zero_at_solution`; `OneShift.recurrence_sum_eq_inverse`; `Recurrence.sameOutcome`, `Recurrence.firstReturn`, `Recurrence.hasSum_steps_one`, `Recurrence.stepWeight_eq_rate`, `Recurrence.recurrenceWeight`, `Recurrence.recurrenceWeight_eq`, `Recurrence.hasSum_recurrence`, `Recurrence.inverse_strengthTwo`, `Recurrence.meanLogTransmission`; `RegisteredStrengths.weightZero_registered`, `RegisteredStrengths.weightOne_registered`, `RegisteredStrengths.weightTwo_registered`, `RegisteredStrengths.weightThree_registered`, `RegisteredStrengths.strengthThree_eq_sqrt`; `Strengths.strengthZero_enclosure`, `Strengths.strengthOne_enclosure`, `Strengths.strengthTwo_enclosure`, `Strengths.strengthThree_enclosure`; `EndpointWeights.retModulus_values`; `EarlierRecord.detections_eq_turnCount`; `Comparison.count_of_turn`, `Comparison.pairVec`, `Comparison.L`; `ReadingNumbers.transmissionLog_eq_mean`; `Reading.mean_detections_return`, `Reading.mean_readY`; `RestEnergy.restEnergyRatio`, `RestEnergy.level_neg`, `RestEnergy.level_root`, `RestEnergy.level_unique`, `RestEnergy.restEnergyRatio_enclosure`; `RecurrencePhase.amplitude`, `RecurrencePhase.amplitude_at_level`; Mathlib (`HasSum.mul_left`, `ExistsUnique.unique`, finite sums, inverses).
Gives: `the_pair`, `the_frame`, `the_walk`, `second_strength`, `four_strengths`, `rest_energy`, `from_two_assumptions`, `from_two_assumptions_every_number`.
-/

namespace ClosedDescription.FromTwoAssumptions

open scoped Matrix Kronecker

/-! ## The pair and its frame -/

/-- **The pair.** For every number of amplitudes, the constraint for the exchange of the two systems and the
selection of the smallest unit give four amplitudes, the reciprocity, the smallest shared measurement, each
system alone in the uniform state and antisymmetric coefficients. -/
theorem the_pair {n : ℕ} (Ω : PairState n)
    (hA2 : ((Ω.description Bool).swapChanges Participant.first Participant.second).A2)
    (hsel : Ω.SelectsSmallestUnit) :
    n = 4 ∧ Ω.Reciprocal ∧ Ω.SmallestSharedMeasurement ∧
      Ω.B * Ω.Bᴴ = (1 / 4 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ∧ Ω.Bᵀ = -Ω.B := by
  obtain ⟨h4, hBB, hT⟩ := Ω.four_amplitudes_of_A2_selection hA2 hsel
  obtain ⟨hrec, hmin⟩ := Ω.reciprocal_smallest_of_A2_selection hA2 hsel
  exact ⟨h4, hrec, hmin, hBB, hT⟩

/-- **The frame.** Twice the coefficients is a pairing; a frame of it exists; every frame has a unit direction
that the even renamings of the five lines leave unchanged; and for every such direction the junction of the
five lines keeps `3/5` of each line and passes `2/5` to each other one. -/
theorem the_frame (Ω : PairState 4)
    (hA2 : ((Ω.description Bool).swapChanges Participant.first Participant.second).A2)
    (hsel : Ω.SelectsSmallestUnit) :
    IsPairing ((2 : ℂ) • Ω.B) ∧
      (∃ γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ, IsFrame ((2 : ℂ) • Ω.B) γ) ∧
      ∀ (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (hγ : IsFrame ((2 : ℂ) • Ω.B) γ),
        (∃ u : Fin 5 → ℝ, ∑ t, u t ^ 2 = 1 ∧ Step.UnchangedOn γ Finset.univ u) ∧
        ∀ (u : Fin 5 → ℝ) (hu1 : ∑ t, u t ^ 2 = 1), Step.UnchangedOn γ Finset.univ u →
          ∀ i j : Fin (Finset.univ : Finset (Fin 5)).card,
            ‖Step.junction Ω hγ Finset.univ u hu1 i j‖ = if i = j then 3 / 5 else 2 / 5 := by
  obtain ⟨hrec, hmin⟩ := Ω.reciprocal_smallest_of_A2_selection hA2 hsel
  have hJ := PairState.isPairing_of_solution Ω hrec hmin
  refine ⟨hJ, hJ.exists_isFrame, fun γ hγ => ⟨?_, fun u hu1 hU i j => ?_⟩⟩
  · obtain ⟨u, -, hu1, hU⟩ :=
      Step.exists_unchanged (γ := γ) (M := Finset.univ) (Or.inr WalkNumbers.card_univ_five)
    exact ⟨u, hu1, hU⟩
  · split_ifs with hij
    · subst hij
      exact WalkNumbers.norm_junction_five_self hrec hmin hγ hu1 hU _
    · exact WalkNumbers.norm_junction_five_ne hrec hmin hγ hu1 hU hij

/-! ## The walk -/

/-- **The walk.** (a) The entry of the walk on the transitions is what passes to one other line over all that
does not stay. (b) It is the probability, in the shared description of the pair and given a change of line,
that the next transition is that one. -/
theorem the_walk (Ω : PairState 4)
    (hA2 : ((Ω.description Bool).swapChanges Participant.first Participant.second).A2)
    (hsel : Ω.SelectsSmallestUnit)
    {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ)
    {u : Fin 5 → ℝ} (hu1 : ∑ t, u t ^ 2 = 1) (hU : Step.UnchangedOn γ Finset.univ u) :
    (∀ i j : Fin (Finset.univ : Finset (Fin 5)).card, i ≠ j →
      ∀ τ τ' : RestEnergy.Turn, τ'.1.1 = τ.target →
        ((RestEnergy.turnWalk τ' τ : ℚ) : ℝ) =
          ‖Step.junction Ω hγ Finset.univ u hu1 i j‖ ^ 2 /
            (1 - ‖Step.junction Ω hγ Finset.univ u hu1 i i‖ ^ 2)) ∧
    ∀ (l : List (Participant × Direction × Fin 5)), l ≠ [] → ∀ t : Fin 5,
      (linesOf l).getLast? = some t →
      (Ω.sharedDescription γ hγ).prob (walkRecord Problem.Graph.vEmpty l) ≠ 0 →
      ∀ x : Direction, Unchanged (Finset.univ.erase t) {t} x.1 → x.1 t ^ 2 ≠ 1 →
      ∀ (p : Participant) (τ τ' : RestEnergy.Turn), τ.target = (walkEnd l, t) →
        ((RestEnergy.turnWalk τ' τ : ℚ) : ℝ) =
          if τ'.1.1 = τ.target then
            (Ω.sharedDescription γ hγ).prob
                (walkRecord Problem.Graph.vEmpty (l ++ [(p, x, τ'.1.2)])) /
              (∑ s ∈ Finset.univ.erase t,
                (Ω.sharedDescription γ hγ).prob (walkRecord Problem.Graph.vEmpty (l ++ [(p, x, s)])))
          else 0 := by
  obtain ⟨hrec, hmin⟩ := Ω.reciprocal_smallest_of_A2_selection hA2 hsel
  refine ⟨fun i j hij τ τ' hτ => ?_, fun l hl t hlast h0 x hx hxt p τ τ' hτ =>
    WalkNumbers.turnWalk_eq_prob hγ l hl t hlast h0 x hx hxt p τ τ' hτ⟩
  rw [WalkNumbers.cast_turnWalk_of_target hτ, WalkNumbers.norm_junction_five_ne hrec hmin hγ hu1 hU hij,
    WalkNumbers.norm_junction_five_self hrec hmin hγ hu1 hU i]
  norm_num

/-! ## The strengths, on records -/

/-- **The strength of the law of two marked lines.** (a) The formula: the share of the transitions along the
line among those that start outside the reference of a turn, times what stays at the junction squared over
the number of joint outcomes with two lines, times the sum over the recurrences. (b) The weight of one
recurrence: the probability of the same outcome per mean step of a first return, times the overlap, over
the norm of a recurrence. (c) On the records of a detection: the weight of the events of the frame, summed
over the recurrences, is the strength; the number of states is the number of joint outcomes with two lines.
(d) Its inverse lies in `(137.035999177079, 137.035999177080)`. -/
theorem second_strength (Ω : PairState 4)
    (hA2 : ((Ω.description Bool).swapChanges Participant.first Participant.second).A2)
    (hsel : Ω.SelectsSmallestUnit)
    {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ)
    {u : Fin 5 → ℝ} (hu1 : ∑ t, u t ^ 2 = 1) (hU : Step.UnchangedOn γ Finset.univ u)
    (i : Fin (Finset.univ : Finset (Fin 5)).card) (e₀ : RestEnergy.Turn) (e : ZMod 2) :
    Strengths.strengthTwo e =
        ((DetectionRecords.outsideAlong e₀).card : ℝ) / (DetectionRecords.outside e₀).card *
          (‖Step.junction Ω hγ Finset.univ u hu1 i i‖ ^ 2 /
            ((Finset.univ.filter fun x : Problem.Graph.Vtx => x.1.card = 2).card : ℝ)) *
          (1 - Recurrence.recurrenceWeight e)⁻¹ ∧
      Recurrence.recurrenceWeight e =
        (Recurrence.sameOutcome : ℝ) / (∑' m : ℕ, (m : ℝ) * Recurrence.firstReturn m) *
          RepeatedReturns.overlap / Recurrence.historyLength e ∧
      ((∀ w : RestEnergy.Turn × Fin 10 × Fin 10 → ℝ,
          (∀ y z, Detection.KeptByExchanges fun τ => w (τ, y, z)) →
          (∀ (σ σ' : Equiv.Perm (Fin 10)) τ y z, w (τ, σ y, σ' z) = w (τ, y, z)) →
          ∑ τ ∈ DetectionRecords.outside e₀, ∑ y, ∑ z, w (τ, y, z) =
            ‖Step.junction Ω hγ Finset.univ u hu1 i i‖ ^ 2 →
          HasSum (fun j : ℕ => (∑ τ ∈ DetectionRecords.outsideAlong e₀, ∑ y, w (τ, y, y)) *
            Recurrence.recurrenceWeight e ^ j) (Strengths.strengthTwo e)) ∧
        Fintype.card (Fin 10) = (Finset.univ.filter fun x : Problem.Graph.Vtx => x.1.card = 2).card) ∧
      (137.035999177079 : ℝ) < (Strengths.strengthTwo e)⁻¹ ∧
        (Strengths.strengthTwo e)⁻¹ < 137.035999177080 := by
  obtain ⟨hrec, hmin⟩ := Ω.reciprocal_smallest_of_A2_selection hA2 hsel
  have hstay := WalkNumbers.norm_junction_five_self hrec hmin hγ hu1 hU i
  refine ⟨?_, ?_, ⟨fun w hτ hσ htot => ?_, ?_⟩, Strengths.strengthTwo_enclosure e⟩
  · rw [DetectionRecords.card_outsideAlong, DetectionRecords.card_outside, DetectionRecords.card_vtx_two,
      hstay]
    calc Strengths.strengthTwo e = ((Strengths.strengthTwo e)⁻¹)⁻¹ := (inv_inv _).symm
      _ = (3700 / 27 * (1 - Recurrence.recurrenceWeight e))⁻¹ := by
          rw [Recurrence.inverse_strengthTwo e]
      _ = _ := by
          rw [mul_inv]
          congr 1
          norm_num
  · rw [Recurrence.recurrenceWeight_eq e, Recurrence.stepWeight_eq_rate,
      Recurrence.hasSum_steps_one.tsum_eq]
  · have htot' : ∑ τ ∈ DetectionRecords.outside e₀, ∑ y, ∑ z, w (τ, y, z) =
        EndpointWeights.retModulus 5 Real.pi ^ 2 := by
      rw [htot, hstay, EndpointWeights.retModulus_values.2.1]
    obtain ⟨-, hc⟩ := DetectionRecords.two_at_solution e₀ w hτ hσ htot'
    have hval : (∑ τ ∈ DetectionRecords.outsideAlong e₀, ∑ y, w (τ, y, y)) *
        (1 / (1 - Recurrence.recurrenceWeight e)) = Strengths.strengthTwo e := by
      rw [hc, ← (OneShift.recurrence_sum_eq_inverse e).2, RegisteredStrengths.weightTwo_registered e]
    rw [← hval]
    exact (Recurrence.hasSum_recurrence e).mul_left _
  · rw [Fintype.card_fin, DetectionRecords.card_vtx_two]

/-- **The four strengths on records.** For weights on the records of a detection that the exchanges of the
walk and the renamings of each end keep, with the totals at the solution: three marked lines give the square
of the strength and the strength is its square root; two give the strength as in `second_strength`; one,
times the norm of one step, gives the strength; none, with the mean logarithm of the transmission, gives the
strength. The totals are what stays at the junction of five lines and of any three lines. The four
enclosures. -/
theorem four_strengths (Ω : PairState 4)
    (hA2 : ((Ω.description Bool).swapChanges Participant.first Participant.second).A2)
    (hsel : Ω.SelectsSmallestUnit)
    {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ)
    {u : Fin 5 → ℝ} (hu1 : ∑ t, u t ^ 2 = 1) (hU : Step.UnchangedOn γ Finset.univ u)
    (i : Fin (Finset.univ : Finset (Fin 5)).card) (e₀ : RestEnergy.Turn) (e : ZMod 2)
    (h : Fin 5) (m : Problem.Graph.Flag → ℝ)
    (hY : ∀ x : Problem.Graph.Flag, x.1 = Problem.Graph.vEmpty → m x = 1 / 5)
    (hE : ∀ x : Problem.Graph.Flag, x.1 ≠ Problem.Graph.vEmpty →
      m x = (1 / 4) * ∑ y, (Problem.Graph.B x y : ℝ) * m y) :
    (∀ w : RestEnergy.Turn × Fin 8 × Fin 8 → ℝ,
        (∀ y z, Detection.KeptByExchanges fun τ => w (τ, y, z)) →
        (∀ (σ σ' : Equiv.Perm (Fin 8)) τ y z, w (τ, σ y, σ' z) = w (τ, y, z)) →
        ∑ τ ∈ DetectionRecords.outside e₀, ∑ y, ∑ z, w (τ, y, z) =
          EndpointWeights.retModulus 3 Real.pi ^ 2 →
        ∑ τ ∈ DetectionRecords.outside e₀, ∑ y, w (τ, y, y) = Strengths.strengthThree ^ 2 ∧
          Strengths.strengthThree = Real.sqrt (∑ τ ∈ DetectionRecords.outside e₀, ∑ y, w (τ, y, y))) ∧
    ((∀ w : RestEnergy.Turn × Fin 10 × Fin 10 → ℝ,
        (∀ y z, Detection.KeptByExchanges fun τ => w (τ, y, z)) →
        (∀ (σ σ' : Equiv.Perm (Fin 10)) τ y z, w (τ, σ y, σ' z) = w (τ, y, z)) →
        ∑ τ ∈ DetectionRecords.outside e₀, ∑ y, ∑ z, w (τ, y, z) =
          ‖Step.junction Ω hγ Finset.univ u hu1 i i‖ ^ 2 →
        HasSum (fun j : ℕ => (∑ τ ∈ DetectionRecords.outsideAlong e₀, ∑ y, w (τ, y, y)) *
          Recurrence.recurrenceWeight e ^ j) (Strengths.strengthTwo e)) ∧
      Fintype.card (Fin 10) = (Finset.univ.filter fun x : Problem.Graph.Vtx => x.1.card = 2).card) ∧
    (∀ w : RestEnergy.Turn × RestEnergy.Turn × Fin 10 × Fin 10 → ℝ,
        (∀ β y z, Detection.KeptByExchanges fun α => w (α, β, y, z)) →
        (∀ α y z, Detection.KeptByExchanges fun β => w (α, β, y, z)) →
        (∀ (σ σ' : Equiv.Perm (Fin 10)) α β y z, w (α, β, σ y, σ' z) = w (α, β, y, z)) →
        ∑ α ∈ DetectionRecords.outside e₀, ∑ β ∈ DetectionRecords.outside e₀, ∑ y, ∑ z, w (α, β, y, z) =
          EndpointWeights.retModulus 1 Real.pi ^ 2 →
        ∀ α β : RestEnergy.Turn,
          (∑ y, ∑ z, (if y = z then 0 else w (α, β, y, z))) * Strengths.stepNorm =
            Strengths.strengthOne) ∧
    (∀ w : RestEnergy.Turn × Fin 1 × Fin 1 → ℝ,
        (∀ y z, Detection.KeptByExchanges fun τ => w (τ, y, z)) →
        (∀ (σ σ' : Equiv.Perm (Fin 1)) τ y z, w (τ, σ y, σ' z) = w (τ, y, z)) →
        ∑ τ ∈ DetectionRecords.outside e₀, ∑ y, ∑ z, w (τ, y, z) =
          Real.exp (Recurrence.meanLogTransmission h m) ^ 2 →
        ∑ τ ∈ DetectionRecords.outside e₀, w (τ, 0, 0) = Strengths.strengthZero) ∧
    EndpointWeights.retModulus 5 Real.pi = ‖Step.junction Ω hγ Finset.univ u hu1 i i‖ ∧
    (∀ M : Finset (Fin 5), M.card = 3 → ∀ u' : Fin 5 → ℝ, (∀ t, t ∉ M → u' t = 0) →
      ∀ hu1' : ∑ t, u' t ^ 2 = 1, Step.UnchangedOn γ M u' → ∀ i' : Fin M.card,
        EndpointWeights.retModulus 3 Real.pi = ‖Step.junction Ω hγ M u' hu1' i' i'‖) ∧
    ((5.906152493e-39 : ℝ) < Strengths.strengthZero ∧ Strengths.strengthZero < 5.906152494e-39) ∧
    ((1.0268268587e-5 : ℝ) < Strengths.strengthOne ∧ Strengths.strengthOne < 1.0268268588e-5) ∧
    ((137.035999177079 : ℝ) < (Strengths.strengthTwo e)⁻¹ ∧
      (Strengths.strengthTwo e)⁻¹ < 137.035999177080) ∧
    (0.117851130197 : ℝ) < Strengths.strengthThree ∧ Strengths.strengthThree < 0.117851130198 := by
  obtain ⟨hrec, hmin⟩ := Ω.reciprocal_smallest_of_A2_selection hA2 hsel
  have h4 := second_strength Ω hA2 hsel hγ hu1 hU i e₀ e
  refine ⟨fun w hτ hσ htot => ?_, h4.2.2.1, fun w hα hβ hσ htot α β => ?_, fun w hτ hσ htot => ?_,
    ?_, fun M hM u' hu0' hu1' hU' i' => ?_, Strengths.strengthZero_enclosure,
    Strengths.strengthOne_enclosure, Strengths.strengthTwo_enclosure e, Strengths.strengthThree_enclosure⟩
  · obtain ⟨h3, -⟩ := DetectionRecords.three_at_solution e₀ w hτ hσ htot
    refine ⟨h3.trans RegisteredStrengths.weightThree_registered, ?_⟩
    rw [h3]
    exact RegisteredStrengths.strengthThree_eq_sqrt
  · obtain ⟨-, h1⟩ := DetectionRecords.one_at_solution e₀ w hα hβ hσ htot α β
    exact (h1 Strengths.stepNorm).trans RegisteredStrengths.weightOne_registered
  · obtain ⟨h0, -⟩ := DetectionRecords.zero_at_solution e₀ _ w hτ hσ htot
    exact h0.trans (RegisteredStrengths.weightZero_registered h m hY hE)
  · exact EndpointWeights.retModulus_values.2.1.trans
      (WalkNumbers.norm_junction_five_self hrec hmin hγ hu1 hU i).symm
  · exact EndpointWeights.retModulus_values.2.2.trans
      (WalkNumbers.norm_junction_three_self hrec hmin hγ hM hu0' hu1' hU' i').symm

/-! ## The rest energy -/

/-- **The rest energy.** (a) The count of a transition is a mean on the pair. (b) The rest energy is the mean
count of a first return, plus the share of the endpoint times the mean of the closed returns, plus the level.
(c) The level is the one negative root of the level equation. (d) The powers of the amplitude of a
recurrence at the level tend to the phase of the rest energy. (e) The rest energy is the mean reading.
(f) It lies in `(1836.152673412073, 1836.152673412075)`. -/
theorem rest_energy (Ω : PairState 4)
    (hA2 : ((Ω.description Bool).swapChanges Participant.first Participant.second).A2)
    (hsel : Ω.SelectsSmallestUnit)
    {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ)
    (h k : Fin 5) (hk : h ≠ k) (e : ZMod 2) (r : RestEnergy.Turn) :
    (∀ τ : RestEnergy.Turn, (RestEnergy.detections h τ : ℝ) =
      if τ.1.1 ∈ Reference.reference (Reference.originTurn k h hk) then 0
      else (star (Comparison.pairVec Ω) ⬝ᵥ
        ((Comparison.L γ + γ h ⊗ₖ γ τ.1.2) *ᵥ Comparison.pairVec Ω)).re) ∧
    RestEnergy.restEnergyRatio =
      ∫ ω, (Reading.detectionsOf h ω.1 : ℝ) ∂(Reading.returnPMF h k hk).toMeasure +
        ((Finset.univ.filter fun τ : RestEnergy.Turn =>
            τ.1.1 ∈ Reference.reference r ∧ τ.target ∈ Reference.reference r).card : ℝ) /
          ((Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.1 ∈ Reference.reference r).card : ℝ) *
          ∫ ω, Reading.readX h k ω.1 ∂(Reading.returnPMF h k hk).toMeasure +
        RestEnergy.level ∧
    (RestEnergy.level < 0 ∧ RestEnergy.levelEquation RestEnergy.level = 0 ∧
      ∀ s : ℝ, s < 0 → RestEnergy.levelEquation s = 0 → s = RestEnergy.level) ∧
    (∀ v : ℝ, Filter.Tendsto
      (fun j : ℕ => RecurrencePhase.amplitude h k hk RestEnergy.level (v / ((j : ℝ) + 1)) ^ (j + 1))
      Filter.atTop (nhds (Complex.exp (-(Complex.I * v * RestEnergy.restEnergyRatio))))) ∧
    ∫ ω, Reading.readY e h k ω.1 ∂(Reading.returnPMF h k hk).toMeasure = RestEnergy.restEnergyRatio ∧
    (1836.152673412073 : ℝ) < RestEnergy.restEnergyRatio ∧
      RestEnergy.restEnergyRatio < 1836.152673412075 := by
  refine ⟨fun τ => ?_, ?_, ⟨RestEnergy.level_neg, RestEnergy.level_root, fun s hs hs0 =>
    RestEnergy.level_unique.unique ⟨hs, hs0⟩ ⟨RestEnergy.level_neg, RestEnergy.level_root⟩⟩,
    fun v => (RecurrencePhase.amplitude_at_level e h k hk v).1, (Reading.mean_readY e h k hk).2,
    RestEnergy.restEnergyRatio_enclosure⟩
  · rw [EarlierRecord.detections_eq_turnCount Ω hγ k h hk τ, (Comparison.count_of_turn hγ h τ.1.2).1]
  · rw [Reading.mean_detections_return h k hk, ← ReadingNumbers.transmissionLog_eq_mean r h k hk]
    rfl

/-! ## One statement -/

/-- **From the two assumptions to the numbers.** Under the constraint for the exchange of the two systems and
the selection of the smallest unit there are a frame and a direction that the renamings leave unchanged for
which the entry of the walk is what passes over all that does not stay, the strength of the law of two
marked lines is its formula, its sum on records and its enclosure, and the rest energy is its formula, the
mean reading, the rate of the phase of a recurrence and its enclosure. -/
theorem from_two_assumptions (Ω : PairState 4)
    (hA2 : ((Ω.description Bool).swapChanges Participant.first Participant.second).A2)
    (hsel : Ω.SelectsSmallestUnit) :
    ∃ (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (u : Fin 5 → ℝ)
      (hu1 : ∑ t, u t ^ 2 = 1), Step.UnchangedOn γ Finset.univ u ∧
    (∀ i j : Fin (Finset.univ : Finset (Fin 5)).card, i ≠ j →
      ∀ τ τ' : RestEnergy.Turn, τ'.1.1 = τ.target →
        ((RestEnergy.turnWalk τ' τ : ℚ) : ℝ) =
          ‖Step.junction Ω hγ Finset.univ u hu1 i j‖ ^ 2 /
            (1 - ‖Step.junction Ω hγ Finset.univ u hu1 i i‖ ^ 2)) ∧
    (∀ (i : Fin (Finset.univ : Finset (Fin 5)).card) (e₀ : RestEnergy.Turn) (e : ZMod 2),
      Strengths.strengthTwo e =
          ((DetectionRecords.outsideAlong e₀).card : ℝ) / (DetectionRecords.outside e₀).card *
            (‖Step.junction Ω hγ Finset.univ u hu1 i i‖ ^ 2 /
              ((Finset.univ.filter fun x : Problem.Graph.Vtx => x.1.card = 2).card : ℝ)) *
            (1 - Recurrence.recurrenceWeight e)⁻¹ ∧
        Recurrence.recurrenceWeight e =
          (Recurrence.sameOutcome : ℝ) / (∑' m : ℕ, (m : ℝ) * Recurrence.firstReturn m) *
            RepeatedReturns.overlap / Recurrence.historyLength e ∧
        ((∀ w : RestEnergy.Turn × Fin 10 × Fin 10 → ℝ,
            (∀ y z, Detection.KeptByExchanges fun τ => w (τ, y, z)) →
            (∀ (σ σ' : Equiv.Perm (Fin 10)) τ y z, w (τ, σ y, σ' z) = w (τ, y, z)) →
            ∑ τ ∈ DetectionRecords.outside e₀, ∑ y, ∑ z, w (τ, y, z) =
              ‖Step.junction Ω hγ Finset.univ u hu1 i i‖ ^ 2 →
            HasSum (fun j : ℕ => (∑ τ ∈ DetectionRecords.outsideAlong e₀, ∑ y, w (τ, y, y)) *
              Recurrence.recurrenceWeight e ^ j) (Strengths.strengthTwo e)) ∧
          Fintype.card (Fin 10) = (Finset.univ.filter fun x : Problem.Graph.Vtx => x.1.card = 2).card) ∧
        (137.035999177079 : ℝ) < (Strengths.strengthTwo e)⁻¹ ∧
          (Strengths.strengthTwo e)⁻¹ < 137.035999177080) ∧
    (∀ (h k : Fin 5) (hk : h ≠ k) (e : ZMod 2) (r : RestEnergy.Turn),
      (∀ τ : RestEnergy.Turn, (RestEnergy.detections h τ : ℝ) =
        if τ.1.1 ∈ Reference.reference (Reference.originTurn k h hk) then 0
        else (star (Comparison.pairVec Ω) ⬝ᵥ
          ((Comparison.L γ + γ h ⊗ₖ γ τ.1.2) *ᵥ Comparison.pairVec Ω)).re) ∧
      RestEnergy.restEnergyRatio =
        ∫ ω, (Reading.detectionsOf h ω.1 : ℝ) ∂(Reading.returnPMF h k hk).toMeasure +
          ((Finset.univ.filter fun τ : RestEnergy.Turn =>
              τ.1.1 ∈ Reference.reference r ∧ τ.target ∈ Reference.reference r).card : ℝ) /
            ((Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.1 ∈ Reference.reference r).card : ℝ) *
            ∫ ω, Reading.readX h k ω.1 ∂(Reading.returnPMF h k hk).toMeasure +
          RestEnergy.level ∧
      (RestEnergy.level < 0 ∧ RestEnergy.levelEquation RestEnergy.level = 0 ∧
        ∀ s : ℝ, s < 0 → RestEnergy.levelEquation s = 0 → s = RestEnergy.level) ∧
      (∀ v : ℝ, Filter.Tendsto
        (fun j : ℕ => RecurrencePhase.amplitude h k hk RestEnergy.level (v / ((j : ℝ) + 1)) ^ (j + 1))
        Filter.atTop (nhds (Complex.exp (-(Complex.I * v * RestEnergy.restEnergyRatio))))) ∧
      ∫ ω, Reading.readY e h k ω.1 ∂(Reading.returnPMF h k hk).toMeasure = RestEnergy.restEnergyRatio ∧
      (1836.152673412073 : ℝ) < RestEnergy.restEnergyRatio ∧
        RestEnergy.restEnergyRatio < 1836.152673412075) := by
  obtain ⟨hrec, hmin⟩ := Ω.reciprocal_smallest_of_A2_selection hA2 hsel
  obtain ⟨γ, hγ⟩ := (PairState.isPairing_of_solution Ω hrec hmin).exists_isFrame
  obtain ⟨u, -, hu1, hU⟩ :=
    Step.exists_unchanged (γ := γ) (M := Finset.univ) (Or.inr WalkNumbers.card_univ_five)
  exact ⟨γ, hγ, u, hu1, hU, (the_walk Ω hA2 hsel hγ hu1 hU).1,
    fun i e₀ e => second_strength Ω hA2 hsel hγ hu1 hU i e₀ e,
    fun h k hk e r => rest_energy Ω hA2 hsel hγ h k hk e r⟩

/-- **The same for every number of amplitudes.** A pair with any number of amplitudes under the two
hypotheses has four, and the pair read at four amplitudes has the frame, the direction and the numbers of
`from_two_assumptions`. -/
theorem from_two_assumptions_every_number {n : ℕ} (Ω : PairState n)
    (hA2 : ((Ω.description Bool).swapChanges Participant.first Participant.second).A2)
    (hsel : Ω.SelectsSmallestUnit) :
    ∃ h4 : n = 4,
    ∃ (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (hγ : IsFrame ((2 : ℂ) • (h4 ▸ Ω : PairState 4).B) γ)
      (u : Fin 5 → ℝ) (hu1 : ∑ t, u t ^ 2 = 1), Step.UnchangedOn γ Finset.univ u ∧
    (∀ i j : Fin (Finset.univ : Finset (Fin 5)).card, i ≠ j →
      ∀ τ τ' : RestEnergy.Turn, τ'.1.1 = τ.target →
        ((RestEnergy.turnWalk τ' τ : ℚ) : ℝ) =
          ‖Step.junction (h4 ▸ Ω : PairState 4) hγ Finset.univ u hu1 i j‖ ^ 2 /
            (1 - ‖Step.junction (h4 ▸ Ω : PairState 4) hγ Finset.univ u hu1 i i‖ ^ 2)) ∧
    (∀ (i : Fin (Finset.univ : Finset (Fin 5)).card) (e₀ : RestEnergy.Turn) (e : ZMod 2),
      Strengths.strengthTwo e =
          ((DetectionRecords.outsideAlong e₀).card : ℝ) / (DetectionRecords.outside e₀).card *
            (‖Step.junction (h4 ▸ Ω : PairState 4) hγ Finset.univ u hu1 i i‖ ^ 2 /
              ((Finset.univ.filter fun x : Problem.Graph.Vtx => x.1.card = 2).card : ℝ)) *
            (1 - Recurrence.recurrenceWeight e)⁻¹ ∧
        Recurrence.recurrenceWeight e =
          (Recurrence.sameOutcome : ℝ) / (∑' m : ℕ, (m : ℝ) * Recurrence.firstReturn m) *
            RepeatedReturns.overlap / Recurrence.historyLength e ∧
        ((∀ w : RestEnergy.Turn × Fin 10 × Fin 10 → ℝ,
            (∀ y z, Detection.KeptByExchanges fun τ => w (τ, y, z)) →
            (∀ (σ σ' : Equiv.Perm (Fin 10)) τ y z, w (τ, σ y, σ' z) = w (τ, y, z)) →
            ∑ τ ∈ DetectionRecords.outside e₀, ∑ y, ∑ z, w (τ, y, z) =
              ‖Step.junction (h4 ▸ Ω : PairState 4) hγ Finset.univ u hu1 i i‖ ^ 2 →
            HasSum (fun j : ℕ => (∑ τ ∈ DetectionRecords.outsideAlong e₀, ∑ y, w (τ, y, y)) *
              Recurrence.recurrenceWeight e ^ j) (Strengths.strengthTwo e)) ∧
          Fintype.card (Fin 10) = (Finset.univ.filter fun x : Problem.Graph.Vtx => x.1.card = 2).card) ∧
        (137.035999177079 : ℝ) < (Strengths.strengthTwo e)⁻¹ ∧
          (Strengths.strengthTwo e)⁻¹ < 137.035999177080) ∧
    (∀ (h k : Fin 5) (hk : h ≠ k) (e : ZMod 2) (r : RestEnergy.Turn),
      (∀ τ : RestEnergy.Turn, (RestEnergy.detections h τ : ℝ) =
        if τ.1.1 ∈ Reference.reference (Reference.originTurn k h hk) then 0
        else (star (Comparison.pairVec (h4 ▸ Ω : PairState 4)) ⬝ᵥ
          ((Comparison.L γ + γ h ⊗ₖ γ τ.1.2) *ᵥ Comparison.pairVec (h4 ▸ Ω : PairState 4))).re) ∧
      RestEnergy.restEnergyRatio =
        ∫ ω, (Reading.detectionsOf h ω.1 : ℝ) ∂(Reading.returnPMF h k hk).toMeasure +
          ((Finset.univ.filter fun τ : RestEnergy.Turn =>
              τ.1.1 ∈ Reference.reference r ∧ τ.target ∈ Reference.reference r).card : ℝ) /
            ((Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.1 ∈ Reference.reference r).card : ℝ) *
            ∫ ω, Reading.readX h k ω.1 ∂(Reading.returnPMF h k hk).toMeasure +
          RestEnergy.level ∧
      (RestEnergy.level < 0 ∧ RestEnergy.levelEquation RestEnergy.level = 0 ∧
        ∀ s : ℝ, s < 0 → RestEnergy.levelEquation s = 0 → s = RestEnergy.level) ∧
      (∀ v : ℝ, Filter.Tendsto
        (fun j : ℕ => RecurrencePhase.amplitude h k hk RestEnergy.level (v / ((j : ℝ) + 1)) ^ (j + 1))
        Filter.atTop (nhds (Complex.exp (-(Complex.I * v * RestEnergy.restEnergyRatio))))) ∧
      ∫ ω, Reading.readY e h k ω.1 ∂(Reading.returnPMF h k hk).toMeasure = RestEnergy.restEnergyRatio ∧
      (1836.152673412073 : ℝ) < RestEnergy.restEnergyRatio ∧
        RestEnergy.restEnergyRatio < 1836.152673412075) := by
  obtain ⟨h4, -⟩ := the_pair Ω hA2 hsel
  subst h4
  exact ⟨rfl, from_two_assumptions Ω hA2 hsel⟩

end ClosedDescription.FromTwoAssumptions
