import Mathlib
import ClosedDescription.FromTwoAssumptions
import ClosedDescription.Assumptions.OneProbability
import ClosedDescription.Turns.TurnWalk
import ClosedDescription.Turns.TurnWalkBridge
import ClosedDescription.Source.TurnMarks
import ClosedDescription.Weights.LabelSet
import ClosedDescription.Weights.FourWeights
import ClosedDescription.Return.RestRatio

/-!
# From mathematical axioms to physical facts

The line in one statement. No assumption about nature is declared: the statement rests on the three standard
axioms of the logic and on nothing else. Its two hypotheses say what is described.

* **The equation of the pair.** One fact has one probability: the probability of the description of a pure pair
  of two systems is a function of the record without the names of the two systems, in exactly one way
  (`OneProbabilityForThePair`). It holds exactly when the exchange of the two systems, with their settings and
  readings, keeps every probability (`oneProbabilityForThePair_iff`); a pair that does not solve it is a pair
  whose two systems can be told apart (`PairState.examplePair_not_factors`).
* **The scope.** The pair admits the smallest shared test (`PairState.SelectsSmallestUnit`).

What follows from the two (`from_axioms_to_facts`), every object defined on the figure and no definition holding
a number of the result:

* the unit: four amplitudes, a frame of five shared observables, and a direction that no renaming of the five
  lines changes;
* the matrix of the turns: its entry is what passes at the junction over all that does not stay;
* the marks of a turn: the sets of lines that hold none or all of its three other lines;
* the labels of an end: the ten joint outcomes with two lines, the one set that every renaming of the lines
  keeps and on which the reading on the walk is the reading at the endpoint;
* the four weights, each enclosed, with `137.035999177079 < 1/π₂ < 137.035999177080`;
* the ratio of the rest energies, `1836.152673412073 < R < 1836.152673412075`.

Thing: a pure pair of two systems with any number of amplitudes, and the figure that it gives (the sixteen joint outcomes with their five lines, their arrivals and turns).
Unknown: what the equation of the pair and the scope leave: the unit, the matrix of the turns, the marks, the labels, the four weights, the ratio of the rest energies.
Uses: `PairState.swapChanges_A2_iff_factors`; `FromTwoAssumptions.from_two_assumptions_every_number`; `TurnWalkBridge.turnWalk_eq`; `TurnMarks.isMark_iff`; `LabelSet.labels_unique`; `FourWeights.weight_enclosures`; `RestRatio.restRatio_enclosure`.
Gives: `OneProbabilityForThePair`, `oneProbabilityForThePair_iff`, `from_axioms_to_facts`.
-/

namespace ClosedDescription.FromAxiomsToFacts

/-- **The equation of the pair: one fact has one probability.** The probability of the description of the pair
is a function of the record without the names of the two systems, and that function is the only one. -/
def OneProbabilityForThePair {n : ℕ} (Ω : PairState n) : Prop :=
  ∃! Pbar : OneProbability.Unlabelled (fun (_ : Unit)
      (h : List (Participant × Instrument n Bool × Bool)) =>
        Description.exchange Participant.first Participant.second h) → ℝ,
    (Ω.description Bool).prob = Pbar ∘ OneProbability.unlabel _

/-- The equation of the pair holds exactly when the exchange of the two systems keeps every probability. -/
theorem oneProbabilityForThePair_iff {n : ℕ} (Ω : PairState n) :
    OneProbabilityForThePair Ω ↔
      ((Ω.description Bool).swapChanges Participant.first Participant.second).A2 :=
  (PairState.swapChanges_A2_iff_factors Ω).symm

/-- **From mathematical axioms to physical facts.** For a pure pair with any number of amplitudes whose
probability is a function of the record without the names of its two systems, and which admits the smallest
shared test: the pair has four amplitudes, a frame of five shared observables and a direction that no renaming
of the five lines changes; the entry of the matrix of the turns is what passes at the junction over all that
does not stay; the marks of a turn are the sets of lines that hold none or all of its three other lines; the
labels of an end are the ten joint outcomes with two lines; the four weights and the ratio of the rest energies
are enclosed. -/
theorem from_axioms_to_facts {n : ℕ} (Ω : PairState n)
    (hfact : OneProbabilityForThePair Ω) (hsel : Ω.SelectsSmallestUnit) :
    ∃ h4 : n = 4,
    ∃ (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (hγ : IsFrame ((2 : ℂ) • (h4 ▸ Ω : PairState 4).B) γ)
      (u : Fin 5 → ℝ) (hu1 : ∑ t, u t ^ 2 = 1), Step.UnchangedOn γ Finset.univ u ∧
    (∀ i j : Fin (Finset.univ : Finset (Fin 5)).card, i ≠ j →
      ∀ τ τ' : TurnWalk.Turn, τ'.1.1 = τ.target →
        ((TurnWalk.turnWalk τ' τ : ℚ) : ℝ) =
          ‖Step.junction (h4 ▸ Ω : PairState 4) hγ Finset.univ u hu1 i j‖ ^ 2 /
            (1 - ‖Step.junction (h4 ▸ Ω : PairState 4) hγ Finset.univ u hu1 i i‖ ^ 2)) ∧
    (∀ h k : Fin 5, h ≠ k → ∀ D : Finset (Fin 5),
      TurnMarks.IsMark h k D ↔ Disjoint D (TurnMarks.others h k) ∨ TurnMarks.others h k ⊆ D) ∧
    (∀ Y : Finset Problem.Graph.Vtx, Y.Nonempty →
      (∀ π : Equiv.Perm (Fin 5), Y.image (LabelSet.rename π) = Y) →
        ((LabelSet.walkReading Y : ℝ) = LabelSet.endReading Y ↔ Y = LabelSet.twoLine)) ∧
    ∀ (h k : Fin 5) (hhk : h ≠ k) (e : ZMod 2),
      (((5.906152493e-39 : ℝ) < FourWeights.weight h k hhk e 0 ∧
          FourWeights.weight h k hhk e 0 < 5.906152494e-39) ∧
        ((1.0268268587e-5 : ℝ) < FourWeights.weight h k hhk e 1 ∧
          FourWeights.weight h k hhk e 1 < 1.0268268588e-5) ∧
        ((137.035999177079 : ℝ) < (FourWeights.weight h k hhk e 2)⁻¹ ∧
          (FourWeights.weight h k hhk e 2)⁻¹ < 137.035999177080) ∧
        ((0.117851130197 : ℝ) < Real.sqrt (FourWeights.weight h k hhk e 3) ∧
          Real.sqrt (FourWeights.weight h k hhk e 3) < 0.117851130198)) ∧
      ((1836.152673412073 : ℝ) < RestRatio.restRatio h k hhk e ∧
        RestRatio.restRatio h k hhk e < 1836.152673412075) := by
  obtain ⟨h4, γ, hγ, u, hu1, hU, hwalk, -, -⟩ :=
    FromTwoAssumptions.from_two_assumptions_every_number Ω ((oneProbabilityForThePair_iff Ω).mp hfact) hsel
  refine ⟨h4, γ, hγ, u, hu1, hU, ?_, ?_, ?_, ?_⟩
  · intro i j hij τ τ' hτ
    rw [TurnWalkBridge.turnWalk_eq]
    exact hwalk i j hij τ τ' hτ
  · intro h k hhk D
    exact TurnMarks.isMark_iff hhk
  · intro Y hne hY
    exact LabelSet.labels_unique hne hY
  · intro h k hhk e
    exact ⟨FourWeights.weight_enclosures hhk e, RestRatio.restRatio_enclosure hhk e⟩

end ClosedDescription.FromAxiomsToFacts
