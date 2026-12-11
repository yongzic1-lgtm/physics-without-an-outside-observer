import Mathlib
import Problem.Graph
import Problem.Unit
import ClosedDescription.Assumptions.Assumptions
import ClosedDescription.Unit.Pairing
import ClosedDescription.Unit.SharedRecords
import ClosedDescription.Assumptions.ExchangeOfParts
import ClosedDescription.History.RepeatedReturns
import ClosedDescription.Turns.Step
import ClosedDescription.Assumptions.Constraints

/-!
# The second level: the histories

At every level the same four things: the first assumption gives the domain of the level (what some outcome
probability depends on); the smallest unit is selected in that domain and is the unknown of the level; the
second assumption on the smallest unit is the constraint; the solution leaves nothing free. At the first
level the pair of systems was solved: four amplitudes, five lines that anticommute, sixteen joint outcomes.
The solved pair brings new elements: what one system does at its end.

* **The step exists (A1).** When one system applies the line `t` at its end, the state of neither system
  alone changes (`B Bᴴ` and `Bᴴ B` stay as they are) and no reading of an instrument of one system detects
  it (`step_unseen_alone`); yet the shared test of every other line, which agreed with certainty, now
  disagrees with certainty: a probability of the two together depends on it, and the application is an
  element of the description, another than no application (`step_exists`).
* **The domain of the histories (A1).** A history is the list of lines that one system applies at its end,
  one after another (`applied`). Two histories are one state exactly when they end on the same joint
  outcome (`indistinguishable_iff_endpoint`, with either system for each, `applied_indistinguishable_iff`):
  the five shared tests read the end, and two coefficient matrices with one joint outcome are proportional,
  so with equal norms every continuation has the same probability. Which system is said to make a history
  is a name (`first_second_indistinguishable`). Every joint outcome is the end of a word, and the states of
  the histories are the sixteen joint outcomes, one to one (`domain_eq_outcomes`, `card_histories`).
* **The smallest unit, selected in that domain.** Next to the empty history lie five elements, one for each
  line, all different and none the empty one; the same line twice is the empty history; every other joint
  outcome is the end of two different lines and of no single one (`smallest_unit`, `steps_in_domain`). A
  history is a sequence of steps, and a step is not made of shorter histories.
* **The steps are of one kind (A2).** Every renaming of the lines keeps every probability, carries the step
  of the line `t` to the step of its image and each line to each, and renames the end of every history
  (`steps_one_kind`, `rename_domain`).
* **What the level solves.** The unknown is the amplitude with which a step follows a step. For a unitary
  matrix of these amplitudes on `m ≥ 3` lines the constraint for the renamings leaves exactly the family
  with one free phase; the constraint for the change 'a second system, or the system itself as it was
  earlier' holds exactly at the phase `π`; the step of both systems that the pair itself makes is that
  solution, with the weight `(1 - 2/m)²` of a repetition (`level_solution`).

Thing: the pair as solved at the first level, with what one system does at its end.
Unknown: the elements that these operations make (the histories), their domain, its smallest unit.
Uses: `Description.states`, `Kind.Indistinguishable`, `Kind.Physical`, `Kind.toPhysical`, `Kind.toPhysical_eq_iff` (the first module); `Kind.Changes.A2` (`TwoAssumptions`); `Participant`, `PairState`, `Instrument`, `PairState.description`, `PairState.after`, `PairState.after_append_first`, `PairState.after_append_second`, `operationOf_nil`, `trace_mul_self_left`, `trace_mul_self_right`, `PairState.Reciprocal` (`Pairing`); `PairState.SmallestSharedMeasurement` (`SharedMeasurement`); `IsPairing`; `IsFrame`; `SharedSetting`, `Direction.rename`, `lineDir`, `lineSum_lineDir`, `applyInst`, `applyInst_true`, `PairState.sharedDescription`, `prob_eq`, `runFrom`, `runFrom_append`, `runFrom_singleton`, `runFrom_smul`, `pairNorm`, `pairNorm_B`, `pairNorm_zero`, `pairNorm_smul`, `pairNorm_lineApply`, `IsFrame.B_mul_transpose`, `IsFrame.line_unitary`, `IsFrame.line_transpose_herm`, `IsFrame.line_transpose_sq`, `HasOutcome`, `hasOutcome_B`, `hasOutcome_lineApply`, `hasOutcome_proportional`, `sharedOp_test_true_keep`, `sharedOp_test_true_kill`, `mem_step_iff`, `step_injective`, `renameSetting`, `prob_rename` (`SharedRecords`); `prob_test_true`, `lineParts`, `Description.AloneIndistinguishable`, `Description.A2For`, `lineParts_aloneIndistinguishable`, `sharedDescription_A2For_lineParts` (`ExchangeOfParts`); `RepeatedReturns.endpoint`, `RepeatedReturns.step_vEmpty_ne`; `Vtx`, `step`, `g`, `vEmpty`, `card_vertices` (`Problem.Graph`); `Step.junction`, `Step.junction_unitary`, `Step.nextLine`, `Step.UnchangedOn` (`Step`); `renameChanges`, `renameChanges_A2_iff_freeXi`, `junction_renameChanges_A2`, `detectorChange`, `detectorChange_A2_iff_phases`, `retProb_pi_eq_nextLine` (`Constraints`); `EndpointWeights.retProb`, `Recurrence.sameOutcome`, `Problem.Unit.freeXi`; Mathlib (matrices, finite sets, permutations, quotients).
Gives: `applied`; `step_unseen_alone` (1); `step_exists` (2); `indistinguishable_iff_endpoint`, `applied_indistinguishable_iff` (3); `first_second_indistinguishable` (4); `domain_eq_outcomes`, `outcomeState`, `card_histories` (5); `smallest_unit`, `steps_in_domain` (6); `steps_one_kind`, `rename_applied`, `rename_domain` (7); `level_solution` (8).
-/

namespace ClosedDescription

namespace Histories

open Matrix
open Problem.Graph (Vtx step vEmpty)

noncomputable section

/-- A history: the lines that one system applies at its end, one after another. -/
def applied (p : Participant) (w : List (Fin 5)) : List (Participant × SharedSetting × Bool) :=
  w.map fun t => (p, SharedSetting.apply (lineDir t), true)

theorem applied_nil (p : Participant) : applied p [] = [] := rfl

theorem applied_cons (p : Participant) (t : Fin 5) (w : List (Fin 5)) :
    applied p (t :: w) = (p, SharedSetting.apply (lineDir t), true) :: applied p w := rfl

variable {Ω : PairState 4} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-! ## A. The step exists (the first assumption) -/

/-- The two marginals of the coefficients `γ_t B` are those of `B`. -/
theorem line_marginals (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (t : Fin 5) :
    (γ t * Ω.B) * (γ t * Ω.B)ᴴ = Ω.B * Ω.Bᴴ ∧ (γ t * Ω.B)ᴴ * (γ t * Ω.B) = Ω.Bᴴ * Ω.B := by
  constructor
  · rw [← hγ.B_mul_transpose t, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (γ t)ᵀ ((γ t)ᵀ)ᴴ Ω.Bᴴ, hγ.line_transpose_herm t, hγ.line_transpose_sq t,
      Matrix.one_mul]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (γ t)ᴴ (γ t) Ω.B,
      hγ.line_unitary t, Matrix.one_mul]

theorem after_empty (Ω : PairState 4) :
    Ω.after ([] : List (Participant × Instrument 4 Bool × Bool)) = Ω.B := by
  simp [PairState.after, operationOf_nil]

theorem after_first (Ω : PairState 4) (K : Instrument 4 Bool) (b : Bool) :
    Ω.after [(Participant.first, K, b)] = K.1 b * Ω.B := by
  have h := Ω.after_append_first [] K b
  rwa [List.nil_append, after_empty] at h

theorem after_second (Ω : PairState 4) (K : Instrument 4 Bool) (b : Bool) :
    Ω.after [(Participant.second, K, b)] = Ω.B * (K.1 b)ᵀ := by
  have h := Ω.after_append_second [] K b
  rwa [List.nil_append, after_empty] at h

/-- After the first system applies a line, every reading of an instrument of either system alone has the
probability that it has without the application. -/
theorem prob_line_alone (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (t : Fin 5) (q : Participant)
    (K : Instrument 4 Bool) (b : Bool) :
    (Ω.description Bool).prob [(Participant.first, applyInst γ hγ (lineDir t), true), (q, K, b)] =
      (Ω.description Bool).prob [(q, K, b)] := by
  obtain ⟨h1, h2⟩ := line_marginals hγ t
  have e1 : Ω.after [(Participant.first, applyInst γ hγ (lineDir t), true)] = γ t * Ω.B := by
    rw [after_first, applyInst_true hγ, lineSum_lineDir]
  have ec : [(Participant.first, applyInst γ hγ (lineDir t), true), (q, K, b)] =
      [(Participant.first, applyInst γ hγ (lineDir t), true)] ++ [(q, K, b)] := rfl
  show (Ω.after [(Participant.first, applyInst γ hγ (lineDir t), true), (q, K, b)] *
      (Ω.after [(Participant.first, applyInst γ hγ (lineDir t), true), (q, K, b)])ᴴ).trace.re =
    (Ω.after [(q, K, b)] * (Ω.after [(q, K, b)])ᴴ).trace.re
  rw [ec]
  cases q with
  | first =>
    rw [Ω.after_append_first, e1, after_first, trace_mul_self_left, trace_mul_self_left, h1]
  | second =>
    rw [Ω.after_append_second, e1, after_second, trace_mul_self_right, trace_mul_self_right, h2]

/-- **THE STEP EXISTS, I: NEITHER SYSTEM ALONE SEES IT.** When one system applies the line `t` at its end,
the state of neither system alone changes, and no measurement of one system detects it: in the
description by instruments of one system each, every reading of every instrument of either system has the
probability that it has without the application. -/
theorem step_unseen_alone (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (t : Fin 5) :
    ((γ t * Ω.B) * (γ t * Ω.B)ᴴ = Ω.B * Ω.Bᴴ ∧ (γ t * Ω.B)ᴴ * (γ t * Ω.B) = Ω.Bᴴ * Ω.B) ∧
      ∀ (q : Participant) (K : Instrument 4 Bool) (b : Bool),
        (Ω.description Bool).prob [(Participant.first, applyInst γ hγ (lineDir t), true), (q, K, b)] =
          (Ω.description Bool).prob [(q, K, b)] :=
  ⟨line_marginals hγ t, prob_line_alone hγ t⟩

/-- The coefficients after a history, from coefficients with the joint outcome `S`: their joint outcome is
the end of the word from `S`, and the norm is kept. -/
theorem runFrom_applied {J : Matrix (Fin 4) (Fin 4) ℂ} (hγ : IsFrame J γ) (p : Participant)
    (w : List (Fin 5)) : ∀ (S : Vtx) (X : Matrix (Fin 4) (Fin 4) ℂ), HasOutcome γ S X →
      HasOutcome γ (RepeatedReturns.endpoint S w) (runFrom γ X (applied p w)) ∧
        pairNorm (runFrom γ X (applied p w)) = pairNorm X := by
  induction w with
  | nil => exact fun S X hX => ⟨hX, rfl⟩
  | cons t w ih =>
    intro S X hX
    obtain ⟨h1, h2⟩ := ih (step S t) _ (hasOutcome_lineApply hγ hX p t)
    have e1 : RepeatedReturns.endpoint S (t :: w) = RepeatedReturns.endpoint (step S t) w := rfl
    have e2 : runFrom γ X (applied p (t :: w)) =
        runFrom γ (sharedOp γ (p, SharedSetting.apply (lineDir t), true) X) (applied p w) := rfl
    rw [e1, e2]
    exact ⟨h1, h2.trans (pairNorm_lineApply hγ p t X)⟩

/-- After a history the pair has the joint outcome of its end, and norm one. -/
theorem applied_state (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (p : Participant) (w : List (Fin 5)) :
    HasOutcome γ (RepeatedReturns.endpoint vEmpty w) (runFrom γ Ω.B (applied p w)) ∧
      pairNorm (runFrom γ Ω.B (applied p w)) = 1 := by
  obtain ⟨h1, h2⟩ := runFrom_applied hγ p w vEmpty Ω.B (hasOutcome_B hγ)
  exact ⟨h1, h2.trans (pairNorm_B Ω)⟩

/-- **The shared tests read the end of a history**: after it, the test of the line `s` agrees with
certainty when `s` is not in the end, and never when it is. -/
theorem prob_applied_test (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (p q : Participant) (w : List (Fin 5))
    (s : Fin 5) :
    (Ω.sharedDescription γ hγ).prob (applied p w ++ [(q, SharedSetting.test s, true)]) =
      if s ∈ (RepeatedReturns.endpoint vEmpty w).1 then 0 else 1 := by
  obtain ⟨hZ, hN⟩ := applied_state hγ p w
  rw [prob_eq hγ, runFrom_append, runFrom_singleton]
  by_cases hs : s ∈ (RepeatedReturns.endpoint vEmpty w).1
  · rw [ite_eq_left hs, sharedOp_test_true_kill hZ q s hs, pairNorm_zero]
  · rw [ite_eq_right hs, sharedOp_test_true_keep hZ q s hs, hN]

theorem mem_step_vEmpty (t s : Fin 5) : s ∈ (step vEmpty t).1 ↔ s ≠ t := by
  have h : s ∉ vEmpty.1 := by
    show s ∉ (∅ : Finset (Fin 5))
    simp
  rw [mem_step_iff]
  tauto

/-- **THE STEP EXISTS, II: THE TWO TOGETHER SEE IT.** After one system applies the line `t`, the shared test
of the line `s` agrees with the probability `[s = t]`; without the application it agrees with certainty.
So the application of a line is an element of the description, another than no application. -/
theorem step_exists (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) :
    (∀ (p q : Participant) (s t : Fin 5),
        (Ω.sharedDescription γ hγ).prob (applied p [t] ++ [(q, SharedSetting.test s, true)]) =
          if s = t then 1 else 0) ∧
      (∀ (q : Participant) (s : Fin 5),
        (Ω.sharedDescription γ hγ).prob [(q, SharedSetting.test s, true)] = 1) ∧
      ∀ (p : Participant) (t : Fin 5),
        ¬ (Ω.sharedDescription γ hγ).states.Indistinguishable (applied p [t]) [] := by
  have h1 : ∀ (p q : Participant) (s t : Fin 5),
      (Ω.sharedDescription γ hγ).prob (applied p [t] ++ [(q, SharedSetting.test s, true)]) =
        if s = t then 1 else 0 := by
    intro p q s t
    rw [prob_applied_test hγ p q [t] s]
    have e : RepeatedReturns.endpoint vEmpty [t] = step vEmpty t := rfl
    rw [e]
    by_cases hst : s = t
    · rw [ite_eq_left hst, ite_eq_right (fun h => (mem_step_vEmpty t s).1 h hst)]
    · rw [ite_eq_right hst, ite_eq_left ((mem_step_vEmpty t s).2 hst)]
  refine ⟨h1, fun q s => prob_test_true hγ q s, fun p t h => ?_⟩
  obtain ⟨s, hs⟩ := exists_ne t
  have e : (Ω.sharedDescription γ hγ).prob (applied p [t] ++ [(p, SharedSetting.test s, true)]) =
      (Ω.sharedDescription γ hγ).prob ([] ++ [(p, SharedSetting.test s, true)]) :=
    h [(p, SharedSetting.test s, true)]
  rw [h1 p p s t, ite_eq_right hs, List.nil_append, prob_test_true hγ p s] at e
  exact zero_ne_one e

/-! ## B. The domain of the histories (the first assumption) -/

/-- **TWO HISTORIES ARE ONE STATE EXACTLY WHEN THEY END ON ONE JOINT OUTCOME**, whichever system makes each.
From left to right: the five shared tests read the end. From right to left: the coefficients after the two
histories have one joint outcome, so they are proportional; with equal norms every continuation has the
same probability. -/
theorem applied_indistinguishable_iff (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (p p' : Participant)
    (w w' : List (Fin 5)) :
    (Ω.sharedDescription γ hγ).states.Indistinguishable (applied p w) (applied p' w') ↔
      RepeatedReturns.endpoint vEmpty w = RepeatedReturns.endpoint vEmpty w' := by
  constructor
  · intro h
    apply Subtype.ext
    ext s
    have e : (Ω.sharedDescription γ hγ).prob (applied p w ++ [(p, SharedSetting.test s, true)]) =
        (Ω.sharedDescription γ hγ).prob (applied p' w' ++ [(p, SharedSetting.test s, true)]) :=
      h [(p, SharedSetting.test s, true)]
    rw [prob_applied_test hγ p p w s, prob_applied_test hγ p' p w' s] at e
    by_cases h1 : s ∈ (RepeatedReturns.endpoint vEmpty w).1
    · by_cases h2 : s ∈ (RepeatedReturns.endpoint vEmpty w').1
      · exact iff_of_true h1 h2
      · rw [ite_eq_left h1, ite_eq_right h2] at e
        exact absurd e zero_ne_one
    · by_cases h2 : s ∈ (RepeatedReturns.endpoint vEmpty w').1
      · rw [ite_eq_right h1, ite_eq_left h2] at e
        exact absurd e one_ne_zero
      · exact iff_of_false h1 h2
  · intro hE
    obtain ⟨hZ, hN⟩ := applied_state hγ p w
    obtain ⟨hZ', hN'⟩ := applied_state hγ p' w'
    rw [hE] at hZ
    have h0 : runFrom γ Ω.B (applied p' w') ≠ 0 := by
      intro h0
      rw [h0, pairNorm_zero] at hN'
      exact zero_ne_one hN'
    obtain ⟨c, hc⟩ := hasOutcome_proportional hγ hZ hZ' h0
    have hc1 : Complex.normSq c = 1 := by
      rw [hc, pairNorm_smul, hN', mul_one] at hN
      exact hN
    rintro (u : List (Participant × SharedSetting × Bool))
    show (Ω.sharedDescription γ hγ).prob (applied p w ++ u) =
      (Ω.sharedDescription γ hγ).prob (applied p' w' ++ u)
    rw [prob_eq hγ, prob_eq hγ, runFrom_append, runFrom_append, hc, runFrom_smul, pairNorm_smul, hc1,
      one_mul]

/-- **THE DOMAIN OF THE HISTORIES.** Two histories made by one system are one state exactly when they end
on the same joint outcome. -/
theorem indistinguishable_iff_endpoint (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (p : Participant)
    (w w' : List (Fin 5)) :
    (Ω.sharedDescription γ hγ).states.Indistinguishable (applied p w) (applied p w') ↔
      RepeatedReturns.endpoint vEmpty w = RepeatedReturns.endpoint vEmpty w' :=
  applied_indistinguishable_iff hγ p p w w'

/-- **WHICH OF THE TWO SYSTEMS IS SAID TO MAKE THE HISTORY IS A NAME.** -/
theorem first_second_indistinguishable (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (w : List (Fin 5)) :
    (Ω.sharedDescription γ hγ).states.Indistinguishable (applied Participant.first w)
      (applied Participant.second w) :=
  (applied_indistinguishable_iff hγ Participant.first Participant.second w w).2 rfl

/-- Every joint outcome is the empty one, the end of one line, or the end of two lines. -/
theorem vtx_cases : ∀ S : Vtx, S = vEmpty ∨ (∃ t : Fin 5, RepeatedReturns.endpoint vEmpty [t] = S) ∨
    ∃ a b : Fin 5, RepeatedReturns.endpoint vEmpty [a, b] = S := by
  decide +kernel

/-- Every joint outcome is the end of a word. -/
theorem exists_word (S : Vtx) : ∃ w : List (Fin 5), RepeatedReturns.endpoint vEmpty w = S := by
  rcases vtx_cases S with h | ⟨t, h⟩ | ⟨a, b, h⟩
  · exact ⟨[], h.symm⟩
  · exact ⟨[t], h⟩
  · exact ⟨[a, b], h⟩

/-- A word that ends on the joint outcome `S`. -/
def wordTo (S : Vtx) : List (Fin 5) := (exists_word S).choose

theorem endpoint_wordTo (S : Vtx) : RepeatedReturns.endpoint vEmpty (wordTo S) = S :=
  (exists_word S).choose_spec

/-- The state that the joint outcome `S` is: the class of a history that ends on it. -/
def outcomeState (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (S : Vtx) :
    (Ω.sharedDescription γ hγ).states.Physical :=
  (Ω.sharedDescription γ hγ).states.toPhysical (applied Participant.first (wordTo S))

/-- Every history, made by either system, is the state of its end. -/
theorem toPhysical_applied (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (p : Participant) (w : List (Fin 5)) :
    (Ω.sharedDescription γ hγ).states.toPhysical (applied p w) =
      outcomeState hγ (RepeatedReturns.endpoint vEmpty w) := by
  unfold outcomeState
  rw [Kind.toPhysical_eq_iff]
  exact (applied_indistinguishable_iff hγ p Participant.first w _).2 (endpoint_wordTo _).symm

/-- Different joint outcomes are different states. -/
theorem outcomeState_injective (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) :
    Function.Injective (outcomeState hγ) := by
  intro S S' h
  unfold outcomeState at h
  rw [Kind.toPhysical_eq_iff] at h
  have e := (applied_indistinguishable_iff hγ _ _ _ _).1 h
  rwa [endpoint_wordTo, endpoint_wordTo] at e

/-- **THE DOMAIN IS THE SIXTEEN JOINT OUTCOMES.** Every joint outcome is the end of a word, and there is a
one-to-one map `e` from the joint outcomes to the states of the description that sends the end of every
history, made by either system, to the state of that history. -/
theorem domain_eq_outcomes (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) :
    (∀ S : Vtx, ∃ w : List (Fin 5), RepeatedReturns.endpoint vEmpty w = S) ∧
      ∃ e : Vtx → (Ω.sharedDescription γ hγ).states.Physical, Function.Injective e ∧
        ∀ (p : Participant) (w : List (Fin 5)),
          (Ω.sharedDescription γ hγ).states.toPhysical (applied p w) =
            e (RepeatedReturns.endpoint vEmpty w) :=
  ⟨exists_word, outcomeState hγ, outcomeState_injective hγ, toPhysical_applied hγ⟩

/-- The states of the histories are exactly the states of the joint outcomes. -/
theorem range_histories (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) :
    Set.range (fun pw : Participant × List (Fin 5) =>
        (Ω.sharedDescription γ hγ).states.toPhysical (applied pw.1 pw.2)) =
      Set.range (outcomeState hγ) := by
  ext σ
  constructor
  · rintro ⟨⟨p, w⟩, rfl⟩
    exact ⟨_, (toPhysical_applied hγ p w).symm⟩
  · rintro ⟨S, rfl⟩
    exact ⟨(Participant.first, wordTo S), rfl⟩

/-- **The histories are sixteen states.** -/
theorem card_histories (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) :
    Nat.card (Set.range (fun pw : Participant × List (Fin 5) =>
        (Ω.sharedDescription γ hγ).states.toPhysical (applied pw.1 pw.2))) = 16 := by
  rw [range_histories hγ, Nat.card_congr (Equiv.ofInjective _ (outcomeState_injective hγ)).symm,
    Nat.card_eq_fintype_card, Problem.Graph.card_vertices]

/-! ## C. The smallest unit of a history, selected in that domain -/

theorem endpoint_twice (t : Fin 5) : RepeatedReturns.endpoint vEmpty [t, t] = vEmpty := by
  apply Subtype.ext
  show symmDiff (symmDiff (∅ : Finset (Fin 5)) (Problem.Graph.g t)) (Problem.Graph.g t) = ∅
  rw [symmDiff_symmDiff_cancel_right]

/-- The ends of two different lines are the joint outcomes that are neither the empty one nor the end of
one line. -/
theorem two_lines_iff : ∀ S : Vtx,
    (∃ a b : Fin 5, a ≠ b ∧ RepeatedReturns.endpoint vEmpty [a, b] = S) ↔
      (S ≠ vEmpty ∧ ∀ t : Fin 5, RepeatedReturns.endpoint vEmpty [t] ≠ S) := by
  decide +kernel

/-- They are ten. -/
theorem card_two_lines :
    (Finset.univ.filter fun S : Vtx => S ≠ vEmpty ∧ ∀ t : Fin 5, step vEmpty t ≠ S).card = 10 := by
  decide +kernel

/-- **THE ELEMENTS NEXT TO THE EMPTY HISTORY ARE FIVE, THE STEPS.** The ends of one line are five, all
different, none the empty one; the same line twice is the empty history; every joint outcome other than the
empty one and the five ends of one line is the end of two different lines and of no single one. So a history
is a sequence of steps, and a step is not made of shorter histories: it is the smallest unit. -/
theorem smallest_unit (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) :
    Function.Injective (step vEmpty) ∧ (∀ t : Fin 5, step vEmpty t ≠ vEmpty) ∧
      (∀ (p : Participant) (t : Fin 5),
        (Ω.sharedDescription γ hγ).states.Indistinguishable (applied p [t, t]) []) ∧
      ∀ S : Vtx, S ≠ vEmpty → (∀ t : Fin 5, step vEmpty t ≠ S) →
        (∃ a b : Fin 5, a ≠ b ∧ RepeatedReturns.endpoint vEmpty [a, b] = S) ∧
          ∀ t : Fin 5, RepeatedReturns.endpoint vEmpty [t] ≠ S := by
  refine ⟨fun u t h => step_injective vEmpty h, RepeatedReturns.step_vEmpty_ne, fun p t => ?_,
    fun S h0 h1 => ⟨(two_lines_iff S).2 ⟨h0, h1⟩, h1⟩⟩
  exact (applied_indistinguishable_iff hγ p p [t, t] []).2 (endpoint_twice t)

/-- **The same, in the domain.** The five one-step histories are five different states, and none of them is
the empty history. -/
theorem steps_in_domain (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (p : Participant) :
    Function.Injective (fun t : Fin 5 => (Ω.sharedDescription γ hγ).states.toPhysical (applied p [t])) ∧
      ∀ t : Fin 5, (Ω.sharedDescription γ hγ).states.toPhysical (applied p [t]) ≠
        (Ω.sharedDescription γ hγ).states.toPhysical [] := by
  constructor
  · intro t t' h
    have h' : (Ω.sharedDescription γ hγ).states.toPhysical (applied p [t]) =
        (Ω.sharedDescription γ hγ).states.toPhysical (applied p [t']) := h
    rw [Kind.toPhysical_eq_iff] at h'
    exact step_injective vEmpty ((applied_indistinguishable_iff hγ p p [t] [t']).1 h')
  · intro t h
    rw [Kind.toPhysical_eq_iff] at h
    exact RepeatedReturns.step_vEmpty_ne t ((applied_indistinguishable_iff hγ p p [t] []).1 h)

/-! ## The renamings of the lines -/

theorem rename_lineDir (π : Equiv.Perm (Fin 5)) (t : Fin 5) : (lineDir t).rename π = lineDir (π t) := by
  apply Subtype.ext
  funext u
  show (Pi.single t 1 : Fin 5 → ℝ) (π.symm u) = (Pi.single (π t) 1 : Fin 5 → ℝ) u
  simp only [Pi.single_apply, Equiv.symm_apply_eq]

/-- **The renaming of the lines carries a history to the history of the renamed lines.** -/
theorem rename_applied (π : Equiv.Perm (Fin 5)) (p : Participant) (w : List (Fin 5)) :
    (applied p w).map (fun a => (a.1, renameSetting π a.2.1, a.2.2)) = applied p (w.map π) := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    show (p, renameSetting π (SharedSetting.apply (lineDir t)), true) ::
        (applied p w).map (fun a => (a.1, renameSetting π a.2.1, a.2.2)) =
      (p, SharedSetting.apply (lineDir (π t)), true) :: applied p (w.map π)
    rw [ih]
    show (p, SharedSetting.apply ((lineDir t).rename π), true) :: applied p (w.map π) = _
    rw [rename_lineDir]

/-- The renamed step of the line `t` is the step of the line `π t`. -/
theorem rename_step (π : Equiv.Perm (Fin 5)) (p : Participant) (t : Fin 5) :
    (applied p [t]).map (fun a => (a.1, renameSetting π a.2.1, a.2.2)) = applied p [π t] :=
  rename_applied π p [t]

/-- A renaming of the lines renames the joint outcomes. -/
def renameVtx (π : Equiv.Perm (Fin 5)) (S : Vtx) : Vtx :=
  ⟨S.1.map π.toEmbedding, by rw [Finset.card_map]; exact S.2⟩

theorem mem_renameVtx (π : Equiv.Perm (Fin 5)) (S : Vtx) (s : Fin 5) :
    s ∈ (renameVtx π S).1 ↔ π.symm s ∈ S.1 := by
  show s ∈ S.1.map π.toEmbedding ↔ π.symm s ∈ S.1
  rw [Finset.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro h
    exact ⟨π.symm s, h, by simp⟩

theorem renameVtx_step (π : Equiv.Perm (Fin 5)) (S : Vtx) (t : Fin 5) :
    renameVtx π (step S t) = step (renameVtx π S) (π t) := by
  apply Subtype.ext
  ext s
  rw [mem_renameVtx, mem_step_iff, mem_step_iff, mem_renameVtx, Equiv.symm_apply_eq]

theorem renameVtx_vEmpty (π : Equiv.Perm (Fin 5)) : renameVtx π vEmpty = vEmpty :=
  Subtype.ext (Finset.map_empty _)

theorem endpoint_rename (π : Equiv.Perm (Fin 5)) (w : List (Fin 5)) :
    ∀ S : Vtx, RepeatedReturns.endpoint (renameVtx π S) (w.map π) =
      renameVtx π (RepeatedReturns.endpoint S w) := by
  induction w with
  | nil => exact fun S => rfl
  | cons t w ih =>
    intro S
    show RepeatedReturns.endpoint (step (renameVtx π S) (π t)) (w.map π) =
      renameVtx π (RepeatedReturns.endpoint (step S t) w)
    rw [← renameVtx_step, ih]

/-- The end of the renamed word is the renamed end. -/
theorem endpoint_map (π : Equiv.Perm (Fin 5)) (w : List (Fin 5)) :
    RepeatedReturns.endpoint vEmpty (w.map π) = renameVtx π (RepeatedReturns.endpoint vEmpty w) := by
  have h := endpoint_rename π w vEmpty
  rwa [renameVtx_vEmpty] at h

/-- **THE STEPS ARE OF ONE KIND (the second assumption).** For every permutation `π` of the five lines the
renaming keeps the probability of every record, carries the step of the line `t` to the step of the line
`π t`, and every line is carried to every line. In the form of the general statement: every two lines are
indistinguishable alone, and they can be exchanged everywhere. -/
theorem steps_one_kind (hJ : IsPairing ((2 : ℂ) • Ω.B)) (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) :
    (∀ (π : Equiv.Perm (Fin 5)) (h : List (Participant × SharedSetting × Bool)),
        (Ω.sharedDescription γ hγ).prob (h.map fun a => (a.1, renameSetting π a.2.1, a.2.2)) =
          (Ω.sharedDescription γ hγ).prob h) ∧
      (∀ (π : Equiv.Perm (Fin 5)) (p : Participant) (t : Fin 5),
        (applied p [t]).map (fun a => (a.1, renameSetting π a.2.1, a.2.2)) = applied p [π t]) ∧
      (∀ (p : Participant) (t t' : Fin 5), ∃ π : Equiv.Perm (Fin 5),
        (applied p [t]).map (fun a => (a.1, renameSetting π a.2.1, a.2.2)) = applied p [t']) ∧
      (∀ a b : Fin 5, (Ω.sharedDescription γ hγ).AloneIndistinguishable lineParts a b) ∧
      (Ω.sharedDescription γ hγ).A2For lineParts :=
  ⟨fun π h => prob_rename hJ hγ π h, rename_step,
    fun p t t' => ⟨Equiv.swap t t', by rw [rename_step, Equiv.swap_apply_left]⟩,
    lineParts_aloneIndistinguishable hJ hγ, sharedDescription_A2For_lineParts hJ hγ⟩

/-- **On the domain.** The renamed history is the state of the renamed end. -/
theorem rename_domain (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (π : Equiv.Perm (Fin 5)) (p : Participant)
    (w : List (Fin 5)) :
    (Ω.sharedDescription γ hγ).states.toPhysical
        ((applied p w).map fun a => (a.1, renameSetting π a.2.1, a.2.2)) =
      outcomeState hγ (renameVtx π (RepeatedReturns.endpoint vEmpty w)) := by
  rw [rename_applied, toPhysical_applied, endpoint_map]

/-! ## D. What the level solves -/

/-- **WHAT THE LEVEL SOLVES**, in the library's own theorems. For a unitary matrix `Ξ` of the amplitudes with
which a step follows a step on `m ≥ 3` lines, the constraint for the renamings of the lines holds exactly
for the family with one free phase; the constraint for the change 'a second system, or the system itself as
it was earlier' holds exactly at the phase `π`; and the step of both systems that the pair itself makes
(the junction, on three or five lines) satisfies the first constraint, is that family, and repeats a line
with the weight `retProb m π = (1 - 2/m)²`. -/
theorem level_solution {m : ℕ} {Ξ : Matrix (Fin m) (Fin m) ℂ} (hm : 3 ≤ m) (hu : Ξᴴ * Ξ = 1)
    (δ5 δ3 : ℝ) (hrec : Ω.Reciprocal) (hmin : Ω.SmallestSharedMeasurement)
    (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) {M : Finset (Fin 5)} (hM : M.card = 3 ∨ M.card = 5)
    {x : Fin 5 → ℝ} (hx0 : ∀ t, t ∉ M → x t = 0) (hx1 : ∑ t, x t ^ 2 = 1)
    (hU : Step.UnchangedOn γ M x) {t : Fin 5} (ht : t ∈ M) :
    ((renameChanges Ξ).A2 ↔ ∃ θ φ : ℝ, Ξ = Problem.Unit.freeXi m θ φ) ∧
      (((detectorChange (EndpointWeights.retProb 5 δ5 / 10) (Recurrence.sameOutcome : ℝ)).A2 ∧
          (detectorChange (EndpointWeights.retProb 3 δ3 / 8) ((1 / 13) / (6 * (1 - 1 / 13)))).A2) ↔
        (∃ k : ℤ, δ5 = Real.pi + 2 * Real.pi * k) ∧ (∃ k : ℤ, δ3 = Real.pi + 2 * Real.pi * k)) ∧
      (renameChanges (Step.junction Ω hγ M x hx1)).A2 ∧
      (∃ θ φ : ℝ, Step.junction Ω hγ M x hx1 = Problem.Unit.freeXi M.card θ φ) ∧
      Step.nextLine Ω hγ x hx1 t t = EndpointWeights.retProb M.card Real.pi := by
  have hA := junction_renameChanges_A2 Ω hrec hmin hγ hM hx0 hx1 hU
  have hm' : 3 ≤ M.card := by rcases hM with h | h <;> omega
  exact ⟨renameChanges_A2_iff_freeXi hm hu, detectorChange_A2_iff_phases δ5 δ3, hA,
    (renameChanges_A2_iff_freeXi hm' (Step.junction_unitary Ω hrec hmin hγ hM hx0 hx1 hU)).1 hA,
    (retProb_pi_eq_nextLine Ω hrec hmin hγ hM hx0 hx1 hU ht).symm⟩

end

end Histories

end ClosedDescription
