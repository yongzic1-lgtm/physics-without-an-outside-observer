import Mathlib
import Problem.Clifford
import ClosedDescription.Unit.Paths
import ClosedDescription.History.Recurrence

/-!
# What the two systems of a pair register in common, and the walk as theorems about it

The pair of systems of the first layer is described here by what its two systems register in common and
by nothing else. A setting is one of two things: one system applies at its end the shared observable of a
direction `x` among the five lines (`lineSum γ x`), or the two read the shared test of a line `s`, with the
readings 'agree' and 'disagree'. On the coefficients `X` of the pair the first is `X ↦ Γ X` or `X ↦ X Γᵀ`,
the second is `X ↦ (X ± γ_s X γ_sᵀ)/2`; the probability of a record is the squared norm of the pair after it
(`PairState.sharedDescription`). No number and no formula of a result enters the definition.

* The settings are all the shared observables of square one and all the lines (`lineSum_isSharedObservable`,
  `lineSum_mul_self`, `exists_unique_direction`); the description is one table for every solution of the
  first layer and every frame (`sharedDescription_eq`).
* The shared signs are involutions that commute and multiply to one (`sharedSign_sharedSign`,
  `sharedSign_comm`, `sharedSign_five`), so the five tests never read an odd number of disagreements
  (`prob_tests_odd`); a test repeated at once repeats its reading (`prob_test_twice`); one shared test is a
  probability of the pair's own description (`prob_test_eq_oneSided`). Instances of A1:
  `test_participant_indistinguishable`, `tests_commute`, `apply_neg_indistinguishable`,
  `line_twice_indistinguishable` (the same line twice at once by one system is no operation).
* After a word applied at one end the shared signs are those of its endpoint (`sharedSign_word`). A step
  (an application, then the five tests) reaches the outcome one line `t` away with the probability `x_t²`
  and no other (`prob_step_off`); the probabilities multiply whatever the directions and whichever system
  applies (`prob_walkRecord`); what follows depends on the present outcome only
  (`prob_walkRecord_present`).
* The exchange of the two systems keeps every probability: A2 holds (`sharedDescription_A2`); every renaming
  of the lines keeps every probability (`prob_rename`, `renameExchange`).
* A direction that the even renamings fixing the recorded line and keeping the open lines leave unchanged up
  to a sign has equal squares on the open lines (`unchanged_sq`): with nothing recorded it is the uniform
  direction (`unchanged_univ_iff`), with the line `t` recorded each other line has `(1 - x_t²)/4`
  (`unchanged_one_sq`); with two lines recorded and two open nothing is forced
  (`two_recorded_counterexample`).
* Given a change of line the next arrival has the probability `B/4` (`next_arrival`); for every rule that
  singles out no line a word without a line twice at once has `(1/5) ∏ (1 - r_j)/4`, and given that every
  step changed the line it has the probability `Recurrence.wordProb` of the walk (`prob_ruleSteps`,
  `prob_ruleSteps_given_changes`); the uniform direction and the recorded line reflected in it are such rules
  (`uniform_rule`, `reflected_rule`), and both systems applying a direction to the pair after a line is the
  reflected line at one end (`lineSum_reflect`, `both_apply`).
* Registering a line by the two one-sided readings is another description (`oneSided_ne_shared`).

Thing: the pair of systems with what its two systems register in common: applications of shared observables at one end, shared tests of the lines.
Unknown: which records follow which and with which probabilities; the walk on the sixteen joint outcomes.
Uses: `PairState`, `Instrument`, `PairState.description`, `PairState.after` (`after_append_first`, `after_append_second`, `pair_trace`, `trace_mul_self_left`, `trace_mul_self_right`); `IsPairing`, `IsSharedObservable`, `frame_spans`, `trace_mul_of_rel`; `PairState.trace_conj_unitary`; `IsFrame`, `IsFrame.exists_unitary`, `IsFrame.omega_eq`, `IsFrame.neg`, `IsFrame.omega_neg`, `IsFrame.eq_smul_one_of_commute`, `projInst`; `PathAmp.frame_herm`, `PathAmp.frame_transpose`, `pair0`, `γ0`; `Problem.Words.P`, `Problem.Words.comm_letter`; `Problem.Clifford.P3c_weightedSquare`; `Vtx`, `step`, `vEmpty`, `Flag`, `B`; `RepeatedReturns.NoRepeat`, `endpoint`, `words`; `Recurrence.wordProb_eq`; `Description.ext_of_prob`; Mathlib.
Gives: `PairState.sharedDescription`; `lineSum_isSharedObservable`, `lineSum_mul_self`, `exists_unique_direction`; `sharedDescription_eq`; `sharedSign_five`, `prob_tests_odd`, `prob_test_eq_oneSided`, `line_twice_indistinguishable`; `sharedSign_word`, `prob_walkRecord`, `prob_step_off`, `prob_walkRecord_present`; `sharedDescription_A2`, `prob_rename`, `renameExchange`; `unchanged_sq`, `unchanged_univ_iff`, `unchanged_one_sq`; `next_arrival`, `prob_ruleSteps`, `prob_ruleSteps_given_changes`, `uniform_rule`, `reflected_rule`, `lineSum_reflect`; `oneSided_ne_shared`.
-/

namespace ClosedDescription

open Matrix
open Problem.Graph (Vtx step vEmpty Flag B)

noncomputable section

/-! ## The settings and the operations on the coefficients of the pair -/

/-- A direction among the five lines: real coefficients whose squares add up to one. -/
abbrev Direction : Type := {x : Fin 5 → ℝ // ∑ t, x t ^ 2 = 1}

/-- The observable with the coefficients `x` in the frame `γ`. -/
noncomputable def lineSum (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (x : Fin 5 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ := ∑ t, (x t : ℂ) • γ t

/-- What is done in a record that the two systems of a pair make by themselves: one of them applies at its
end the shared observable of a direction, or the two read the shared test of a line. -/
inductive SharedSetting
  | apply (x : Direction)
  | test (s : Fin 5)

/-- The shared sign of a line on the coefficients of the pair: both systems apply the line. -/
def sharedSign (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (s : Fin 5) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ := γ s * X * (γ s)ᵀ

/-- One recorded operation on the coefficients of the pair. An application has one reading that occurs
(`true`); a test has the readings `true` (the two agree) and `false` (they disagree). -/
noncomputable def sharedOp (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) :
    Participant × SharedSetting × Bool → Matrix (Fin 4) (Fin 4) ℂ → Matrix (Fin 4) (Fin 4) ℂ
  | (Participant.first, SharedSetting.apply x, true), X => lineSum γ x.1 * X
  | (Participant.second, SharedSetting.apply x, true), X => X * (lineSum γ x.1)ᵀ
  | (_, SharedSetting.apply _, false), _ => 0
  | (_, SharedSetting.test s, true), X => (1 / 2 : ℂ) • (X + sharedSign γ s X)
  | (_, SharedSetting.test s, false), X => (1 / 2 : ℂ) • (X - sharedSign γ s X)

/-- The coefficients of the pair after a record (the earliest operation first). -/
noncomputable def PairState.sharedAfter (Ω : PairState 4) (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ)
    (h : List (Participant × SharedSetting × Bool)) : Matrix (Fin 4) (Fin 4) ℂ :=
  h.foldl (fun X a => sharedOp γ a X) Ω.B

/-- The coefficients after a record, started from the coefficients `X`. -/
noncomputable def runFrom (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (X : Matrix (Fin 4) (Fin 4) ℂ)
    (h : List (Participant × SharedSetting × Bool)) : Matrix (Fin 4) (Fin 4) ℂ :=
  h.foldl (fun X a => sharedOp γ a X) X

/-- The squared norm of the pair with the coefficients `X`. -/
noncomputable def pairNorm (X : Matrix (Fin 4) (Fin 4) ℂ) : ℝ := (X * Xᴴ).trace.re

/-! ## The records act linearly on the coefficients -/

section Records

variable {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

theorem sharedAfter_eq (Ω : PairState 4) (h : List (Participant × SharedSetting × Bool)) :
    Ω.sharedAfter γ h = runFrom γ Ω.B h := rfl

theorem runFrom_nil (X : Matrix (Fin 4) (Fin 4) ℂ) : runFrom γ X [] = X := rfl

theorem runFrom_cons (X : Matrix (Fin 4) (Fin 4) ℂ) (a : Participant × SharedSetting × Bool)
    (h : List (Participant × SharedSetting × Bool)) :
    runFrom γ X (a :: h) = runFrom γ (sharedOp γ a X) h := rfl

theorem runFrom_singleton (X : Matrix (Fin 4) (Fin 4) ℂ) (a : Participant × SharedSetting × Bool) :
    runFrom γ X [a] = sharedOp γ a X := rfl

theorem runFrom_append (X : Matrix (Fin 4) (Fin 4) ℂ) (h w : List (Participant × SharedSetting × Bool)) :
    runFrom γ X (h ++ w) = runFrom γ (runFrom γ X h) w := by
  unfold runFrom
  rw [List.foldl_append]

theorem sharedOp_first_apply (x : Direction) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    sharedOp γ (Participant.first, SharedSetting.apply x, true) X = lineSum γ x.1 * X := rfl

theorem sharedOp_second_apply (x : Direction) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    sharedOp γ (Participant.second, SharedSetting.apply x, true) X = X * (lineSum γ x.1)ᵀ := rfl

theorem sharedOp_apply_false (p : Participant) (x : Direction) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    sharedOp γ (p, SharedSetting.apply x, false) X = 0 := by
  cases p <;> rfl

theorem sharedOp_test_true (p : Participant) (s : Fin 5) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    sharedOp γ (p, SharedSetting.test s, true) X = (1 / 2 : ℂ) • (X + sharedSign γ s X) := by
  cases p <;> rfl

theorem sharedOp_test_false (p : Participant) (s : Fin 5) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    sharedOp γ (p, SharedSetting.test s, false) X = (1 / 2 : ℂ) • (X - sharedSign γ s X) := by
  cases p <;> rfl

theorem sharedSign_add (s : Fin 5) (X Y : Matrix (Fin 4) (Fin 4) ℂ) :
    sharedSign γ s (X + Y) = sharedSign γ s X + sharedSign γ s Y := by
  unfold sharedSign
  rw [Matrix.mul_add, Matrix.add_mul]

theorem sharedSign_sub (s : Fin 5) (X Y : Matrix (Fin 4) (Fin 4) ℂ) :
    sharedSign γ s (X - Y) = sharedSign γ s X - sharedSign γ s Y := by
  unfold sharedSign
  rw [Matrix.mul_sub, Matrix.sub_mul]

theorem sharedSign_smul (s : Fin 5) (c : ℂ) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    sharedSign γ s (c • X) = c • sharedSign γ s X := by
  unfold sharedSign
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem sharedOp_smul (a : Participant × SharedSetting × Bool) (c : ℂ) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    sharedOp γ a (c • X) = c • sharedOp γ a X := by
  obtain ⟨p, s, b⟩ := a
  cases s with
  | apply x =>
    cases b with
    | false => rw [sharedOp_apply_false, sharedOp_apply_false, smul_zero]
    | true =>
      cases p with
      | first => rw [sharedOp_first_apply, sharedOp_first_apply, Matrix.mul_smul]
      | second => rw [sharedOp_second_apply, sharedOp_second_apply, Matrix.smul_mul]
  | test s =>
    cases b with
    | false =>
      rw [sharedOp_test_false, sharedOp_test_false, sharedSign_smul]
      module
    | true =>
      rw [sharedOp_test_true, sharedOp_test_true, sharedSign_smul]
      module

theorem sharedOp_add (a : Participant × SharedSetting × Bool) (X Y : Matrix (Fin 4) (Fin 4) ℂ) :
    sharedOp γ a (X + Y) = sharedOp γ a X + sharedOp γ a Y := by
  obtain ⟨p, s, b⟩ := a
  cases s with
  | apply x =>
    cases b with
    | false => rw [sharedOp_apply_false, sharedOp_apply_false, sharedOp_apply_false, add_zero]
    | true =>
      cases p with
      | first =>
        rw [sharedOp_first_apply, sharedOp_first_apply, sharedOp_first_apply, Matrix.mul_add]
      | second =>
        rw [sharedOp_second_apply, sharedOp_second_apply, sharedOp_second_apply, Matrix.add_mul]
  | test s =>
    cases b with
    | false =>
      rw [sharedOp_test_false, sharedOp_test_false, sharedOp_test_false, sharedSign_add]
      module
    | true =>
      rw [sharedOp_test_true, sharedOp_test_true, sharedOp_test_true, sharedSign_add]
      module

theorem runFrom_smul (c : ℂ) (X : Matrix (Fin 4) (Fin 4) ℂ)
    (h : List (Participant × SharedSetting × Bool)) : runFrom γ (c • X) h = c • runFrom γ X h := by
  induction h generalizing X with
  | nil => rfl
  | cons a h ih => rw [runFrom_cons, runFrom_cons, sharedOp_smul, ih]

theorem runFrom_add (X Y : Matrix (Fin 4) (Fin 4) ℂ) (h : List (Participant × SharedSetting × Bool)) :
    runFrom γ (X + Y) h = runFrom γ X h + runFrom γ Y h := by
  induction h generalizing X Y with
  | nil => rfl
  | cons a h ih => rw [runFrom_cons, runFrom_cons, runFrom_cons, sharedOp_add, ih]

theorem runFrom_zero (h : List (Participant × SharedSetting × Bool)) : runFrom γ 0 h = 0 := by
  have e := runFrom_smul (γ := γ) 0 0 h
  rw [zero_smul, zero_smul] at e
  exact e

theorem runFrom_neg (X : Matrix (Fin 4) (Fin 4) ℂ) (h : List (Participant × SharedSetting × Bool)) :
    runFrom γ (-X) h = -runFrom γ X h := by
  have e := runFrom_smul (γ := γ) (-1) X h
  rw [neg_one_smul, neg_one_smul] at e
  exact e

theorem runFrom_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin 4) (Fin 4) ℂ)
    (h : List (Participant × SharedSetting × Bool)) :
    runFrom γ (∑ i ∈ s, f i) h = ∑ i ∈ s, runFrom γ (f i) h := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, runFrom_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, runFrom_add, ih]

theorem lineSum_add (x y : Fin 5 → ℝ) : lineSum γ (x + y) = lineSum γ x + lineSum γ y := by
  unfold lineSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Pi.add_apply, Complex.ofReal_add, add_smul]

theorem lineSum_neg (x : Fin 5 → ℝ) : lineSum γ (-x) = -lineSum γ x := by
  unfold lineSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Pi.neg_apply, Complex.ofReal_neg, neg_smul]

theorem lineSum_sub (x y : Fin 5 → ℝ) : lineSum γ (x - y) = lineSum γ x - lineSum γ y := by
  rw [sub_eq_add_neg, lineSum_add, lineSum_neg, ← sub_eq_add_neg]

theorem lineSum_smul (c : ℝ) (x : Fin 5 → ℝ) : lineSum γ (c • x) = (c : ℂ) • lineSum γ x := by
  unfold lineSum
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, smul_smul]

end Records

/-! ## The squared norm of the pair -/

theorem pairNorm_zero : pairNorm 0 = 0 := by
  unfold pairNorm
  rw [Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]

theorem pairNorm_B (Ω : PairState 4) : pairNorm Ω.B = 1 := by
  unfold pairNorm
  rw [Ω.normalized, Complex.one_re]

theorem pairNorm_smul (c : ℂ) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    pairNorm (c • X) = Complex.normSq c * pairNorm X := by
  unfold pairNorm
  have hc : c * star c = ((Complex.normSq c : ℝ) : ℂ) := Complex.mul_conj c
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
    smul_eq_mul, hc, Complex.re_ofReal_mul]

theorem pairNorm_smul_ofReal (r : ℝ) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    pairNorm ((r : ℂ) • X) = r ^ 2 * pairNorm X := by
  rw [pairNorm_smul, Complex.normSq_ofReal, sq]

theorem pairNorm_neg (X : Matrix (Fin 4) (Fin 4) ℂ) : pairNorm (-X) = pairNorm X := by
  rw [← neg_one_smul ℂ X, pairNorm_smul, Complex.normSq_neg, Complex.normSq_one, one_mul]

theorem pairNorm_transpose (X : Matrix (Fin 4) (Fin 4) ℂ) : pairNorm Xᵀ = pairNorm X := by
  unfold pairNorm
  rw [transpose_conjTranspose_swap, ← Matrix.transpose_mul, Matrix.trace_transpose,
    Matrix.trace_mul_comm]

theorem pairNorm_mul_left (U X : Matrix (Fin 4) (Fin 4) ℂ) (hU : Uᴴ * U = 1) :
    pairNorm (U * X) = pairNorm X := by
  unfold pairNorm
  rw [trace_mul_self_left, hU, Matrix.mul_one]

theorem pairNorm_mul_right (U X : Matrix (Fin 4) (Fin 4) ℂ) (hU : Uᴴ * U = 1) :
    pairNorm (X * Uᵀ) = pairNorm X := by
  unfold pairNorm
  rw [trace_mul_self_right, hU, Matrix.transpose_one, Matrix.mul_one, Matrix.trace_mul_comm]

theorem pairNorm_conj (V X : Matrix (Fin 4) (Fin 4) ℂ) (hV : Vᴴ * V = 1) :
    pairNorm (V * X * Vᵀ) = pairNorm X := by
  unfold pairNorm
  rw [PairState.trace_conj_unitary hV]

theorem pairNorm_add_add_sub (X Y : Matrix (Fin 4) (Fin 4) ℂ) :
    pairNorm (X + Y) + pairNorm (X - Y) = 2 * pairNorm X + 2 * pairNorm Y := by
  unfold pairNorm
  have e : (X + Y) * (X + Y)ᴴ + (X - Y) * (X - Y)ᴴ = X * Xᴴ + X * Xᴴ + (Y * Yᴴ + Y * Yᴴ) := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sub]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have e2 := congrArg (fun M => (Matrix.trace M).re) e
  simp only [Matrix.trace_add, Complex.add_re] at e2
  linarith

theorem pairNorm_add_of_orth (A C : Matrix (Fin 4) (Fin 4) ℂ) (h : A * Cᴴ = 0) :
    pairNorm (A + C) = pairNorm A + pairNorm C := by
  have h' : C * Aᴴ = 0 := by
    have e := congrArg Matrix.conjTranspose h
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] at e
  unfold pairNorm
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h, h', add_zero,
    zero_add, Matrix.trace_add, Complex.add_re]

theorem half_ofReal : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
  norm_num

theorem normSq_half : Complex.normSq (1 / 2 : ℂ) = 1 / 4 := by
  rw [half_ofReal, Complex.normSq_ofReal]
  norm_num

theorem star_ofReal' (r : ℝ) : star (r : ℂ) = (r : ℂ) :=
  Complex.conj_ofReal r

theorem star_half : star (1 / 2 : ℂ) = 1 / 2 := by
  rw [half_ofReal]
  exact star_ofReal' _

/-- Twice a matrix determines it. -/
theorem smul_two_cancel {A C : Matrix (Fin 4) (Fin 4) ℂ} (h : (2 : ℂ) • A = (2 : ℂ) • C) : A = C :=
  smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) h

/-! ## The lines of a frame and the observable of a direction -/

section Frame

variable {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

theorem IsFrame.line_sq (hγ : IsFrame J γ) (s : Fin 5) : γ s * γ s = 1 := sq_of_rel hγ.rel s

theorem IsFrame.line_anti (hγ : IsFrame J γ) {s t : Fin 5} (hst : s ≠ t) :
    γ s * γ t = -(γ t * γ s) :=
  anti_of_rel hγ.rel s t hst

theorem IsFrame.line_herm (hγ : IsFrame J γ) (s : Fin 5) : (γ s)ᴴ = γ s := (hγ.shared s).1

theorem IsFrame.line_unitary (hγ : IsFrame J γ) (s : Fin 5) : (γ s)ᴴ * γ s = 1 := by
  rw [hγ.line_herm, hγ.line_sq]

theorem IsFrame.line_transpose_sq (hγ : IsFrame J γ) (s : Fin 5) : (γ s)ᵀ * (γ s)ᵀ = 1 := by
  rw [← Matrix.transpose_mul, hγ.line_sq, Matrix.transpose_one]

theorem IsFrame.line_transpose_herm (hγ : IsFrame J γ) (s : Fin 5) : ((γ s)ᵀ)ᴴ = (γ s)ᵀ := by
  rw [transpose_conjTranspose_swap, hγ.line_herm]

/-- A line passes through the pairing: `B γ_sᵀ = γ_s B`. -/
theorem IsFrame.B_mul_transpose {Ω : PairState 4} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (s : Fin 5) :
    Ω.B * (γ s)ᵀ = γ s * Ω.B := by
  have h := PathAmp.frame_transpose hγ s
  rw [Matrix.smul_mul, Matrix.mul_smul] at h
  exact smul_two_cancel h

theorem lineSum_conjTranspose (hγ : IsFrame J γ) (x : Fin 5 → ℝ) : (lineSum γ x)ᴴ = lineSum γ x := by
  unfold lineSum
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.conjTranspose_smul, hγ.line_herm t, star_ofReal']

theorem lineSum_trace (hγ : IsFrame J γ) (x : Fin 5 → ℝ) : (lineSum γ x).trace = 0 := by
  unfold lineSum
  rw [Matrix.trace_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [Matrix.trace_smul, (hγ.shared t).2.1, smul_zero]

/-- The observable of real coefficients is a shared observable of the pairing:
Hermitian, of trace zero, commuting with the pairing. -/
theorem lineSum_isSharedObservable (hγ : IsFrame J γ) (x : Fin 5 → ℝ) :
    IsSharedObservable J (lineSum γ x) := by
  have h : lineSum γ x ∈ sharedObservables J := by
    unfold lineSum
    refine Submodule.sum_mem _ fun t _ => ?_
    rw [ofReal_smul_matrix]
    exact Submodule.smul_mem _ _ (show γ t ∈ sharedObservables J from hγ.shared t)
  exact h

/-- It passes through the pairing: `Γ B = B Γᵀ`. -/
theorem lineSum_mul_B {Ω : PairState 4} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (x : Fin 5 → ℝ) :
    lineSum γ x * Ω.B = Ω.B * (lineSum γ x)ᵀ := by
  unfold lineSum
  rw [Matrix.transpose_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.transpose_smul, smul_mul_assoc, Matrix.mul_smul, hγ.B_mul_transpose t]

/-- The square of the observable of `x` is `|x|²`. -/
theorem lineSum_mul_self (hγ : IsFrame J γ) (x : Fin 5 → ℝ) :
    lineSum γ x * lineSum γ x = (∑ t, x t ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have key := Problem.Clifford.P3c_weightedSquare γ
    (fun s => (x s : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) hγ.rel
    (fun s => by rw [sq]; exact hγ.line_sq s)
    (fun s r => by rw [smul_mul_assoc, Matrix.one_mul, mul_smul_comm, Matrix.mul_one])
  beta_reduce at key
  have e1 : (∑ s, (x s : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) * γ s) = lineSum γ x := by
    unfold lineSum
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_mul_assoc, Matrix.one_mul]
  have e2 : ∀ s, ((x s : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ^ 2 =
      (x s ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    intro s
    rw [sq, smul_mul_smul_comm, Matrix.one_mul, ← ofReal_smul_matrix]
    congr 1
    push_cast
    ring
  rw [e1, sq] at key
  rw [key, Finset.sum_smul]
  exact Finset.sum_congr rfl fun s _ => e2 s

/-- For a direction the observable has square one. -/
theorem lineSum_sq (hγ : IsFrame J γ) (x : Direction) : lineSum γ x.1 * lineSum γ x.1 = 1 := by
  rw [lineSum_mul_self hγ, x.2, one_smul]

theorem lineSum_unitary (hγ : IsFrame J γ) (x : Direction) :
    (lineSum γ x.1)ᴴ * lineSum γ x.1 = 1 := by
  rw [lineSum_conjTranspose hγ, lineSum_sq hγ]

theorem trace_lineSum_mul (hγ : IsFrame J γ) (x : Fin 5 → ℝ) (t : Fin 5) :
    (lineSum γ x * γ t).trace = 4 * (x t : ℂ) := by
  unfold lineSum
  rw [Finset.sum_mul, Matrix.trace_sum, Finset.sum_eq_single t]
  · rw [smul_mul_assoc, Matrix.trace_smul, trace_mul_of_rel hγ.rel, if_pos rfl, smul_eq_mul]
    ring
  · intro s _ hs
    rw [smul_mul_assoc, Matrix.trace_smul, trace_mul_of_rel hγ.rel, if_neg hs, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ t) h

/-- The coefficients of an observable are determined by it. -/
theorem lineSum_injective (hγ : IsFrame J γ) : Function.Injective (lineSum γ) := by
  intro x y h
  funext t
  have h1 := trace_lineSum_mul hγ x t
  rw [h, trace_lineSum_mul hγ y t] at h1
  have h2 : (y t : ℂ) = (x t : ℂ) := mul_left_cancel₀ (by norm_num) h1
  exact_mod_cast h2.symm

/-- **Conversely.** Every shared observable of the pairing with square one is the
observable of exactly one direction. -/
theorem exists_unique_direction (hJ : IsPairing J) (hγ : IsFrame J γ) {X : Matrix (Fin 4) (Fin 4) ℂ}
    (hX : IsSharedObservable J X) (h1 : X * X = 1) : ∃! x : Direction, X = lineSum γ x.1 := by
  obtain ⟨c, hc⟩ := frame_spans hJ hγ.shared hγ.rel hX
  have hc' : X = lineSum γ c := hc
  have hnorm : ∑ t, c t ^ 2 = 1 := by
    have h2 := lineSum_mul_self hγ c
    rw [← hc', h1] at h2
    have h3 := congrFun (congrFun h2 0) 0
    rw [Matrix.one_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul, mul_one] at h3
    exact_mod_cast h3.symm
  refine ⟨⟨c, hnorm⟩, hc', fun y hy => ?_⟩
  apply Subtype.ext
  exact lineSum_injective hγ (hy.symm.trans hc')

end Frame

/-! ## The norm of the pair under the operations -/

section Norms

variable {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

theorem pairNorm_sharedSign (hγ : IsFrame J γ) (s : Fin 5) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    pairNorm (sharedSign γ s X) = pairNorm X := by
  unfold pairNorm sharedSign
  rw [pair_trace, hγ.line_unitary s]
  simp only [Matrix.mul_one, Matrix.transpose_one]
  rw [Matrix.trace_mul_comm]

theorem pairNorm_apply (hγ : IsFrame J γ) (p : Participant) (x : Direction)
    (X : Matrix (Fin 4) (Fin 4) ℂ) :
    pairNorm (sharedOp γ (p, SharedSetting.apply x, true) X) = pairNorm X := by
  cases p with
  | first => rw [sharedOp_first_apply, pairNorm_mul_left _ _ (lineSum_unitary hγ x)]
  | second => rw [sharedOp_second_apply, pairNorm_mul_right _ _ (lineSum_unitary hγ x)]

theorem pairNorm_test (hγ : IsFrame J γ) (p : Participant) (s : Fin 5) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    pairNorm (sharedOp γ (p, SharedSetting.test s, true) X) +
      pairNorm (sharedOp γ (p, SharedSetting.test s, false) X) = pairNorm X := by
  rw [sharedOp_test_true, sharedOp_test_false, pairNorm_smul, pairNorm_smul, normSq_half, ← mul_add,
    pairNorm_add_add_sub, pairNorm_sharedSign hγ]
  ring

/-- An application keeps the norm of the pair; the two readings of a test split it. -/
theorem pairNorm_exhaust (hγ : IsFrame J γ) (p : Participant) (s : SharedSetting)
    (X : Matrix (Fin 4) (Fin 4) ℂ) :
    pairNorm (sharedOp γ (p, s, true) X) + pairNorm (sharedOp γ (p, s, false) X) = pairNorm X := by
  cases s with
  | apply x => rw [pairNorm_apply hγ, sharedOp_apply_false, pairNorm_zero, add_zero]
  | test s => exact pairNorm_test hγ p s X

end Norms

/-! ## The description -/

/-- **The description of what the two systems register in common.** -/
noncomputable def PairState.sharedDescription (Ω : PairState 4) (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ)
    (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) : Description Participant SharedSetting Bool where
  prob h := (Ω.sharedAfter γ h * (Ω.sharedAfter γ h)ᴴ).trace.re
  prob_nonneg := fun h => re_trace_mul_conjTranspose_nonneg _
  prob_nil := by
    show (Ω.B * Ω.Bᴴ).trace.re = 1
    rw [Ω.normalized, Complex.one_re]
  prob_exhaust := by
    intro h p s
    show ∑ b : Bool, pairNorm (runFrom γ Ω.B (h ++ [(p, s, b)])) = pairNorm (runFrom γ Ω.B h)
    rw [Fintype.sum_bool, runFrom_append, runFrom_append, runFrom_singleton, runFrom_singleton]
    exact pairNorm_exhaust hγ p s _

section Description

variable {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

theorem prob_eq {Ω : PairState 4} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ)
    (h : List (Participant × SharedSetting × Bool)) :
    (Ω.sharedDescription γ hγ).prob h = pairNorm (runFrom γ Ω.B h) := rfl

end Description

/-! ## Directions and the settings derived from them -/

/-- The opposite direction (the other name of the two readings of its observable). -/
def Direction.neg (x : Direction) : Direction :=
  ⟨-x.1, by simpa only [Pi.neg_apply, neg_sq] using x.2⟩

theorem Direction.neg_val (x : Direction) : x.neg.1 = -x.1 := rfl

/-- A direction with its lines renamed by `π`: the coefficients `x ∘ π⁻¹`. -/
def Direction.rename (π : Equiv.Perm (Fin 5)) (x : Direction) : Direction :=
  ⟨x.1 ∘ π.symm, (Equiv.sum_comp π.symm (fun t => x.1 t ^ 2)).trans x.2⟩

/-- The direction of the line `t`. -/
def lineDir (t : Fin 5) : Direction :=
  ⟨Pi.single t 1, by
    rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hs
      simp [Pi.single_eq_of_ne hs]
    · intro h
      exact absurd (Finset.mem_univ t) h⟩

/-- The uniform direction: every coefficient `1/√5`. -/
noncomputable def uniformDir : Direction :=
  ⟨fun _ => (Real.sqrt 5)⁻¹, by
    simp only [inv_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num⟩

/-- `x` reflected in `u`: the coefficients `2 ⟨u, x⟩ u - x`. -/
def Direction.reflect (u x : Direction) : Direction :=
  ⟨fun s => 2 * (∑ t, u.1 t * x.1 t) * u.1 s - x.1 s, by
    have hu : ∑ t, u.1 t ^ 2 = 1 := u.2
    have hx : ∑ t, x.1 t ^ 2 = 1 := x.2
    have key : ∀ c : ℝ, ∑ s, (2 * c * u.1 s - x.1 s) ^ 2 =
        4 * c ^ 2 * (∑ s, u.1 s ^ 2) - 4 * c * (∑ s, u.1 s * x.1 s) + ∑ s, x.1 s ^ 2 := by
      intro c
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    show ∑ s, (2 * (∑ t, u.1 t * x.1 t) * u.1 s - x.1 s) ^ 2 = 1
    rw [key, hu, hx]
    ring⟩

theorem Direction.reflect_val (u x : Direction) :
    (u.reflect x).1 = (2 * ∑ t, u.1 t * x.1 t) • u.1 - x.1 := by
  funext s
  show 2 * (∑ t, u.1 t * x.1 t) * u.1 s - x.1 s = (2 * ∑ t, u.1 t * x.1 t) * u.1 s - x.1 s
  rfl

/-- The renaming of the lines in a setting. -/
def renameSetting (π : Equiv.Perm (Fin 5)) : SharedSetting → SharedSetting
  | SharedSetting.apply x => SharedSetting.apply (x.rename π)
  | SharedSetting.test s => SharedSetting.test (π s)

/-- The record with the lines renamed by `π`. -/
def renameRecord (π : Equiv.Perm (Fin 5)) (h : List (Participant × SharedSetting × Bool)) :
    List (Participant × SharedSetting × Bool) :=
  h.map fun a => (a.1, renameSetting π a.2.1, a.2.2)

section Instruments

variable {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-- The application of the observable of a direction at one end, as an instrument of one system: the
matrix `lineSum γ x` for the reading `true` and `0` for `false`. -/
noncomputable def applyInst (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (hγ : IsFrame J γ) (x : Direction) :
    Instrument 4 Bool :=
  ⟨fun b => bif b then lineSum γ x.1 else 0, by
    rw [Fintype.sum_bool]
    show (lineSum γ x.1)ᴴ * lineSum γ x.1 + (0 : Matrix (Fin 4) (Fin 4) ℂ)ᴴ * 0 = 1
    rw [lineSum_unitary hγ, Matrix.conjTranspose_zero, Matrix.zero_mul, add_zero]⟩

theorem half_plus_herm (hγ : IsFrame J γ) (s : Fin 5) :
    ((1 / 2 : ℂ) • (1 + γ s))ᴴ = (1 / 2 : ℂ) • (1 + γ s) := by
  rw [Matrix.conjTranspose_smul, star_half, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    hγ.line_herm]

theorem half_minus_herm (hγ : IsFrame J γ) (s : Fin 5) :
    ((1 / 2 : ℂ) • (1 - γ s))ᴴ = (1 / 2 : ℂ) • (1 - γ s) := by
  rw [Matrix.conjTranspose_smul, star_half, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    hγ.line_herm]

theorem half_plus_idem (hγ : IsFrame J γ) (s : Fin 5) :
    (1 / 2 : ℂ) • (1 + γ s) * ((1 / 2 : ℂ) • (1 + γ s)) = (1 / 2 : ℂ) • (1 + γ s) := by
  simp only [smul_mul_smul_comm, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    hγ.line_sq s]
  module

theorem half_minus_mul_plus (hγ : IsFrame J γ) (s : Fin 5) :
    (1 / 2 : ℂ) • (1 - γ s) * ((1 / 2 : ℂ) • (1 + γ s)) = 0 := by
  simp only [smul_mul_smul_comm, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    hγ.line_sq s]
  module

theorem half_plus_mul_minus (hγ : IsFrame J γ) (s : Fin 5) :
    (1 / 2 : ℂ) • (1 + γ s) * ((1 / 2 : ℂ) • (1 - γ s)) = 0 := by
  simp only [smul_mul_smul_comm, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    hγ.line_sq s]
  module

/-- The two readings of the line `s` on one system: the projectors `(1 ± γ_s)/2`. -/
noncomputable def lineInst (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (hγ : IsFrame J γ) (s : Fin 5) :
    Instrument 4 Bool :=
  projInst ((1 / 2 : ℂ) • (1 + γ s)) (half_plus_herm hγ s) (half_plus_idem hγ s)

theorem lineInst_true (hγ : IsFrame J γ) (s : Fin 5) :
    (lineInst γ hγ s).1 true = (1 / 2 : ℂ) • (1 + γ s) := rfl

theorem lineInst_false (hγ : IsFrame J γ) (s : Fin 5) :
    (lineInst γ hγ s).1 false = (1 / 2 : ℂ) • (1 - γ s) := by
  show 1 - (1 / 2 : ℂ) • (1 + γ s) = (1 / 2 : ℂ) • (1 - γ s)
  module

theorem lineInst_val (hγ : IsFrame J γ) (s : Fin 5) (a : Bool) :
    (lineInst γ hγ s).1 a = (1 / 2 : ℂ) • (1 + (if a then (1 : ℂ) else -1) • γ s) := by
  cases a
  · rw [lineInst_false, if_neg Bool.false_ne_true]
    module
  · rw [lineInst_true, if_pos rfl, one_smul]

theorem normSq_sign (a : Bool) : Complex.normSq (if a then (1 : ℂ) else -1) = 1 := by
  cases a
  · rw [if_neg Bool.false_ne_true, Complex.normSq_neg, Complex.normSq_one]
  · rw [if_pos rfl, Complex.normSq_one]

theorem applyInst_true (hγ : IsFrame J γ) (x : Direction) :
    (applyInst γ hγ x).1 true = lineSum γ x.1 := rfl

end Instruments

/-! ## One table for every pair and every frame -/

section OneTable

variable {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

theorem lineSum_conj {γ' : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} {V : Matrix (Fin 4) (Fin 4) ℂ}
    (hγ' : ∀ s, γ' s = V * γ s * Vᴴ) (x : Fin 5 → ℝ) : lineSum γ' x = V * lineSum γ x * Vᴴ := by
  unfold lineSum
  rw [conj_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [hγ' s]

theorem sharedOp_conj {γ' : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} {V : Matrix (Fin 4) (Fin 4) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin 4) ℂ) (hγ' : ∀ s, γ' s = V * γ s * Vᴴ)
    (a : Participant × SharedSetting × Bool) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    sharedOp γ' a (V * X * Vᵀ) = V * sharedOp γ a X * Vᵀ := by
  have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.1 hV
  have hc : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, Vᴴ * (V * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hVV, Matrix.one_mul]
  have hcT : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, Vᵀ * (Vᴴᵀ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, hVV, Matrix.transpose_one, Matrix.one_mul]
  have hσ : ∀ s, sharedSign γ' s (V * X * Vᵀ) = V * sharedSign γ s X * Vᵀ := fun s => by
    unfold sharedSign
    rw [hγ' s]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc, hc, hcT]
  obtain ⟨p, s, b⟩ := a
  cases s with
  | apply x =>
    cases b with
    | false => rw [sharedOp_apply_false, sharedOp_apply_false, Matrix.mul_zero, Matrix.zero_mul]
    | true =>
      cases p with
      | first =>
        rw [sharedOp_first_apply, sharedOp_first_apply, lineSum_conj hγ' x.1]
        simp only [Matrix.mul_assoc, hc]
      | second =>
        rw [sharedOp_second_apply, sharedOp_second_apply, lineSum_conj hγ' x.1]
        simp only [Matrix.transpose_mul, Matrix.mul_assoc, hcT]
  | test s =>
    cases b with
    | false =>
      rw [sharedOp_test_false, sharedOp_test_false, hσ s, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_sub, Matrix.sub_mul]
    | true =>
      rw [sharedOp_test_true, sharedOp_test_true, hσ s, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_add, Matrix.add_mul]

theorem runFrom_conj {γ' : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} {V : Matrix (Fin 4) (Fin 4) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin 4) ℂ) (hγ' : ∀ s, γ' s = V * γ s * Vᴴ)
    (X : Matrix (Fin 4) (Fin 4) ℂ) (h : List (Participant × SharedSetting × Bool)) :
    runFrom γ' (V * X * Vᵀ) h = V * runFrom γ X h * Vᵀ := by
  induction h generalizing X with
  | nil => rfl
  | cons a h ih => rw [runFrom_cons, runFrom_cons, sharedOp_conj hV hγ', ih]

theorem sharedOp_neg_frame (a : Participant × SharedSetting × Bool) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    sharedOp (fun s => -γ s) a X = sharedOp γ a X ∨ sharedOp (fun s => -γ s) a X = -sharedOp γ a X := by
  have hl : ∀ x : Fin 5 → ℝ, lineSum (fun s => -γ s) x = -lineSum γ x := fun x => by
    unfold lineSum
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ => smul_neg _ _
  have hσ : ∀ s, sharedSign (fun s => -γ s) s X = sharedSign γ s X := fun s => by
    show -γ s * X * (-γ s)ᵀ = γ s * X * (γ s)ᵀ
    rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  obtain ⟨p, s, b⟩ := a
  cases s with
  | apply x =>
    cases b with
    | false =>
      left
      rw [sharedOp_apply_false, sharedOp_apply_false]
    | true =>
      right
      cases p with
      | first => rw [sharedOp_first_apply, sharedOp_first_apply, hl, Matrix.neg_mul]
      | second =>
        rw [sharedOp_second_apply, sharedOp_second_apply, hl, Matrix.transpose_neg, Matrix.mul_neg]
  | test s =>
    left
    cases b with
    | false => rw [sharedOp_test_false, sharedOp_test_false, hσ]
    | true => rw [sharedOp_test_true, sharedOp_test_true, hσ]

theorem runFrom_neg_frame (X : Matrix (Fin 4) (Fin 4) ℂ) (h : List (Participant × SharedSetting × Bool)) :
    runFrom (fun s => -γ s) X h = runFrom γ X h ∨ runFrom (fun s => -γ s) X h = -runFrom γ X h := by
  induction h generalizing X with
  | nil =>
    left
    rfl
  | cons a h ih =>
    rw [runFrom_cons, runFrom_cons]
    rcases sharedOp_neg_frame a X with e | e
    · rw [e]
      exact ih _
    · rw [e, runFrom_neg]
      rcases ih (sharedOp γ a X) with e' | e'
      · right
        rw [e']
      · left
        rw [e', neg_neg]

theorem prob_neg_frame {Ω : PairState 4} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) :
    (Ω.sharedDescription γ hγ).prob = (Ω.sharedDescription (fun s => -γ s) hγ.neg).prob := by
  funext h
  rw [prob_eq, prob_eq]
  rcases runFrom_neg_frame (γ := γ) Ω.B h with e | e
  · rw [e]
  · rw [e, pairNorm_neg]

end OneTable

/-- **ONE TABLE.** For two pairs and two frames, whatever they are, the descriptions of what
the two systems register in common are one and the same description. -/
theorem sharedDescription_eq (Ω Ω' : PairState 4) (hJ : IsPairing ((2 : ℂ) • Ω.B))
    (hJ' : IsPairing ((2 : ℂ) • Ω'.B)) {γ γ' : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (hγ' : IsFrame ((2 : ℂ) • Ω'.B) γ') :
    Ω.sharedDescription γ hγ = Ω'.sharedDescription γ' hγ' := by
  apply Description.ext_of_prob
  have key : ∀ {δ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ} (hδ : IsFrame ((2 : ℂ) • Ω.B) δ),
      Problem.Words.omega δ = Problem.Words.omega γ' →
      (Ω.sharedDescription δ hδ).prob = (Ω'.sharedDescription γ' hγ').prob := by
    intro δ hδ hω
    obtain ⟨V, hV, hγV, hJV⟩ := IsFrame.exists_unitary hJ hJ' hδ hγ' hω
    have hB : Ω'.B = V * Ω.B * Vᵀ := by
      have h2 : (2 : ℂ) • Ω'.B = (2 : ℂ) • (V * Ω.B * Vᵀ) := by
        rw [hJV, Matrix.mul_smul, Matrix.smul_mul]
      exact smul_two_cancel h2
    funext h
    rw [prob_eq, prob_eq, hB, runFrom_conj hV hγV, pairNorm_conj _ _ (Matrix.mem_unitaryGroup_iff'.1 hV)]
  rcases IsFrame.omega_eq hJ hγ with h1 | h1 <;> rcases IsFrame.omega_eq hJ' hγ' with h2 | h2
  · exact key hγ (h1.trans h2.symm)
  · rw [prob_neg_frame hγ]
    exact key hγ.neg (by rw [IsFrame.omega_neg, h1, h2])
  · rw [prob_neg_frame hγ]
    exact key hγ.neg (by rw [IsFrame.omega_neg, h1, h2, neg_neg])
  · exact key hγ (h1.trans h2.symm)

/-! ## The shared tests -/

section Tests

variable {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-- A shared sign is its own inverse. -/
theorem sharedSign_sharedSign (hγ : IsFrame J γ) (s : Fin 5) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    sharedSign γ s (sharedSign γ s X) = X := by
  unfold sharedSign
  rw [show γ s * (γ s * X * (γ s)ᵀ) * (γ s)ᵀ = (γ s * γ s) * X * ((γ s)ᵀ * (γ s)ᵀ) by
      simp only [Matrix.mul_assoc],
    hγ.line_sq, hγ.line_transpose_sq, Matrix.one_mul, Matrix.mul_one]

/-- Two shared signs commute. -/
theorem sharedSign_comm (hγ : IsFrame J γ) (s t : Fin 5) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    sharedSign γ s (sharedSign γ t X) = sharedSign γ t (sharedSign γ s X) := by
  by_cases hst : s = t
  · rw [hst]
  · unfold sharedSign
    have h1 : γ s * γ t = -(γ t * γ s) := hγ.line_anti hst
    have h2 : (γ t)ᵀ * (γ s)ᵀ = -((γ s)ᵀ * (γ t)ᵀ) := by
      rw [← Matrix.transpose_mul, h1, Matrix.transpose_neg, Matrix.transpose_mul]
    calc γ s * (γ t * X * (γ t)ᵀ) * (γ s)ᵀ = (γ s * γ t) * X * ((γ t)ᵀ * (γ s)ᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = (γ t * γ s) * X * ((γ s)ᵀ * (γ t)ᵀ) := by rw [h1, h2, Matrix.neg_mul, neg_mul_neg]
      _ = γ t * (γ s * X * (γ s)ᵀ) * (γ t)ᵀ := by simp only [Matrix.mul_assoc]

/-- The product of the five lines is `1` or `-1`. -/
theorem frame_omega (hγ : IsFrame J γ) : Problem.Words.omega γ = 1 ∨ Problem.Words.omega γ = -1 := by
  have hc : ∀ s, Problem.Words.omega γ * γ s = γ s * Problem.Words.omega γ := by
    intro s
    rw [Problem.Words.letter_omega hγ.rel_words s, Problem.Words.zpow_mod2 hγ.rel_words.zz,
      show (5 + 1) % 2 = 0 by decide, pow_zero, one_mul]
  have hsq : Problem.Words.omega γ * Problem.Words.omega γ = 1 := by
    rw [Problem.Words.omega_sq hγ.rel_words, Problem.Words.zpow_mod2 hγ.rel_words.zz,
      show Nat.choose 5 2 % 2 = 0 by decide, pow_zero]
  have h1 := hγ.eq_smul_one_of_commute hc
  generalize (Problem.Words.omega γ).trace / 4 = c at h1
  have h2 : c * c = 1 := by
    rw [h1, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul] at hsq
    have h3 := congrFun (congrFun hsq 0) 0
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h3
    exact h3
  rcases mul_self_eq_one_iff.1 h2 with h3 | h3
  · left
    rw [h1, h3, one_smul]
  · right
    rw [h1, h3, neg_one_smul]

/-- **THE FIVE MULTIPLY TO ONE**, on every state of the pair. -/
theorem sharedSign_five (hγ : IsFrame J γ) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    sharedSign γ 0 (sharedSign γ 1 (sharedSign γ 2 (sharedSign γ 3 (sharedSign γ 4 X)))) = X := by
  have hω := frame_omega hγ
  rw [omega_five] at hω
  have e : sharedSign γ 0 (sharedSign γ 1 (sharedSign γ 2 (sharedSign γ 3 (sharedSign γ 4 X)))) =
      (γ 0 * γ 1 * γ 2 * γ 3 * γ 4) * X * (γ 0 * γ 1 * γ 2 * γ 3 * γ 4)ᵀ := by
    unfold sharedSign
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [e]
  rcases hω with h | h
  · rw [h, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  · rw [h, Matrix.transpose_neg, Matrix.transpose_one, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg,
      Matrix.mul_one, neg_neg]

theorem sharedOp_test_idem (hγ : IsFrame J γ) (p q : Participant) (s : Fin 5) (b : Bool)
    (X : Matrix (Fin 4) (Fin 4) ℂ) :
    sharedOp γ (q, SharedSetting.test s, b) (sharedOp γ (p, SharedSetting.test s, b) X) =
      sharedOp γ (p, SharedSetting.test s, b) X := by
  cases b
  · rw [sharedOp_test_false, sharedOp_test_false, sharedSign_smul, sharedSign_sub,
      sharedSign_sharedSign hγ]
    module
  · rw [sharedOp_test_true, sharedOp_test_true, sharedSign_smul, sharedSign_add,
      sharedSign_sharedSign hγ]
    module

theorem sharedOp_test_orth (hγ : IsFrame J γ) (p q : Participant) (s : Fin 5) (b : Bool)
    (X : Matrix (Fin 4) (Fin 4) ℂ) :
    sharedOp γ (q, SharedSetting.test s, !b) (sharedOp γ (p, SharedSetting.test s, b) X) = 0 := by
  cases b
  · rw [Bool.not_false, sharedOp_test_true, sharedOp_test_false, sharedSign_smul, sharedSign_sub,
      sharedSign_sharedSign hγ]
    module
  · rw [Bool.not_true, sharedOp_test_false, sharedOp_test_true, sharedSign_smul, sharedSign_add,
      sharedSign_sharedSign hγ]
    module

theorem sharedOp_test_comm (hγ : IsFrame J γ) (p q : Participant) (s t : Fin 5) (a b : Bool)
    (Y : Matrix (Fin 4) (Fin 4) ℂ) :
    sharedOp γ (q, SharedSetting.test t, b) (sharedOp γ (p, SharedSetting.test s, a) Y) =
      sharedOp γ (p, SharedSetting.test s, a) (sharedOp γ (q, SharedSetting.test t, b) Y) := by
  cases a <;> cases b <;>
    (simp only [sharedOp_test_true, sharedOp_test_false, sharedSign_smul, sharedSign_add,
        sharedSign_sub]
     rw [sharedSign_comm hγ t s]
     module)

/-- The shared sign of a line on a state after its test is the sign of the reading. -/
theorem sharedSign_test (hγ : IsFrame J γ) (p : Participant) (s : Fin 5) (c : Bool)
    (W : Matrix (Fin 4) (Fin 4) ℂ) :
    sharedSign γ s (sharedOp γ (p, SharedSetting.test s, c) W) =
      (if c then (1 : ℂ) else -1) • sharedOp γ (p, SharedSetting.test s, c) W := by
  cases c
  · rw [sharedOp_test_false, sharedSign_smul, sharedSign_sub, sharedSign_sharedSign hγ,
      if_neg Bool.false_ne_true]
    module
  · rw [sharedOp_test_true, sharedSign_smul, sharedSign_add, sharedSign_sharedSign hγ, if_pos rfl]
    module

theorem sharedSign_sharedOp_test (hγ : IsFrame J γ) (s : Fin 5) (q : Participant) (t : Fin 5) (c : Bool)
    (W : Matrix (Fin 4) (Fin 4) ℂ) :
    sharedSign γ s (sharedOp γ (q, SharedSetting.test t, c) W) =
      sharedOp γ (q, SharedSetting.test t, c) (sharedSign γ s W) := by
  cases c
  · rw [sharedOp_test_false, sharedOp_test_false, sharedSign_smul, sharedSign_sub,
      sharedSign_comm hγ s t]
  · rw [sharedOp_test_true, sharedOp_test_true, sharedSign_smul, sharedSign_add,
      sharedSign_comm hγ s t]

theorem sharedSign_runFrom_tests (hγ : IsFrame J γ) (s : Fin 5) (p : Participant) (b : Fin 5 → Bool)
    (L : List (Fin 5)) (W : Matrix (Fin 4) (Fin 4) ℂ) :
    sharedSign γ s (runFrom γ W (L.map fun u => (p, SharedSetting.test u, b u))) =
      runFrom γ (sharedSign γ s W) (L.map fun u => (p, SharedSetting.test u, b u)) := by
  induction L generalizing W with
  | nil => rfl
  | cons u L ih =>
    rw [List.map_cons, runFrom_cons, runFrom_cons, ih, sharedSign_sharedOp_test hγ]

theorem tests_sign (hγ : IsFrame J γ) (p : Participant) (b : Fin 5 → Bool) (L : List (Fin 5))
    (W : Matrix (Fin 4) (Fin 4) ℂ) (s : Fin 5) (hs : s ∈ L) :
    sharedSign γ s (runFrom γ W (L.map fun u => (p, SharedSetting.test u, b u))) =
      (if b s then (1 : ℂ) else -1) • runFrom γ W (L.map fun u => (p, SharedSetting.test u, b u)) := by
  induction L generalizing W with
  | nil => simp at hs
  | cons u L ih =>
    rw [List.map_cons, runFrom_cons]
    by_cases hsL : s ∈ L
    · exact ih _ hsL
    · have hsu : s = u := by
        rcases List.mem_cons.1 hs with h | h
        · exact h
        · exact absurd h hsL
      rw [← hsu, sharedSign_runFrom_tests hγ s p b L, sharedSign_test hγ p s (b s), runFrom_smul]

theorem sign_product_odd_int : ∀ b0 b1 b2 b3 b4 : Bool,
    Odd ((if b0 = false then 1 else 0) + (if b1 = false then 1 else 0) + (if b2 = false then 1 else 0) +
      (if b3 = false then 1 else 0) + (if b4 = false then 1 else 0)) →
    (if b4 then (1 : ℤ) else -1) * (if b3 then 1 else -1) * (if b2 then 1 else -1) *
      (if b1 then 1 else -1) * (if b0 then 1 else -1) = -1 := by
  decide

theorem sign_product_odd (b : Fin 5 → Bool) (hb : Odd (Finset.univ.filter fun s => b s = false).card) :
    (if b 4 then (1 : ℂ) else -1) * (if b 3 then 1 else -1) * (if b 2 then 1 else -1) *
      (if b 1 then 1 else -1) * (if b 0 then 1 else -1) = -1 := by
  rw [Finset.card_filter, Fin.sum_univ_five] at hb
  have h := sign_product_odd_int (b 0) (b 1) (b 2) (b 3) (b 4) hb
  have h2 := congrArg (fun z : ℤ => (z : ℂ)) h
  push_cast at h2
  exact h2

end Tests

section TestsDesc

variable {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-- A test repeated at once gives the same reading. -/
theorem prob_test_twice {Ω : PairState 4} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ)
    (h : List (Participant × SharedSetting × Bool)) (p q : Participant) (s : Fin 5) (b : Bool) :
    (Ω.sharedDescription γ hγ).prob (h ++ [(p, .test s, b), (q, .test s, b)]) =
      (Ω.sharedDescription γ hγ).prob (h ++ [(p, .test s, b)]) := by
  rw [prob_eq, prob_eq, runFrom_append, runFrom_append]
  show pairNorm (sharedOp γ (q, .test s, b) (sharedOp γ (p, .test s, b) (runFrom γ Ω.B h))) =
    pairNorm (sharedOp γ (p, .test s, b) (runFrom γ Ω.B h))
  rw [sharedOp_test_idem hγ]

/-- The other reading of a test repeated at once never occurs. -/
theorem prob_test_twice_ne {Ω : PairState 4} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ)
    (h : List (Participant × SharedSetting × Bool)) (p q : Participant) (s : Fin 5) (b : Bool) :
    (Ω.sharedDescription γ hγ).prob (h ++ [(p, .test s, b), (q, .test s, !b)]) = 0 := by
  rw [prob_eq, runFrom_append]
  show pairNorm (sharedOp γ (q, .test s, !b) (sharedOp γ (p, .test s, b) (runFrom γ Ω.B h))) = 0
  rw [sharedOp_test_orth hγ, pairNorm_zero]

/-- **An instance of A1.** A test belongs to neither system. -/
theorem test_participant_indistinguishable {Ω : PairState 4} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ)
    (s : Fin 5) (b : Bool) :
    (Ω.sharedDescription γ hγ).operations.Indistinguishable (Participant.first, .test s, b)
      (Participant.second, .test s, b) := by
  rintro ⟨u, w⟩
  have key : ∀ Y, sharedOp γ (Participant.first, SharedSetting.test s, b) Y =
      sharedOp γ (Participant.second, SharedSetting.test s, b) Y := by
    intro Y
    cases b <;> rfl
  show (Ω.sharedDescription γ hγ).prob (u ++ (Participant.first, SharedSetting.test s, b) :: w) =
    (Ω.sharedDescription γ hγ).prob (u ++ (Participant.second, SharedSetting.test s, b) :: w)
  rw [prob_eq, prob_eq, runFrom_append, runFrom_append, runFrom_cons, runFrom_cons, key]

/-- **An instance of A1.** The tests of two lines in either order. -/
theorem tests_commute {Ω : PairState 4} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (p q : Participant)
    (s t : Fin 5) (a b : Bool) :
    (Ω.sharedDescription γ hγ).segments.Indistinguishable [(p, .test s, a), (q, .test t, b)]
      [(q, .test t, b), (p, .test s, a)] := by
  rintro ⟨u, w⟩
  have key : ∀ Y, runFrom γ Y [(p, SharedSetting.test s, a), (q, SharedSetting.test t, b)] =
      runFrom γ Y [(q, SharedSetting.test t, b), (p, SharedSetting.test s, a)] :=
    fun Y => sharedOp_test_comm hγ p q s t a b Y
  show (Ω.sharedDescription γ hγ).prob
      (u ++ [(p, SharedSetting.test s, a), (q, SharedSetting.test t, b)] ++ w) =
    (Ω.sharedDescription γ hγ).prob
      (u ++ [(q, SharedSetting.test t, b), (p, SharedSetting.test s, a)] ++ w)
  simp only [prob_eq, runFrom_append, key]

theorem sharedOp_apply_neg (p : Participant) (x : Direction) (b : Bool) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    sharedOp γ (p, SharedSetting.apply x.neg, b) X = -sharedOp γ (p, SharedSetting.apply x, b) X := by
  cases b with
  | false => rw [sharedOp_apply_false, sharedOp_apply_false, neg_zero]
  | true =>
    cases p with
    | first => rw [sharedOp_first_apply, sharedOp_first_apply, Direction.neg_val, lineSum_neg, Matrix.neg_mul]
    | second =>
      rw [sharedOp_second_apply, sharedOp_second_apply, Direction.neg_val, lineSum_neg,
        Matrix.transpose_neg, Matrix.mul_neg]

/-- **An instance of A1.** The sign of a direction is a name. -/
theorem apply_neg_indistinguishable {Ω : PairState 4} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (p : Participant)
    (x : Direction) (b : Bool) :
    (Ω.sharedDescription γ hγ).operations.Indistinguishable (p, .apply x, b) (p, .apply x.neg, b) := by
  rintro ⟨u, w⟩
  show (Ω.sharedDescription γ hγ).prob (u ++ (p, SharedSetting.apply x, b) :: w) =
    (Ω.sharedDescription γ hγ).prob (u ++ (p, SharedSetting.apply x.neg, b) :: w)
  rw [prob_eq, prob_eq, runFrom_append, runFrom_append, runFrom_cons, runFrom_cons, sharedOp_apply_neg,
    runFrom_neg, pairNorm_neg]

theorem lineSum_lineDir (t : Fin 5) : lineSum γ (lineDir t).1 = γ t := by
  unfold lineSum
  rw [Finset.sum_eq_single t]
  · show (((Pi.single t 1 : Fin 5 → ℝ) t : ℝ) : ℂ) • γ t = γ t
    rw [Pi.single_eq_same, Complex.ofReal_one, one_smul]
  · intro s _ hs
    show (((Pi.single t 1 : Fin 5 → ℝ) s : ℝ) : ℂ) • γ s = 0
    rw [Pi.single_eq_of_ne hs, Complex.ofReal_zero, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ t) h

/-- **An instance of A1: THE SAME LINE TWICE AT ONCE BY ONE SYSTEM IS NO OPERATION.** -/
theorem line_twice_indistinguishable {Ω : PairState 4} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (p : Participant)
    (t : Fin 5) :
    (Ω.sharedDescription γ hγ).segments.Indistinguishable
      [(p, .apply (lineDir t), true), (p, .apply (lineDir t), true)] [] := by
  rintro ⟨u, w⟩
  have key : ∀ Y, runFrom γ Y [(p, SharedSetting.apply (lineDir t), true),
      (p, SharedSetting.apply (lineDir t), true)] = Y := by
    intro Y
    show sharedOp γ (p, SharedSetting.apply (lineDir t), true)
      (sharedOp γ (p, SharedSetting.apply (lineDir t), true) Y) = Y
    cases p with
    | first =>
      rw [sharedOp_first_apply, sharedOp_first_apply, lineSum_lineDir, ← Matrix.mul_assoc, hγ.line_sq,
        Matrix.one_mul]
    | second =>
      rw [sharedOp_second_apply, sharedOp_second_apply, lineSum_lineDir, Matrix.mul_assoc,
        hγ.line_transpose_sq, Matrix.mul_one]
  show (Ω.sharedDescription γ hγ).prob
      (u ++ [(p, SharedSetting.apply (lineDir t), true), (p, SharedSetting.apply (lineDir t), true)] ++ w) =
    (Ω.sharedDescription γ hγ).prob (u ++ [] ++ w)
  simp only [prob_eq, runFrom_append, key, runFrom_nil]

/-- A record of the five tests with an odd number of disagreements never occurs. -/
theorem prob_tests_odd {Ω : PairState 4} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ)
    (h : List (Participant × SharedSetting × Bool)) (p : Participant) (b : Fin 5 → Bool)
    (hb : Odd (Finset.univ.filter fun s => b s = false).card) :
    (Ω.sharedDescription γ hγ).prob (h ++ (List.finRange 5).map fun s => (p, .test s, b s)) = 0 := by
  rw [prob_eq, runFrom_append]
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = runFrom γ (runFrom γ Ω.B h)
      ((List.finRange 5).map fun s => (p, SharedSetting.test s, b s)) := ⟨_, rfl⟩
  rw [← hYdef]
  have hY : ∀ s, sharedSign γ s Y = (if b s then (1 : ℂ) else -1) • Y := fun s => by
    rw [hYdef]
    exact tests_sign hγ p b (List.finRange 5) _ s (List.mem_finRange s)
  have e3 : sharedSign γ 3 (sharedSign γ 4 Y) =
      ((if b 4 then (1 : ℂ) else -1) * (if b 3 then (1 : ℂ) else -1)) • Y := by
    rw [hY 4, sharedSign_smul, hY 3, smul_smul]
  have e2 : sharedSign γ 2 (sharedSign γ 3 (sharedSign γ 4 Y)) =
      ((if b 4 then (1 : ℂ) else -1) * (if b 3 then (1 : ℂ) else -1) *
        (if b 2 then (1 : ℂ) else -1)) • Y := by
    rw [e3, sharedSign_smul, hY 2, smul_smul]
  have e1 : sharedSign γ 1 (sharedSign γ 2 (sharedSign γ 3 (sharedSign γ 4 Y))) =
      ((if b 4 then (1 : ℂ) else -1) * (if b 3 then (1 : ℂ) else -1) *
        (if b 2 then (1 : ℂ) else -1) * (if b 1 then (1 : ℂ) else -1)) • Y := by
    rw [e2, sharedSign_smul, hY 1, smul_smul]
  have e0 : sharedSign γ 0 (sharedSign γ 1 (sharedSign γ 2 (sharedSign γ 3 (sharedSign γ 4 Y)))) =
      ((if b 4 then (1 : ℂ) else -1) * (if b 3 then (1 : ℂ) else -1) *
        (if b 2 then (1 : ℂ) else -1) * (if b 1 then (1 : ℂ) else -1) *
        (if b 0 then (1 : ℂ) else -1)) • Y := by
    rw [e1, sharedSign_smul, hY 0, smul_smul]
  have h5 := sharedSign_five hγ Y
  rw [e0, sign_product_odd b hb, neg_one_smul] at h5
  have hY0 : Y = 0 := by
    have h2 : (2 : ℂ) • Y = (2 : ℂ) • 0 := by
      rw [two_smul, smul_zero]
      nth_rewrite 1 [← h5]
      exact neg_add_cancel Y
    exact smul_two_cancel h2
  rw [hY0, pairNorm_zero]

end TestsDesc

/-! ### One shared test and the two one-sided readings -/

section OneSided

variable {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

theorem cross_zero {P1 Q1 P2 Q2 X : Matrix (Fin 4) (Fin 4) ℂ} (hQ2 : Q2ᴴ = Q2) (h : Q2 * Q1 = 0) :
    P1 * X * Q1ᵀ * (P2 * X * Q2ᵀ)ᴴ = 0 := by
  have e : Q1ᵀ * Q2ᵀᴴ = 0 := by
    rw [transpose_conjTranspose_swap, hQ2, ← Matrix.transpose_mul, h, Matrix.transpose_zero]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Q1ᵀ, e, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]

theorem halves_add (s : Fin 5) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    (1 / 2 : ℂ) • (1 + γ s) * X * ((1 / 2 : ℂ) • (1 + γ s))ᵀ +
        (1 / 2 : ℂ) • (1 - γ s) * X * ((1 / 2 : ℂ) • (1 - γ s))ᵀ =
      (1 / 2 : ℂ) • (X + sharedSign γ s X) := by
  unfold sharedSign
  simp only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  module

theorem halves_sub (s : Fin 5) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    (1 / 2 : ℂ) • (1 + γ s) * X * ((1 / 2 : ℂ) • (1 - γ s))ᵀ +
        (1 / 2 : ℂ) • (1 - γ s) * X * ((1 / 2 : ℂ) • (1 + γ s))ᵀ =
      (1 / 2 : ℂ) • (X - sharedSign γ s X) := by
  unfold sharedSign
  simp only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  module

/-- The reading 'agree' of one shared test is the two one-sided records with equal readings. -/
theorem pairNorm_test_true_eq (hγ : IsFrame J γ) (s : Fin 5) (p : Participant)
    (X : Matrix (Fin 4) (Fin 4) ℂ) :
    pairNorm (sharedOp γ (p, SharedSetting.test s, true) X) =
      pairNorm ((lineInst γ hγ s).1 true * X * ((lineInst γ hγ s).1 true)ᵀ) +
        pairNorm ((lineInst γ hγ s).1 false * X * ((lineInst γ hγ s).1 false)ᵀ) := by
  rw [sharedOp_test_true, lineInst_true, lineInst_false,
    ← pairNorm_add_of_orth _ _ (cross_zero (half_minus_herm hγ s) (half_minus_mul_plus hγ s)), halves_add]

/-- The reading 'disagree' of one shared test is the two one-sided records with unequal readings. -/
theorem pairNorm_test_false_eq (hγ : IsFrame J γ) (s : Fin 5) (p : Participant)
    (X : Matrix (Fin 4) (Fin 4) ℂ) :
    pairNorm (sharedOp γ (p, SharedSetting.test s, false) X) =
      pairNorm ((lineInst γ hγ s).1 true * X * ((lineInst γ hγ s).1 false)ᵀ) +
        pairNorm ((lineInst γ hγ s).1 false * X * ((lineInst γ hγ s).1 true)ᵀ) := by
  rw [sharedOp_test_false, lineInst_true, lineInst_false,
    ← pairNorm_add_of_orth _ _ (cross_zero (half_plus_herm hγ s) (half_plus_mul_minus hγ s)), halves_sub]

theorem description_prob_two (Ω : PairState 4) (h : List (Participant × Instrument 4 Bool × Bool))
    (K K' : Instrument 4 Bool) (a b : Bool) :
    (Ω.description Bool).prob (h ++ [(Participant.first, K, a), (Participant.second, K', b)]) =
      pairNorm (K.1 a * Ω.after h * (K'.1 b)ᵀ) := by
  have e : h ++ [(Participant.first, K, a), (Participant.second, K', b)] =
      (h ++ [(Participant.first, K, a)]) ++ [(Participant.second, K', b)] := by simp
  show (Ω.after (h ++ [(Participant.first, K, a), (Participant.second, K', b)]) *
      (Ω.after (h ++ [(Participant.first, K, a), (Participant.second, K', b)]))ᴴ).trace.re = _
  rw [e, Ω.after_append_second, Ω.after_append_first]
  rfl

theorem after_apps (Ω : PairState 4) (hγ : IsFrame J γ) (l : List (Participant × Direction)) :
    Ω.after (l.map fun a => (a.1, applyInst γ hγ a.2, true)) =
      runFrom γ Ω.B (l.map fun a => (a.1, SharedSetting.apply a.2, true)) := by
  induction l using List.reverseRecOn with
  | nil => simp [PairState.after, operationOf_nil, runFrom]
  | append_singleton l a ih =>
    rw [List.map_append, List.map_append, runFrom_append, List.map_cons, List.map_cons, List.map_nil,
      List.map_nil, runFrom_singleton]
    obtain ⟨p, x⟩ := a
    cases p with
    | first =>
      rw [Ω.after_append_first, ih, sharedOp_first_apply]
      rfl
    | second =>
      rw [Ω.after_append_second, ih, sharedOp_second_apply]
      rfl

/-- **ONE TEST IS A PROBABILITY OF THE PAIR'S OWN DESCRIPTION.** After applications at
either end, the reading 'agree' of a shared test has the probability of the two one-sided records with
equal readings together. -/
theorem prob_test_eq_oneSided {Ω : PairState 4} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ)
    (l : List (Participant × Direction)) (p : Participant) (s : Fin 5) :
    (Ω.sharedDescription γ hγ).prob
        (l.map (fun a => (a.1, SharedSetting.apply a.2, true)) ++ [(p, SharedSetting.test s, true)]) =
      (Ω.description Bool).prob (l.map (fun a => (a.1, applyInst γ hγ a.2, true)) ++
          [(Participant.first, lineInst γ hγ s, true), (Participant.second, lineInst γ hγ s, true)]) +
      (Ω.description Bool).prob (l.map (fun a => (a.1, applyInst γ hγ a.2, true)) ++
          [(Participant.first, lineInst γ hγ s, false), (Participant.second, lineInst γ hγ s, false)]) := by
  rw [prob_eq, runFrom_append, runFrom_singleton, description_prob_two, description_prob_two,
    after_apps Ω hγ l, pairNorm_test_true_eq hγ s p]

/-- **The reading 'disagree'**: the two one-sided records with unequal readings together. -/
theorem prob_test_false_eq_oneSided {Ω : PairState 4} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ)
    (l : List (Participant × Direction)) (p : Participant) (s : Fin 5) :
    (Ω.sharedDescription γ hγ).prob
        (l.map (fun a => (a.1, SharedSetting.apply a.2, true)) ++ [(p, SharedSetting.test s, false)]) =
      (Ω.description Bool).prob (l.map (fun a => (a.1, applyInst γ hγ a.2, true)) ++
          [(Participant.first, lineInst γ hγ s, true), (Participant.second, lineInst γ hγ s, false)]) +
      (Ω.description Bool).prob (l.map (fun a => (a.1, applyInst γ hγ a.2, true)) ++
          [(Participant.first, lineInst γ hγ s, false), (Participant.second, lineInst γ hγ s, true)]) := by
  rw [prob_eq, runFrom_append, runFrom_singleton, description_prob_two, description_prob_two,
    after_apps Ω hγ l, pairNorm_test_false_eq hγ s p]

end OneSided

/-! ## The outcomes; one step; the probabilities multiply -/

/-- The record of the five tests with the readings of the joint outcome `S`: the two disagree exactly on
the lines of `S`. -/
def readOutcome (p : Participant) (S : Vtx) : List (Participant × SharedSetting × Bool) :=
  (List.finRange 5).map fun s => (p, SharedSetting.test s, decide (s ∉ S.1))

/-- One step: a system applies the observable of a direction, then the five tests are read. -/
def stepRecord (p : Participant) (x : Direction) (S : Vtx) : List (Participant × SharedSetting × Bool) :=
  (p, SharedSetting.apply x, true) :: readOutcome p S

/-- The record of a list of steps from the outcome `S`: who applies, which direction, along which line. -/
def walkRecord : Vtx → List (Participant × Direction × Fin 5) → List (Participant × SharedSetting × Bool)
  | _, [] => []
  | S, a :: l => stepRecord a.1 a.2.1 (step S a.2.2) ++ walkRecord (step S a.2.2) l

/-- The lines of a list of steps. -/
def linesOf (l : List (Participant × Direction × Fin 5)) : List (Fin 5) := l.map fun a => a.2.2

/-- The outcome that a list of steps reaches from the origin. -/
def walkEnd (l : List (Participant × Direction × Fin 5)) : Vtx :=
  RepeatedReturns.endpoint vEmpty (linesOf l)

/-- The coefficients `X` have the joint outcome `S`: the shared sign of each line is `-1` on the lines of
`S` and `1` on the others. -/
def HasOutcome (γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (S : Vtx) (X : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  ∀ s, sharedSign γ s X = (if s ∈ S.1 then (-1 : ℂ) else 1) • X

theorem mem_step_iff (S : Vtx) (t s : Fin 5) : s ∈ (step S t).1 ↔ (s ∈ S.1 ↔ s = t) := by
  show s ∈ symmDiff S.1 (Problem.Graph.g t) ↔ _
  rw [Finset.mem_symmDiff]
  simp only [Problem.Graph.g, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
  tauto

theorem step_injective (S : Vtx) {u t : Fin 5} (h : step S u = step S t) : u = t :=
  Problem.Graph.g_inj u t (symmDiff_right_inj.1 (congrArg Subtype.val h))

/-- A line is in the endpoint of a word exactly when the word has an odd number of letters other than
it. -/
theorem mem_endpoint_iff (s : Fin 5) (w : List (Fin 5)) :
    s ∈ (RepeatedReturns.endpoint vEmpty w).1 ↔ (w.length + w.count s) % 2 = 1 := by
  induction w using List.reverseRecOn with
  | nil =>
    show s ∈ (∅ : Finset (Fin 5)) ↔ (0 + 0) % 2 = 1
    simp
  | append_singleton w t ih =>
    have e1 : RepeatedReturns.endpoint vEmpty (w ++ [t]) = step (RepeatedReturns.endpoint vEmpty w) t := by
      rw [RepeatedReturns.endpoint_append]
      rfl
    have e2 : (w ++ [t]).length = w.length + 1 := by simp
    rw [e1, mem_step_iff, ih, e2, List.count_append]
    by_cases h : s = t
    · subst h
      rw [List.count_singleton_self]
      constructor
      · intro hh
        have := hh.2 rfl
        omega
      · intro hh
        exact ⟨fun _ => rfl, fun _ => by omega⟩
    · have hc : [t].count s = 0 := List.count_eq_zero.2 (by simp [h])
      rw [hc]
      constructor
      · intro hh
        have hn : ¬ ((w.length + w.count s) % 2 = 1) := fun h' => h (hh.1 h')
        omega
      · intro hh
        constructor
        · intro hh2
          exfalso
          omega
        · intro hh2
          exact absurd hh2 h

section Outcomes

variable {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-- A shared sign on a word of lines times the pair. -/
theorem line_mul_word (hγ : IsFrame J γ) (s : Fin 5) (w : List (Fin 5)) :
    γ s * Problem.Words.P γ w.reverse * γ s =
      (if (w.length + w.count s) % 2 = 1 then (-1 : ℂ) else 1) • Problem.Words.P γ w.reverse := by
  have h := Problem.Words.comm_letter hγ.rel_words s w.reverse
  rw [List.length_reverse, List.count_reverse, Problem.Words.zpow_mod2 hγ.rel_words.zz] at h
  rw [h, Matrix.mul_assoc, Matrix.mul_assoc, hγ.line_sq, Matrix.mul_one]
  rcases Nat.mod_two_eq_zero_or_one (w.length + w.count s) with h0 | h0
  · rw [h0, pow_zero, Matrix.one_mul, if_neg (show ¬ ((0 : ℕ) = 1) by decide), one_smul]
  · rw [h0, pow_one, if_pos rfl, Matrix.neg_mul, Matrix.one_mul, neg_one_smul]

/-- After a word of lines applied at one end, the shared signs are those of its
endpoint. -/
theorem sharedSign_word {Ω : PairState 4} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (w : List (Fin 5)) (s : Fin 5) :
    sharedSign γ s (Problem.Words.P γ w.reverse * Ω.B) =
      (if s ∈ (RepeatedReturns.endpoint vEmpty w).1 then (-1 : ℂ) else 1) •
        (Problem.Words.P γ w.reverse * Ω.B) := by
  unfold sharedSign
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hγ.B_mul_transpose s, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    line_mul_word hγ s w, Matrix.smul_mul]
  by_cases h : s ∈ (RepeatedReturns.endpoint vEmpty w).1
  · rw [if_pos h, if_pos ((mem_endpoint_iff s w).1 h)]
  · rw [if_neg h, if_neg (fun h' => h ((mem_endpoint_iff s w).2 h'))]

theorem hasOutcome_B {Ω : PairState 4} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) : HasOutcome γ vEmpty Ω.B := by
  intro s
  have hs : s ∉ vEmpty.1 := by
    show s ∉ (∅ : Finset (Fin 5))
    simp
  rw [if_neg hs, one_smul]
  unfold sharedSign
  rw [Matrix.mul_assoc, hγ.B_mul_transpose s, ← Matrix.mul_assoc, hγ.line_sq s, Matrix.one_mul]

theorem HasOutcome.smul {S : Vtx} {X : Matrix (Fin 4) (Fin 4) ℂ} (hX : HasOutcome γ S X) (c : ℂ) :
    HasOutcome γ S (c • X) := by
  intro s
  rw [sharedSign_smul, hX s, smul_comm]

theorem sign_step (S : Vtx) (t s : Fin 5) :
    (if s ∈ (step S t).1 then (-1 : ℂ) else 1) =
      if s = t then (if s ∈ S.1 then (-1 : ℂ) else 1) else -(if s ∈ S.1 then (-1 : ℂ) else 1) := by
  by_cases hst : s = t
  · rw [if_pos hst]
    have h1 : s ∈ (step S t).1 ↔ s ∈ S.1 := by
      rw [mem_step_iff]
      exact ⟨fun h => h.2 hst, fun h => ⟨fun _ => hst, fun _ => h⟩⟩
    by_cases hS : s ∈ S.1
    · rw [if_pos (h1.2 hS), if_pos hS]
    · rw [if_neg (fun h => hS (h1.1 h)), if_neg hS]
  · rw [if_neg hst]
    have h1 : s ∈ (step S t).1 ↔ s ∉ S.1 := by
      rw [mem_step_iff]
      exact ⟨fun h hS => hst (h.1 hS), fun h => ⟨fun hS => absurd hS h, fun h' => absurd h' hst⟩⟩
    by_cases hS : s ∈ S.1
    · rw [if_neg (fun h => (h1.1 h) hS), if_pos hS]
      norm_num
    · rw [if_pos (h1.2 hS), if_neg hS]

theorem hasOutcome_line_left (hγ : IsFrame J γ) {S : Vtx} {X : Matrix (Fin 4) (Fin 4) ℂ}
    (hX : HasOutcome γ S X) (t : Fin 5) : HasOutcome γ (step S t) (γ t * X) := by
  intro s
  rw [sign_step]
  by_cases hst : s = t
  · rw [if_pos hst, ← hst]
    have e : sharedSign γ s (γ s * X) = γ s * sharedSign γ s X := by
      unfold sharedSign
      simp only [Matrix.mul_assoc]
    rw [e, hX s, Matrix.mul_smul]
  · rw [if_neg hst]
    have e : sharedSign γ s (γ t * X) = -(γ t * sharedSign γ s X) := by
      unfold sharedSign
      rw [← Matrix.mul_assoc (γ s) (γ t) X, hγ.line_anti hst]
      simp only [Matrix.neg_mul, Matrix.mul_assoc]
    rw [e, hX s, Matrix.mul_smul, neg_smul]

theorem hasOutcome_line_right (hγ : IsFrame J γ) {S : Vtx} {X : Matrix (Fin 4) (Fin 4) ℂ}
    (hX : HasOutcome γ S X) (t : Fin 5) : HasOutcome γ (step S t) (X * (γ t)ᵀ) := by
  intro s
  rw [sign_step]
  by_cases hst : s = t
  · rw [if_pos hst, ← hst]
    have e : sharedSign γ s (X * (γ s)ᵀ) = sharedSign γ s X * (γ s)ᵀ := by
      unfold sharedSign
      simp only [Matrix.mul_assoc]
    rw [e, hX s, Matrix.smul_mul]
  · rw [if_neg hst]
    have h2 : (γ t)ᵀ * (γ s)ᵀ = -((γ s)ᵀ * (γ t)ᵀ) := by
      rw [← Matrix.transpose_mul, hγ.line_anti hst, Matrix.transpose_neg, Matrix.transpose_mul]
    have e : sharedSign γ s (X * (γ t)ᵀ) = -(sharedSign γ s X * (γ t)ᵀ) := by
      unfold sharedSign
      rw [Matrix.mul_assoc (γ s) (X * (γ t)ᵀ), Matrix.mul_assoc X, h2]
      simp only [Matrix.mul_neg, Matrix.mul_assoc]
    rw [e, hX s, Matrix.smul_mul, neg_smul]

theorem hasOutcome_lineApply (hγ : IsFrame J γ) {S : Vtx} {X : Matrix (Fin 4) (Fin 4) ℂ}
    (hX : HasOutcome γ S X) (p : Participant) (t : Fin 5) :
    HasOutcome γ (step S t) (sharedOp γ (p, SharedSetting.apply (lineDir t), true) X) := by
  cases p with
  | first =>
    rw [sharedOp_first_apply, lineSum_lineDir]
    exact hasOutcome_line_left hγ hX t
  | second =>
    rw [sharedOp_second_apply, lineSum_lineDir]
    exact hasOutcome_line_right hγ hX t

theorem pairNorm_lineApply (hγ : IsFrame J γ) (p : Participant) (t : Fin 5) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    pairNorm (sharedOp γ (p, SharedSetting.apply (lineDir t), true) X) = pairNorm X :=
  pairNorm_apply hγ p (lineDir t) X

theorem sharedOp_apply_sum (p : Participant) (x : Direction) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    sharedOp γ (p, SharedSetting.apply x, true) X =
      ∑ t, (x.1 t : ℂ) • sharedOp γ (p, SharedSetting.apply (lineDir t), true) X := by
  cases p with
  | first =>
    simp only [sharedOp_first_apply, lineSum_lineDir]
    unfold lineSum
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => smul_mul_assoc _ _ _
  | second =>
    simp only [sharedOp_second_apply, lineSum_lineDir]
    unfold lineSum
    rw [Matrix.transpose_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.transpose_smul, Matrix.mul_smul]

theorem sharedOp_read {T : Vtx} {Z : Matrix (Fin 4) (Fin 4) ℂ} (hZ : HasOutcome γ T Z) (p : Participant)
    (s : Fin 5) (S' : Vtx) :
    sharedOp γ (p, SharedSetting.test s, decide (s ∉ S'.1)) Z = if (s ∈ T.1 ↔ s ∈ S'.1) then Z else 0 := by
  by_cases h1 : s ∈ S'.1
  · have hd : decide (s ∉ S'.1) = false := by simp [h1]
    rw [hd, sharedOp_test_false, hZ s]
    by_cases h2 : s ∈ T.1
    · rw [if_pos h2, if_pos (iff_of_true h2 h1)]
      module
    · rw [if_neg h2, if_neg (fun h => h2 (h.2 h1))]
      module
  · have hd : decide (s ∉ S'.1) = true := by simp [h1]
    rw [hd, sharedOp_test_true, hZ s]
    by_cases h2 : s ∈ T.1
    · rw [if_pos h2, if_neg (fun h => h1 (h.1 h2))]
      module
    · rw [if_neg h2, if_pos (iff_of_false h2 h1)]
      module

theorem runFrom_reads {T : Vtx} {Z : Matrix (Fin 4) (Fin 4) ℂ} (hZ : HasOutcome γ T Z) (p : Participant)
    (S' : Vtx) (L : List (Fin 5)) :
    runFrom γ Z (L.map fun s => (p, SharedSetting.test s, decide (s ∉ S'.1))) =
      if (∀ s ∈ L, (s ∈ T.1 ↔ s ∈ S'.1)) then Z else 0 := by
  induction L with
  | nil =>
    rw [if_pos (fun s hs => absurd hs (by simp))]
    rfl
  | cons s L ih =>
    rw [List.map_cons, runFrom_cons, sharedOp_read hZ]
    by_cases h : (s ∈ T.1 ↔ s ∈ S'.1)
    · rw [if_pos h, ih]
      by_cases hL : ∀ u ∈ L, (u ∈ T.1 ↔ u ∈ S'.1)
      · rw [if_pos hL, if_pos]
        intro u hu
        rcases List.mem_cons.1 hu with hu | hu
        · rw [hu]
          exact h
        · exact hL u hu
      · rw [if_neg hL, if_neg]
        intro hall
        exact hL fun u hu => hall u (List.mem_cons_of_mem _ hu)
    · rw [if_neg h, runFrom_zero, if_neg]
      intro hall
      exact h (hall s (List.mem_cons.2 (Or.inl rfl)))

theorem runFrom_readOutcome {T : Vtx} {Z : Matrix (Fin 4) (Fin 4) ℂ} (hZ : HasOutcome γ T Z)
    (p : Participant) (S' : Vtx) : runFrom γ Z (readOutcome p S') = if T = S' then Z else 0 := by
  unfold readOutcome
  rw [runFrom_reads hZ]
  by_cases hT : T = S'
  · rw [if_pos hT, if_pos]
    intro s _
    rw [hT]
  · rw [if_neg hT, if_neg]
    intro h
    apply hT
    apply Subtype.ext
    ext s
    exact h s (List.mem_finRange s)

/-- **One step.** From a state with the outcome `S`, an application of the observable of `x` followed by
the five tests that read the outcome one line `t` away gives `x_t` times the line `t` applied. -/
theorem runFrom_stepRecord_eq (hγ : IsFrame J γ) {S : Vtx} {X : Matrix (Fin 4) (Fin 4) ℂ}
    (hX : HasOutcome γ S X) (p : Participant) (x : Direction) (t : Fin 5) :
    runFrom γ X (stepRecord p x (step S t)) =
      (x.1 t : ℂ) • sharedOp γ (p, SharedSetting.apply (lineDir t), true) X := by
  unfold stepRecord
  rw [runFrom_cons, sharedOp_apply_sum, runFrom_sum]
  simp only [runFrom_smul]
  rw [Finset.sum_eq_single t]
  · rw [runFrom_readOutcome (hasOutcome_lineApply hγ hX p t), if_pos rfl]
  · intro u _ hu
    rw [runFrom_readOutcome (hasOutcome_lineApply hγ hX p u), if_neg (fun h => hu (step_injective S h)),
      smul_zero]
  · intro h
    exact absurd (Finset.mem_univ t) h

/-- **One step to an outcome not one line away** never occurs. -/
theorem runFrom_stepRecord_off (hγ : IsFrame J γ) {S : Vtx} {X : Matrix (Fin 4) (Fin 4) ℂ}
    (hX : HasOutcome γ S X) (p : Participant) (x : Direction) (S' : Vtx) (hS' : ∀ t, step S t ≠ S') :
    runFrom γ X (stepRecord p x S') = 0 := by
  unfold stepRecord
  rw [runFrom_cons, sharedOp_apply_sum, runFrom_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [runFrom_smul, runFrom_readOutcome (hasOutcome_lineApply hγ hX p t), if_neg (hS' t), smul_zero]

theorem walk_aux (hγ : IsFrame J γ) (l : List (Participant × Direction × Fin 5)) :
    ∀ (S : Vtx) (X : Matrix (Fin 4) (Fin 4) ℂ), HasOutcome γ S X →
      HasOutcome γ (RepeatedReturns.endpoint S (linesOf l)) (runFrom γ X (walkRecord S l)) ∧
        pairNorm (runFrom γ X (walkRecord S l)) = (l.map fun a => (a.2.1.1 a.2.2) ^ 2).prod * pairNorm X := by
  induction l with
  | nil =>
    intro S X hX
    refine ⟨hX, ?_⟩
    show pairNorm X = 1 * pairNorm X
    rw [one_mul]
  | cons a l ih =>
    intro S X hX
    have e : runFrom γ X (walkRecord S (a :: l)) =
        runFrom γ ((a.2.1.1 a.2.2 : ℂ) • sharedOp γ (a.1, SharedSetting.apply (lineDir a.2.2), true) X)
          (walkRecord (step S a.2.2) l) := by
      rw [show walkRecord S (a :: l) = stepRecord a.1 a.2.1 (step S a.2.2) ++ walkRecord (step S a.2.2) l
          from rfl, runFrom_append, runFrom_stepRecord_eq hγ hX]
    have hY : HasOutcome γ (step S a.2.2)
        ((a.2.1.1 a.2.2 : ℂ) • sharedOp γ (a.1, SharedSetting.apply (lineDir a.2.2), true) X) :=
      (hasOutcome_lineApply hγ hX a.1 a.2.2).smul _
    obtain ⟨h1, h2⟩ := ih (step S a.2.2) _ hY
    rw [e]
    refine ⟨h1, ?_⟩
    rw [h2, pairNorm_smul_ofReal, pairNorm_lineApply hγ]
    simp only [List.map_cons, List.prod_cons]
    ring

end Outcomes

section Walk

variable {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-- **THE PROBABILITIES MULTIPLY**, whatever the directions and whichever system applies. -/
theorem prob_walkRecord {Ω : PairState 4} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ)
    (l : List (Participant × Direction × Fin 5)) :
    (Ω.sharedDescription γ hγ).prob (walkRecord vEmpty l) = (l.map fun a => (a.2.1.1 a.2.2) ^ 2).prod := by
  rw [prob_eq, (walk_aux hγ l vEmpty Ω.B (hasOutcome_B hγ)).2, pairNorm_B, mul_one]

/-- **NO OTHER OUTCOME FOLLOWS.** -/
theorem prob_step_off {Ω : PairState 4} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ)
    (l : List (Participant × Direction × Fin 5)) (p : Participant) (x : Direction)
    (S' : Vtx) (hS' : ∀ t, step (walkEnd l) t ≠ S') :
    (Ω.sharedDescription γ hγ).prob (walkRecord vEmpty l ++ stepRecord p x S') = 0 := by
  rw [prob_eq, runFrom_append,
    runFrom_stepRecord_off hγ (walk_aux hγ l vEmpty Ω.B (hasOutcome_B hγ)).1 p x S' hS', pairNorm_zero]

end Walk

section Present

variable {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

theorem hasOutcome_comm (hγ : IsFrame J γ) {S : Vtx} {Z Z' : Matrix (Fin 4) (Fin 4) ℂ}
    (hZ : HasOutcome γ S Z) (hZ' : HasOutcome γ S Z') (s : Fin 5) :
    Z * Z'ᴴ * γ s = γ s * (Z * Z'ᴴ) := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℂ, ε = if s ∈ S.1 then -1 else 1 := ⟨_, rfl⟩
  have hεε : ε * ε = 1 := by
    rw [hε]
    split_ifs <;> norm_num
  have hεs : star ε = ε := by
    rw [hε]
    split_ifs <;> simp
  have h1 : γ s * Z = ε • (Z * (γ s)ᵀ) := by
    have e := hZ s
    unfold sharedSign at e
    rw [← hε] at e
    calc γ s * Z = γ s * Z * ((γ s)ᵀ * (γ s)ᵀ) := by rw [hγ.line_transpose_sq, Matrix.mul_one]
      _ = (γ s * Z * (γ s)ᵀ) * (γ s)ᵀ := by simp only [Matrix.mul_assoc]
      _ = ε • (Z * (γ s)ᵀ) := by rw [e, Matrix.smul_mul]
  have h1' : γ s * Z' = ε • (Z' * (γ s)ᵀ) := by
    have e := hZ' s
    unfold sharedSign at e
    rw [← hε] at e
    calc γ s * Z' = γ s * Z' * ((γ s)ᵀ * (γ s)ᵀ) := by rw [hγ.line_transpose_sq, Matrix.mul_one]
      _ = (γ s * Z' * (γ s)ᵀ) * (γ s)ᵀ := by simp only [Matrix.mul_assoc]
      _ = ε • (Z' * (γ s)ᵀ) := by rw [e, Matrix.smul_mul]
  have h2 : Z'ᴴ * γ s = ε • ((γ s)ᵀ * Z'ᴴ) := by
    have e := congrArg Matrix.conjTranspose h1'
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul] at e
    rw [hγ.line_herm, hεs, hγ.line_transpose_herm] at e
    exact e
  calc Z * Z'ᴴ * γ s = Z * (Z'ᴴ * γ s) := Matrix.mul_assoc _ _ _
    _ = ε • (Z * (γ s)ᵀ) * Z'ᴴ := by
        rw [h2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = γ s * Z * Z'ᴴ := by rw [← h1]
    _ = γ s * (Z * Z'ᴴ) := Matrix.mul_assoc _ _ _

open scoped ComplexOrder in
/-- Two states with the same joint outcome are proportional (the outcome is a line of states). -/
theorem hasOutcome_proportional (hγ : IsFrame J γ) {S : Vtx} {Z Z' : Matrix (Fin 4) (Fin 4) ℂ}
    (hZ : HasOutcome γ S Z) (hZ' : HasOutcome γ S Z') (h0 : Z' ≠ 0) : ∃ c : ℂ, Z = c • Z' := by
  have hA := hγ.eq_smul_one_of_commute (hasOutcome_comm hγ hZ hZ')
  have hC := hγ.eq_smul_one_of_commute (hasOutcome_comm hγ hZ' hZ')
  generalize (Z * Z'ᴴ).trace / 4 = d at hA
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (Z' * Z'ᴴ).trace / 4 := ⟨_, rfl⟩
  rw [← hc] at hC
  have hc0 : c ≠ 0 := by
    intro hc0
    apply h0
    have ht : (Z' * Z'ᴴ).trace = 0 := by
      rw [hc0] at hc
      have h4 : (Z' * Z'ᴴ).trace / 4 = 0 := hc.symm
      rcases div_eq_zero_iff.1 h4 with h5 | h5
      · exact h5
      · norm_num at h5
    exact Matrix.trace_mul_conjTranspose_self_eq_zero_iff.1 ht
  have hC' : Z'ᴴ * Z' = c • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    have h1 : Z' * (c⁻¹ • Z'ᴴ) = 1 := by
      rw [Matrix.mul_smul, hC, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    have h2 : (c⁻¹ • Z'ᴴ) * Z' = 1 := mul_eq_one_comm.1 h1
    rw [Matrix.smul_mul] at h2
    calc Z'ᴴ * Z' = c • (c⁻¹ • (Z'ᴴ * Z')) := by rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]
      _ = c • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by rw [h2]
  have key : c • Z = d • Z' := by
    calc c • Z = Z * (c • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by rw [Matrix.mul_smul, Matrix.mul_one]
      _ = Z * (Z'ᴴ * Z') := by rw [hC']
      _ = (Z * Z'ᴴ) * Z' := (Matrix.mul_assoc _ _ _).symm
      _ = d • Z' := by rw [hA, Matrix.smul_mul, Matrix.one_mul]
  refine ⟨d / c, ?_⟩
  calc Z = c⁻¹ • (c • Z) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
    _ = c⁻¹ • (d • Z') := by rw [key]
    _ = (d / c) • Z' := by rw [smul_smul, div_eq_inv_mul]

end Present

section PresentDesc

variable {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-- **THE PRESENT OUTCOME IS THE STATE.** Two records of steps that reach the same outcome
give every continuation proportional probabilities. -/
theorem prob_walkRecord_present {Ω : PairState 4} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ)
    (l l' : List (Participant × Direction × Fin 5)) (hll' : walkEnd l = walkEnd l')
    (w : List (Participant × SharedSetting × Bool)) :
    (Ω.sharedDescription γ hγ).prob (walkRecord vEmpty l ++ w) *
        (Ω.sharedDescription γ hγ).prob (walkRecord vEmpty l') =
      (Ω.sharedDescription γ hγ).prob (walkRecord vEmpty l' ++ w) *
        (Ω.sharedDescription γ hγ).prob (walkRecord vEmpty l) := by
  simp only [prob_eq, runFrom_append]
  have hZ : HasOutcome γ (walkEnd l) (runFrom γ Ω.B (walkRecord vEmpty l)) :=
    (walk_aux hγ l vEmpty Ω.B (hasOutcome_B hγ)).1
  have hZ' : HasOutcome γ (walkEnd l') (runFrom γ Ω.B (walkRecord vEmpty l')) :=
    (walk_aux hγ l' vEmpty Ω.B (hasOutcome_B hγ)).1
  rw [← hll'] at hZ'
  generalize runFrom γ Ω.B (walkRecord vEmpty l) = Z at hZ ⊢
  generalize runFrom γ Ω.B (walkRecord vEmpty l') = Z' at hZ' ⊢
  by_cases h0 : Z' = 0
  · rw [h0, runFrom_zero, pairNorm_zero]
    ring
  · obtain ⟨c, hc⟩ := hasOutcome_proportional hγ hZ hZ' h0
    rw [hc, runFrom_smul, pairNorm_smul, pairNorm_smul]
    ring

end PresentDesc

/-! ## The exchanges: A2 holds and the lines can be renamed -/

section Exchanges

variable {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

theorem sharedOp_transpose (p : Participant) (s : SharedSetting) (b : Bool) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    sharedOp γ (Equiv.swap Participant.first Participant.second p, s, b) Xᵀ = (sharedOp γ (p, s, b) X)ᵀ := by
  cases s with
  | apply x =>
    cases b with
    | false => rw [sharedOp_apply_false, sharedOp_apply_false, Matrix.transpose_zero]
    | true =>
      cases p with
      | first =>
        rw [Equiv.swap_apply_left, sharedOp_second_apply, sharedOp_first_apply, Matrix.transpose_mul]
      | second =>
        rw [Equiv.swap_apply_right, sharedOp_first_apply, sharedOp_second_apply, Matrix.transpose_mul,
          Matrix.transpose_transpose]
  | test s =>
    cases b with
    | false =>
      rw [sharedOp_test_false, sharedOp_test_false]
      unfold sharedSign
      simp only [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_assoc]
    | true =>
      rw [sharedOp_test_true, sharedOp_test_true]
      unfold sharedSign
      simp only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_assoc]

theorem runFrom_exchange (X : Matrix (Fin 4) (Fin 4) ℂ) (h : List (Participant × SharedSetting × Bool)) :
    runFrom γ Xᵀ (Description.exchange Participant.first Participant.second h) = (runFrom γ X h)ᵀ := by
  induction h generalizing X with
  | nil => rfl
  | cons a h ih =>
    obtain ⟨p, s, b⟩ := a
    show runFrom γ (sharedOp γ (Equiv.swap Participant.first Participant.second p, s, b) Xᵀ)
        (Description.exchange Participant.first Participant.second h) =
      (runFrom γ (sharedOp γ (p, s, b) X) h)ᵀ
    rw [sharedOp_transpose, ih]

theorem B_transpose {Ω : PairState 4} (hJ : IsPairing ((2 : ℂ) • Ω.B)) : Ω.Bᵀ = -Ω.B := by
  have h := hJ.antisymm
  rw [Matrix.transpose_smul, ← smul_neg] at h
  exact smul_two_cancel h

/-- The exchange of the two systems keeps the probability of every record. -/
theorem sharedDescription_exchangeInvariant {Ω : PairState 4} (hJ : IsPairing ((2 : ℂ) • Ω.B))
    (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) :
    (Ω.sharedDescription γ hγ).ExchangeInvariant Participant.first Participant.second := by
  intro h
  rw [prob_eq, prob_eq]
  have e : Ω.B = -(Ω.B)ᵀ := by rw [B_transpose hJ, neg_neg]
  conv_lhs => rw [e]
  rw [runFrom_neg, runFrom_exchange, pairNorm_neg, pairNorm_transpose]

/-- A2 holds for the description of what the two systems register in common. -/
theorem sharedDescription_A2 {Ω : PairState 4} (hJ : IsPairing ((2 : ℂ) • Ω.B))
    (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) : (Ω.sharedDescription γ hγ).A2 := by
  intro a b _ h
  have key : Description.exchange a b h = h ∨
      Description.exchange a b h = Description.exchange Participant.first Participant.second h := by
    cases a <;> cases b
    · left
      simp [Description.exchange]
    · right
      rfl
    · right
      unfold Description.exchange
      rw [Equiv.swap_comm]
    · left
      simp [Description.exchange]
  rcases key with h1 | h1
  · rw [h1]
  · rw [h1]
    exact sharedDescription_exchangeInvariant hJ hγ h

/-- The two systems are indistinguishable as detectors. -/
theorem sharedDescription_detectors {Ω : PairState 4} (hJ : IsPairing ((2 : ℂ) • Ω.B))
    (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) :
    (Ω.sharedDescription γ hγ).detectors.Indistinguishable Participant.first Participant.second := by
  intro l
  show (Ω.sharedDescription γ hγ).prob (Description.alone Participant.first l) =
    (Ω.sharedDescription γ hγ).prob (Description.alone Participant.second l)
  rw [← Description.exchange_alone Participant.first Participant.second l]
  exact (sharedDescription_exchangeInvariant hJ hγ _).symm

theorem IsFrame.perm {J : Matrix (Fin 4) (Fin 4) ℂ} (hγ : IsFrame J γ) (π : Equiv.Perm (Fin 5)) :
    IsFrame J (fun t => γ (π t)) where
  shared t := hγ.shared (π t)
  rel s t := by
    show γ (π s) * γ (π t) + γ (π t) * γ (π s) = if s = t then 2 else 0
    rw [hγ.rel (π s) (π t)]
    simp only [Equiv.apply_eq_iff_eq]

theorem lineSum_comp_symm (π : Equiv.Perm (Fin 5)) (x : Fin 5 → ℝ) :
    lineSum γ (x ∘ π.symm) = lineSum (fun t => γ (π t)) x := by
  unfold lineSum
  rw [← Equiv.sum_comp π (fun t => ((x ∘ π.symm) t : ℂ) • γ t)]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

theorem sharedOp_rename (π : Equiv.Perm (Fin 5)) (a : Participant × SharedSetting × Bool)
    (X : Matrix (Fin 4) (Fin 4) ℂ) :
    sharedOp γ (a.1, renameSetting π a.2.1, a.2.2) X = sharedOp (fun t => γ (π t)) a X := by
  obtain ⟨p, s, b⟩ := a
  cases s with
  | apply x =>
    cases b with
    | false =>
      show sharedOp γ (p, SharedSetting.apply (x.rename π), false) X =
        sharedOp (fun t => γ (π t)) (p, SharedSetting.apply x, false) X
      rw [sharedOp_apply_false, sharedOp_apply_false]
    | true =>
      cases p with
      | first =>
        show lineSum γ (x.1 ∘ π.symm) * X = lineSum (fun t => γ (π t)) x.1 * X
        rw [lineSum_comp_symm]
      | second =>
        show X * (lineSum γ (x.1 ∘ π.symm))ᵀ = X * (lineSum (fun t => γ (π t)) x.1)ᵀ
        rw [lineSum_comp_symm]
  | test s =>
    cases b with
    | false =>
      show sharedOp γ (p, SharedSetting.test (π s), false) X =
        sharedOp (fun t => γ (π t)) (p, SharedSetting.test s, false) X
      rw [sharedOp_test_false, sharedOp_test_false]
      rfl
    | true =>
      show sharedOp γ (p, SharedSetting.test (π s), true) X =
        sharedOp (fun t => γ (π t)) (p, SharedSetting.test s, true) X
      rw [sharedOp_test_true, sharedOp_test_true]
      rfl

theorem runFrom_rename (π : Equiv.Perm (Fin 5)) (X : Matrix (Fin 4) (Fin 4) ℂ)
    (h : List (Participant × SharedSetting × Bool)) :
    runFrom γ X (renameRecord π h) = runFrom (fun t => γ (π t)) X h := by
  induction h generalizing X with
  | nil => rfl
  | cons a h ih =>
    show runFrom γ (sharedOp γ (a.1, renameSetting π a.2.1, a.2.2) X) (renameRecord π h) =
      runFrom (fun t => γ (π t)) (sharedOp (fun t => γ (π t)) a X) h
    rw [sharedOp_rename, ih]

/-- Every renaming of the lines keeps every probability. -/
theorem prob_rename {Ω : PairState 4} (hJ : IsPairing ((2 : ℂ) • Ω.B)) (hγ : IsFrame ((2 : ℂ) • Ω.B) γ)
    (π : Equiv.Perm (Fin 5)) (h : List (Participant × SharedSetting × Bool)) :
    (Ω.sharedDescription γ hγ).prob (h.map fun a => (a.1, renameSetting π a.2.1, a.2.2)) =
      (Ω.sharedDescription γ hγ).prob h := by
  have e := sharedDescription_eq Ω Ω hJ hJ hγ (hγ.perm π)
  have h1 : (Ω.sharedDescription γ hγ).prob (h.map fun a => (a.1, renameSetting π a.2.1, a.2.2)) =
      (Ω.sharedDescription (fun t => γ (π t)) (hγ.perm π)).prob h := by
    rw [prob_eq, prob_eq]
    exact congrArg pairNorm (runFrom_rename π Ω.B h)
  rw [h1, ← e]

theorem renameSetting_symm (π : Equiv.Perm (Fin 5)) (s : SharedSetting) :
    renameSetting π.symm (renameSetting π s) = s := by
  cases s with
  | apply x =>
    show SharedSetting.apply ((x.rename π).rename π.symm) = SharedSetting.apply x
    congr 1
    apply Subtype.ext
    funext t
    show x.1 (π.symm (π.symm.symm t)) = x.1 t
    rw [Equiv.symm_symm, Equiv.symm_apply_apply]
  | test s =>
    show SharedSetting.test (π.symm (π s)) = SharedSetting.test s
    rw [Equiv.symm_apply_apply]

theorem renameSetting_symm' (π : Equiv.Perm (Fin 5)) (s : SharedSetting) :
    renameSetting π (renameSetting π.symm s) = s := by
  have h := renameSetting_symm π.symm s
  rwa [Equiv.symm_symm] at h

theorem renameRecord_symm (π : Equiv.Perm (Fin 5)) (h : List (Participant × SharedSetting × Bool)) :
    renameRecord π.symm (renameRecord π h) = h := by
  unfold renameRecord
  rw [List.map_map]
  conv_rhs => rw [← List.map_id h]
  refine List.map_congr_left fun a _ => ?_
  simp [renameSetting_symm]

theorem renameRecord_symm' (π : Equiv.Perm (Fin 5)) (h : List (Participant × SharedSetting × Bool)) :
    renameRecord π (renameRecord π.symm h) = h := by
  have e := renameRecord_symm π.symm h
  rwa [Equiv.symm_symm] at e

/-- The renaming of the lines as an exchange of the settings, in the sense of A2. -/
noncomputable def renameExchange {Ω : PairState 4} (hJ : IsPairing ((2 : ℂ) • Ω.B))
    (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (π : Equiv.Perm (Fin 5)) :
    (Ω.sharedDescription γ hγ).settings.Exchange where
  onThings :=
    { toFun := fun a => (a.1, renameSetting π a.2)
      invFun := fun a => (a.1, renameSetting π.symm a.2)
      left_inv := fun a => by simp only [renameSetting_symm, Prod.mk.eta]
      right_inv := fun a => by simp only [renameSetting_symm', Prod.mk.eta] }
  onContexts :=
    { toFun := fun c => (renameRecord π c.1, c.2.1, renameRecord π c.2.2)
      invFun := fun c => (renameRecord π.symm c.1, c.2.1, renameRecord π.symm c.2.2)
      left_inv := fun c => by
        simp only [renameRecord_symm, Prod.mk.eta]
        all_goals rfl
      right_inv := fun c => by
        simp only [renameRecord_symm', Prod.mk.eta]
        all_goals rfl }
  keeps := by
    rintro ⟨u, b, w⟩ ⟨p, s⟩
    show (Ω.sharedDescription γ hγ).prob (renameRecord π u ++ (p, renameSetting π s, b) :: renameRecord π w) =
      (Ω.sharedDescription γ hγ).prob (u ++ (p, s, b) :: w)
    have e : renameRecord π u ++ (p, renameSetting π s, b) :: renameRecord π w =
        (u ++ (p, s, b) :: w).map fun a => (a.1, renameSetting π a.2.1, a.2.2) := by
      simp [renameRecord]
    rw [e]
    exact prob_rename hJ hγ π _

theorem renameExchange_onThings {Ω : PairState 4} (hJ : IsPairing ((2 : ℂ) • Ω.B))
    (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (π : Equiv.Perm (Fin 5)) (a : Participant × SharedSetting) :
    (renameExchange hJ hγ π).onThings a = (a.1, renameSetting π a.2) := rfl

end Exchanges

/-! ## Directions that no renaming changes: equal weights -/

/-- A direction that the even renamings of the lines which fix every line of `R` and carry the set `M` to
itself leave unchanged up to a sign (the sign: the names of the two readings of its observable). -/
def Unchanged (M R : Finset (Fin 5)) (x : Fin 5 → ℝ) : Prop :=
  ∀ π : Equiv.Perm (Fin 5), Equiv.Perm.sign π = 1 → (∀ t ∈ R, π t = t) → (∀ t, π t ∈ M ↔ t ∈ M) →
    (x ∘ π = x ∨ x ∘ π = -x)

/-- `Unchanged` is a statement about the observable. -/
theorem comp_eq_iff_lineSum {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsFrame J γ) (π : Equiv.Perm (Fin 5)) (x : Fin 5 → ℝ) :
    (x ∘ π = x ∨ x ∘ π = -x) ↔
      (lineSum γ (x ∘ π) = lineSum γ x ∨ lineSum γ (x ∘ π) = -lineSum γ x) := by
  rw [← lineSum_neg]
  constructor
  · rintro (h | h)
    · left
      rw [h]
    · right
      rw [h]
  · rintro (h | h)
    · left
      exact lineSum_injective hγ h
    · right
      exact lineSum_injective hγ h

theorem units_neg_one_mul_self : ((-1 : ℤˣ) * -1) = 1 :=
  Int.units_mul_self (-1)

theorem units_neg_one_ne_one : (-1 : ℤˣ) ≠ 1 := by
  decide

theorem swap_mem_iff {M : Finset (Fin 5)} {a b : Fin 5} (hab : a ∈ M ↔ b ∈ M) (t : Fin 5) :
    Equiv.swap a b t ∈ M ↔ t ∈ M := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1]
    exact hab.symm
  · rw [h2]
    exact hab
  · exact Iff.rfl

/-- For one recorded line at most, an even renaming fixing it and keeping the open lines carries any open
line to any other. -/
theorem exists_even_perm (M R : Finset (Fin 5)) (hR : R.card ≤ 1) (hMR : Disjoint M R) {s s' : Fin 5}
    (hs : s ∈ M) (hs' : s' ∈ M) (hss : s ≠ s') :
    ∃ π : Equiv.Perm (Fin 5), Equiv.Perm.sign π = 1 ∧ (∀ t ∈ R, π t = t) ∧
      (∀ t, π t ∈ M ↔ t ∈ M) ∧ π s = s' := by
  have hnR : ∀ t ∈ M, t ∉ R := fun t ht htR => Finset.disjoint_left.1 hMR ht htR
  by_cases hc : ∃ c ∈ M, c ≠ s ∧ c ≠ s'
  · obtain ⟨c, hcM, hcs, hcs'⟩ := hc
    refine ⟨Equiv.swap s s' * Equiv.swap s' c, ?_, ?_, ?_, ?_⟩
    · rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hss, Equiv.Perm.sign_swap (Ne.symm hcs')]
      exact units_neg_one_mul_self
    · intro t ht
      have h1 : t ≠ s := fun h => hnR s hs (h ▸ ht)
      have h2 : t ≠ s' := fun h => hnR s' hs' (h ▸ ht)
      have h3 : t ≠ c := fun h => hnR c hcM (h ▸ ht)
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h2 h3, Equiv.swap_apply_of_ne_of_ne h1 h2]
    · intro t
      rw [Equiv.Perm.mul_apply, swap_mem_iff (iff_of_true hs hs'), swap_mem_iff (iff_of_true hs' hcM)]
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hss (Ne.symm hcs), Equiv.swap_apply_left]
  · have hc' : ∀ c ∈ M, c ≠ s → c = s' := fun c hcM hcs => by
      by_contra hcs'
      exact hc ⟨c, hcM, hcs, hcs'⟩
    have hsub : M ⊆ {s, s'} := by
      intro c hcM
      by_cases hcs : c = s
      · rw [hcs]
        exact Finset.mem_insert_self _ _
      · rw [hc' c hcM hcs]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hcardM : M.card ≤ 2 := by
      have h1 := Finset.card_le_card hsub
      have h2 : ({s, s'} : Finset (Fin 5)).card ≤ 2 := Finset.card_le_two
      omega
    have hA : 1 < (Mᶜ \ R).card := by
      have h1 : Mᶜ.card = 5 - M.card := by
        rw [Finset.card_compl, Fintype.card_fin]
      have h2 : Mᶜ.card - R.card ≤ (Mᶜ \ R).card := Finset.le_card_sdiff _ _
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hA
    rw [Finset.mem_sdiff, Finset.mem_compl] at ha hb
    have has : a ≠ s := fun h => ha.1 (h ▸ hs)
    have hbs : b ≠ s := fun h => hb.1 (h ▸ hs)
    refine ⟨Equiv.swap s s' * Equiv.swap a b, ?_, ?_, ?_, ?_⟩
    · rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hss, Equiv.Perm.sign_swap hab]
      exact units_neg_one_mul_self
    · intro t ht
      have h1 : t ≠ s := fun h => hnR s hs (h ▸ ht)
      have h2 : t ≠ s' := fun h => hnR s' hs' (h ▸ ht)
      have h3 : t ≠ a := fun h => ha.2 (h ▸ ht)
      have h4 : t ≠ b := fun h => hb.2 (h ▸ ht)
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_of_ne_of_ne h1 h2]
    · intro t
      rw [Equiv.Perm.mul_apply, swap_mem_iff (iff_of_true hs hs'), swap_mem_iff (iff_of_false ha.1 hb.1)]
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm has) (Ne.symm hbs),
        Equiv.swap_apply_left]

/-- **EQUAL WEIGHTS.** -/
theorem unchanged_sq (M R : Finset (Fin 5)) (hR : R.card ≤ 1) (hMR : Disjoint M R) (x : Fin 5 → ℝ)
    (hx : Unchanged M R x) : ∀ s ∈ M, ∀ s' ∈ M, x s ^ 2 = x s' ^ 2 := by
  intro s hs s' hs'
  by_cases hss : s = s'
  · rw [hss]
  obtain ⟨π, hsign, hfix, hM, hπ⟩ := exists_even_perm M R hR hMR hs hs' hss
  rcases hx π hsign hfix hM with h | h
  · have e := congrFun h s
    simp only [Function.comp_apply, hπ] at e
    rw [e]
  · have e := congrFun h s
    simp only [Function.comp_apply, hπ, Pi.neg_apply] at e
    rw [e, neg_sq]

/-- With nothing recorded every line has the weight `1/5`. -/
theorem unchanged_univ_sq (x : Direction) (hx : Unchanged Finset.univ ∅ x.1) (t : Fin 5) :
    x.1 t ^ 2 = 1 / 5 := by
  have h := unchanged_sq Finset.univ ∅ (by simp) (Finset.disjoint_empty_right _) x.1 hx
  have hall : ∀ s, x.1 s ^ 2 = x.1 t ^ 2 := fun s => h s (Finset.mem_univ s) t (Finset.mem_univ t)
  have hsum : ∑ s, x.1 s ^ 2 = 1 := x.2
  rw [Fin.sum_univ_five, hall 0, hall 1, hall 2, hall 3, hall 4] at hsum
  linarith

theorem third_fourth : ∀ i j : Fin 5, i ≠ j →
    ∃ k m : Fin 5, k ≠ i ∧ k ≠ j ∧ m ≠ i ∧ m ≠ j ∧ m ≠ k := by
  decide

theorem uniformDir_val (t : Fin 5) : uniformDir.1 t = (Real.sqrt 5)⁻¹ := rfl

/-- With nothing recorded the unchanged directions are the uniform direction and its
negative. -/
theorem unchanged_univ_iff (x : Direction) :
    Unchanged Finset.univ ∅ x.1 ↔ x = uniformDir ∨ x = uniformDir.neg := by
  constructor
  · intro hx
    have hsq := unchanged_univ_sq x hx
    have heq : ∀ i j, x.1 i = x.1 j := by
      intro i j
      by_cases hij : i = j
      · rw [hij]
      obtain ⟨k, m, hki, hkj, hmi, hmj, hmk⟩ := third_fourth i j hij
      have hsign : Equiv.Perm.sign (Equiv.swap i j * Equiv.swap j k) = 1 := by
        rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij, Equiv.Perm.sign_swap (Ne.symm hkj)]
        exact units_neg_one_mul_self
      rcases hx _ hsign (by simp) (by simp) with h | h
      · have e := congrFun h i
        simp only [Function.comp_apply, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne hij (Ne.symm hki), Equiv.swap_apply_left] at e
        exact e.symm
      · exfalso
        have e := congrFun h m
        simp only [Function.comp_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hmj hmk,
          Equiv.swap_apply_of_ne_of_ne hmi hmj, Pi.neg_apply] at e
        have h0 : x.1 m = 0 := by linarith
        have h5 := hsq m
        rw [h0] at h5
        norm_num at h5
    have hc : x.1 0 ^ 2 = ((Real.sqrt 5)⁻¹) ^ 2 := by
      rw [hsq 0, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), one_div]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hc with h | h
    · left
      apply Subtype.ext
      funext t
      rw [heq t 0, h]
      rfl
    · right
      apply Subtype.ext
      funext t
      rw [heq t 0, h]
      rfl
  · rintro (rfl | rfl)
    · intro π _ _ _
      left
      rfl
    · intro π _ _ _
      left
      rfl

/-- With the line `t` recorded each other line has `(1 - x_t²)/4`. -/
theorem unchanged_one_sq (t : Fin 5) (x : Direction) (hx : Unchanged (Finset.univ.erase t) {t} x.1)
    (s : Fin 5) (hs : s ≠ t) : 4 * x.1 s ^ 2 = 1 - x.1 t ^ 2 := by
  have h := unchanged_sq (Finset.univ.erase t) {t} (by simp) (by simp) x.1 hx
  have hall : ∀ u ∈ Finset.univ.erase t, x.1 u ^ 2 = x.1 s ^ 2 :=
    fun u hu => h u hu s (Finset.mem_erase.2 ⟨hs, Finset.mem_univ s⟩)
  have hsum : x.1 t ^ 2 + ∑ u ∈ Finset.univ.erase t, x.1 u ^ 2 = ∑ u, x.1 u ^ 2 :=
    Finset.add_sum_erase Finset.univ (fun u => x.1 u ^ 2) (Finset.mem_univ t)
  rw [x.2, Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ t),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  norm_num at hsum
  linarith

/-- **In general.** When `x` vanishes outside `M ∪ R`, the open lines share what the recorded
lines leave. -/
theorem unchanged_card_sq (M R : Finset (Fin 5)) (hR : R.card ≤ 1) (hMR : Disjoint M R) (x : Direction)
    (hx : Unchanged M R x.1) (hvan : ∀ t, t ∉ M → t ∉ R → x.1 t = 0) (s : Fin 5) (hs : s ∈ M) :
    (M.card : ℝ) * x.1 s ^ 2 = 1 - ∑ t ∈ R, x.1 t ^ 2 := by
  have h := unchanged_sq M R hR hMR x.1 hx
  have hM : ∑ t ∈ M, x.1 t ^ 2 = (M.card : ℝ) * x.1 s ^ 2 := by
    rw [Finset.sum_congr rfl (fun t ht => h t ht s hs), Finset.sum_const, nsmul_eq_mul]
  have hall : ∑ t ∈ M ∪ R, x.1 t ^ 2 = ∑ t, x.1 t ^ 2 := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro t _ ht
    rw [Finset.mem_union, not_or] at ht
    rw [hvan t ht.1 ht.2]
    ring
  rw [x.2, Finset.sum_union hMR, hM] at hall
  linarith

/-- **What fails with two lines recorded and two open.** With the lines `2, 3` recorded and
`0, 1` open the only even renaming that fixes the recorded lines and keeps the open ones is the identity:
every direction is unchanged. -/
theorem unchanged_two_recorded (x : Fin 5 → ℝ) : Unchanged {0, 1} {2, 3} x := by
  intro π hsign hfix hM
  have hall : ∀ t : Fin 5, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by decide
  have m2 : (2 : Fin 5) ∈ ({2, 3} : Finset (Fin 5)) := by simp
  have m3 : (3 : Fin 5) ∈ ({2, 3} : Finset (Fin 5)) := by simp
  have m0 : (0 : Fin 5) ∈ ({0, 1} : Finset (Fin 5)) := by simp
  have m1 : (1 : Fin 5) ∈ ({0, 1} : Finset (Fin 5)) := by simp
  have n4 : (4 : Fin 5) ∉ ({0, 1} : Finset (Fin 5)) := by decide
  have h2 : π 2 = 2 := hfix 2 m2
  have h3 : π 3 = 3 := hfix 3 m3
  have h0 : π 0 = 0 ∨ π 0 = 1 := by
    have h := (hM 0).2 m0
    simpa using h
  have h1 : π 1 = 0 ∨ π 1 = 1 := by
    have h := (hM 1).2 m1
    simpa using h
  have h4 : π 4 = 4 := by
    have hn : π 4 ∉ ({0, 1} : Finset (Fin 5)) := fun h => n4 ((hM 4).1 h)
    have hn2 : π 4 ≠ 2 := fun h => absurd (π.injective (h.trans h2.symm)) (by decide)
    have hn3 : π 4 ≠ 3 := fun h => absurd (π.injective (h.trans h3.symm)) (by decide)
    rcases hall (π 4) with h | h | h | h | h
    · exact (hn (by rw [h]; exact m0)).elim
    · exact (hn (by rw [h]; exact m1)).elim
    · exact absurd h hn2
    · exact absurd h hn3
    · exact h
  rcases h0 with h0 | h0
  · have h1' : π 1 = 1 := by
      rcases h1 with h1 | h1
      · exact absurd (π.injective (h1.trans h0.symm)) (by decide)
      · exact h1
    left
    funext t
    rcases hall t with rfl | rfl | rfl | rfl | rfl
    · rw [Function.comp_apply, h0]
    · rw [Function.comp_apply, h1']
    · rw [Function.comp_apply, h2]
    · rw [Function.comp_apply, h3]
    · rw [Function.comp_apply, h4]
  · exfalso
    have h1' : π 1 = 0 := by
      rcases h1 with h1 | h1
      · exact h1
      · exact absurd (π.injective (h1.trans h0.symm)) (by decide)
    have hπ : π = Equiv.swap 0 1 := by
      apply Equiv.ext
      intro t
      rcases hall t with rfl | rfl | rfl | rfl | rfl
      · rw [h0, Equiv.swap_apply_left]
      · rw [h1', Equiv.swap_apply_right]
      · rw [h2, Equiv.swap_apply_of_ne_of_ne (show (2 : Fin 5) ≠ 0 by decide)
          (show (2 : Fin 5) ≠ 1 by decide)]
      · rw [h3, Equiv.swap_apply_of_ne_of_ne (show (3 : Fin 5) ≠ 0 by decide)
          (show (3 : Fin 5) ≠ 1 by decide)]
      · rw [h4, Equiv.swap_apply_of_ne_of_ne (show (4 : Fin 5) ≠ 0 by decide)
          (show (4 : Fin 5) ≠ 1 by decide)]
    rw [hπ, Equiv.Perm.sign_swap (show (0 : Fin 5) ≠ 1 by decide)] at hsign
    exact units_neg_one_ne_one hsign

/-- **The example.** With two lines recorded and two open the weights of the open lines are
not forced: `x = (3/5, 4/5, 0, 0, 0)` is unchanged, vanishes outside the four lines, and has unequal
squares on the open lines. -/
theorem two_recorded_counterexample :
    ∃ x : Direction, Unchanged {0, 1} {2, 3} x.1 ∧
      (∀ t, t ∉ ({0, 1} : Finset (Fin 5)) → t ∉ ({2, 3} : Finset (Fin 5)) → x.1 t = 0) ∧
      x.1 0 ^ 2 ≠ x.1 1 ^ 2 := by
  refine ⟨⟨![3 / 5, 4 / 5, 0, 0, 0], ?_⟩, unchanged_two_recorded _, ?_, ?_⟩
  · norm_num [Fin.sum_univ_five]
  · intro t ht0 ht1
    have hall : ∀ t : Fin 5, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by decide
    rcases hall t with rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp) ht0
    · exact absurd (by simp) ht0
    · exact absurd (by simp) ht1
    · exact absurd (by simp) ht1
    · rfl
  · show (3 / 5 : ℝ) ^ 2 ≠ (4 / 5 : ℝ) ^ 2
    norm_num

/-! ## The walk -/

section WalkLaw

variable {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-- **THE NEXT ARRIVAL, GIVEN A CHANGE OF LINE, IS `B/4`.** -/
theorem next_arrival {Ω : PairState 4} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ)
    (l : List (Participant × Direction × Fin 5)) (_hl : l ≠ []) (t : Fin 5)
    (_hlast : (linesOf l).getLast? = some t)
    (h0 : (Ω.sharedDescription γ hγ).prob (walkRecord vEmpty l) ≠ 0) (x : Direction)
    (hx : Unchanged (Finset.univ.erase t) {t} x.1) (hxt : x.1 t ^ 2 ≠ 1) (p : Participant) (b : Flag) :
    (if b.1 = step (walkEnd l) b.2 ∧ b.2 ≠ t then
        (Ω.sharedDescription γ hγ).prob (walkRecord vEmpty (l ++ [(p, x, b.2)])) else 0) /
      (∑ s ∈ Finset.univ.erase t, (Ω.sharedDescription γ hγ).prob (walkRecord vEmpty (l ++ [(p, x, s)]))) =
    (B b (walkEnd l, t) : ℝ) / 4 := by
  have hP : ∀ s, (Ω.sharedDescription γ hγ).prob (walkRecord vEmpty (l ++ [(p, x, s)])) =
      (Ω.sharedDescription γ hγ).prob (walkRecord vEmpty l) * x.1 s ^ 2 := by
    intro s
    rw [prob_walkRecord hγ, prob_walkRecord hγ]
    simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
  have hden : (∑ s ∈ Finset.univ.erase t,
      (Ω.sharedDescription γ hγ).prob (walkRecord vEmpty (l ++ [(p, x, s)]))) =
      (Ω.sharedDescription γ hγ).prob (walkRecord vEmpty l) * (1 - x.1 t ^ 2) := by
    rw [Finset.sum_congr rfl (fun s _ => hP s), ← Finset.mul_sum]
    congr 1
    have hsum : x.1 t ^ 2 + ∑ u ∈ Finset.univ.erase t, x.1 u ^ 2 = ∑ u, x.1 u ^ 2 :=
      Finset.add_sum_erase Finset.univ (fun u => x.1 u ^ 2) (Finset.mem_univ t)
    rw [x.2] at hsum
    linarith
  have hiff : (b.2 ≠ t ∧ b.1.1 = symmDiff (walkEnd l).1 (Problem.Graph.g b.2)) ↔
      (b.1 = step (walkEnd l) b.2 ∧ b.2 ≠ t) :=
    ⟨fun h => ⟨Subtype.ext h.2, h.1⟩, fun h => ⟨h.2, congrArg Subtype.val h.1⟩⟩
  have hB : (B b (walkEnd l, t) : ℝ) = if b.1 = step (walkEnd l) b.2 ∧ b.2 ≠ t then 1 else 0 := by
    show ((if b.2 ≠ t ∧ b.1.1 = symmDiff (walkEnd l).1 (Problem.Graph.g b.2) then 1 else 0 : ℕ) : ℝ) = _
    by_cases hc : b.1 = step (walkEnd l) b.2 ∧ b.2 ≠ t
    · rw [if_pos (hiff.2 hc), if_pos hc]
      norm_num
    · rw [if_neg (fun h => hc (hiff.1 h)), if_neg hc]
      norm_num
  rw [hden, hB]
  by_cases hc : b.1 = step (walkEnd l) b.2 ∧ b.2 ≠ t
  · rw [if_pos hc, if_pos hc, hP]
    have h4 := unchanged_one_sq t x hx b.2 hc.2
    have h1 : 1 - x.1 t ^ 2 ≠ 0 := fun h => hxt (by linarith)
    have hs0 : x.1 b.2 ^ 2 ≠ 0 := fun h => h1 (by rw [← h4, h]; ring)
    rw [← h4, div_eq_iff (mul_ne_zero h0 (mul_ne_zero (by norm_num) hs0))]
    ring
  · rw [if_neg hc, if_neg hc, zero_div]
    norm_num

/-- A rule of steps: the first step with the direction `x₀`, each later step `j` with the direction
`rule j t'`, `t'` the line of the step before. -/
def ruleSteps (x₀ : Direction) (rule : ℕ → Fin 5 → Direction) (who : ℕ → Participant) :
    ℕ → Option (Fin 5) → List (Fin 5) → List (Participant × Direction × Fin 5)
  | _, _, [] => []
  | j, none, t :: w => (who j, x₀, t) :: ruleSteps x₀ rule who (j + 1) (some t) w
  | j, some t', t :: w => (who j, rule j t', t) :: ruleSteps x₀ rule who (j + 1) (some t) w

theorem ruleSteps_weight (x₀ : Direction) (rule : ℕ → Fin 5 → Direction) (who : ℕ → Participant)
    (hrule : ∀ j t, Unchanged (Finset.univ.erase t) {t} (rule j t).1) (r : ℕ → ℝ)
    (hr : ∀ j t, (rule j t).1 t ^ 2 = r j) (w : List (Fin 5)) :
    ∀ (j : ℕ) (t' : Fin 5), RepeatedReturns.NoRepeat (t' :: w) →
      ((ruleSteps x₀ rule who j (some t') w).map fun a => (a.2.1.1 a.2.2) ^ 2).prod =
        ∏ i ∈ Finset.range w.length, (1 - r (j + i)) / 4 := by
  induction w with
  | nil =>
    intro j t' _
    simp [ruleSteps]
  | cons t w ih =>
    intro j t' hnr
    have hnr' : t' ≠ t ∧ RepeatedReturns.NoRepeat (t :: w) := hnr
    have e : ruleSteps x₀ rule who j (some t') (t :: w) =
        (who j, rule j t', t) :: ruleSteps x₀ rule who (j + 1) (some t) w := rfl
    have h4 := unchanged_one_sq t' (rule j t') (hrule j t') t (Ne.symm hnr'.1)
    rw [hr j t'] at h4
    rw [e, List.map_cons, List.prod_cons, ih (j + 1) t hnr'.2, List.length_cons, Finset.prod_range_succ']
    show (rule j t').1 t ^ 2 * ∏ i ∈ Finset.range w.length, (1 - r (j + 1 + i)) / 4 =
      (∏ i ∈ Finset.range w.length, (1 - r (j + (i + 1))) / 4) * ((1 - r (j + 0)) / 4)
    have e2 : ∀ i : ℕ, j + 1 + i = j + (i + 1) := fun i => by ring
    simp only [e2, add_zero]
    rw [mul_comm]
    congr 1
    linarith

/-- **THE WORDS.** For every rule that singles out no line, a word without a line twice at
once has the probability `(1/5) ∏ (1 - r_j)/4`. -/
theorem prob_ruleSteps {Ω : PairState 4} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (x₀ : Direction)
    (rule : ℕ → Fin 5 → Direction) (who : ℕ → Participant) (hx₀ : Unchanged Finset.univ ∅ x₀.1)
    (hrule : ∀ j t, Unchanged (Finset.univ.erase t) {t} (rule j t).1) (r : ℕ → ℝ)
    (hr : ∀ j t, (rule j t).1 t ^ 2 = r j) (w : List (Fin 5)) (hw : w ≠ [])
    (hnr : RepeatedReturns.NoRepeat w) :
    (Ω.sharedDescription γ hγ).prob (walkRecord vEmpty (ruleSteps x₀ rule who 0 none w)) =
      1 / 5 * ∏ j ∈ Finset.range (w.length - 1), (1 - r (j + 1)) / 4 := by
  obtain ⟨t, v, rfl⟩ := List.exists_cons_of_ne_nil hw
  rw [prob_walkRecord hγ]
  have e : ruleSteps x₀ rule who 0 none (t :: v) = (who 0, x₀, t) :: ruleSteps x₀ rule who 1 (some t) v :=
    rfl
  rw [e, List.map_cons, List.prod_cons, ruleSteps_weight x₀ rule who hrule r hr v 1 t hnr]
  show x₀.1 t ^ 2 * ∏ i ∈ Finset.range v.length, (1 - r (1 + i)) / 4 =
    1 / 5 * ∏ j ∈ Finset.range (v.length + 1 - 1), (1 - r (j + 1)) / 4
  rw [unchanged_univ_sq x₀ hx₀ t, Nat.add_sub_cancel]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [add_comm 1 i]

open Classical in
theorem count_noRepeat_cons (t : Fin 5) (m : ℕ) :
    (∑ v ∈ RepeatedReturns.words m, if RepeatedReturns.NoRepeat (t :: v) then (1 : ℕ) else 0) = 4 ^ m := by
  induction m generalizing t with
  | zero =>
    rw [show RepeatedReturns.words 0 = {[]} from rfl, Finset.sum_singleton,
      if_pos (show RepeatedReturns.NoRepeat [t] from trivial)]
    all_goals rfl
  | succ m ih =>
    rw [RepeatedReturns.sum_words_succ]
    have e : ∀ s : Fin 5, (∑ v ∈ RepeatedReturns.words m,
        if RepeatedReturns.NoRepeat (t :: s :: v) then (1 : ℕ) else 0) = if t = s then 0 else 4 ^ m := by
      intro s
      by_cases hts : t = s
      · rw [if_pos hts]
        refine Finset.sum_eq_zero fun v _ => if_neg fun h => ?_
        have h' : t ≠ s ∧ RepeatedReturns.NoRepeat (s :: v) := h
        exact h'.1 hts
      · rw [if_neg hts, ← ih s]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hiff : RepeatedReturns.NoRepeat (t :: s :: v) ↔ RepeatedReturns.NoRepeat (s :: v) :=
          ⟨fun h => (show t ≠ s ∧ RepeatedReturns.NoRepeat (s :: v) from h).2, fun h => ⟨hts, h⟩⟩
        by_cases hv : RepeatedReturns.NoRepeat (s :: v)
        · rw [if_pos (hiff.2 hv), if_pos hv]
        · rw [if_neg (fun h => hv (hiff.1 h)), if_neg hv]
    have e3 : ∀ s ∈ Finset.univ.erase t, (if t = s then 0 else 4 ^ m) = 4 ^ m :=
      fun s hs => if_neg (Ne.symm (Finset.ne_of_mem_erase hs))
    rw [Finset.sum_congr rfl fun s _ => e s, ← Finset.add_sum_erase _ _ (Finset.mem_univ t), if_pos rfl,
      zero_add, Finset.sum_congr rfl e3, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ t),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, pow_succ, mul_comm]

open Classical in
/-- There are `5 · 4^m` words of `m + 1` lines without a line twice at once. -/
theorem card_noRepeat_words (m : ℕ) :
    ((RepeatedReturns.words (m + 1)).filter fun v => RepeatedReturns.NoRepeat v).card = 5 * 4 ^ m := by
  simp only [Finset.card_filter, RepeatedReturns.sum_words_succ, count_noRepeat_cons, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

open Classical in
/-- **GIVEN THAT EVERY STEP CHANGED THE LINE**, a word has the probability of the walk. -/
theorem prob_ruleSteps_given_changes {Ω : PairState 4} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ)
    (x₀ : Direction) (rule : ℕ → Fin 5 → Direction) (who : ℕ → Participant)
    (hx₀ : Unchanged Finset.univ ∅ x₀.1) (hrule : ∀ j t, Unchanged (Finset.univ.erase t) {t} (rule j t).1)
    (r : ℕ → ℝ) (hr : ∀ j t, (rule j t).1 t ^ 2 = r j) (hr1 : ∀ j, r j ≠ 1) (w : List (Fin 5))
    (hw : w ≠ []) (hnr : RepeatedReturns.NoRepeat w) :
    (Ω.sharedDescription γ hγ).prob (walkRecord vEmpty (ruleSteps x₀ rule who 0 none w)) /
        (∑ v ∈ (RepeatedReturns.words w.length).filter (fun v => RepeatedReturns.NoRepeat v),
          (Ω.sharedDescription γ hγ).prob (walkRecord vEmpty (ruleSteps x₀ rule who 0 none v))) =
      (Recurrence.wordProb w : ℝ) := by
  obtain ⟨m, hm⟩ : ∃ m, w.length = m + 1 := by
    obtain ⟨t, v, rfl⟩ := List.exists_cons_of_ne_nil hw
    exact ⟨v.length, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / 5 * ∏ j ∈ Finset.range m, (1 - r (j + 1)) / 4 := ⟨_, rfl⟩
  have hval : ∀ v : List (Fin 5), v.length = m + 1 → RepeatedReturns.NoRepeat v →
      (Ω.sharedDescription γ hγ).prob (walkRecord vEmpty (ruleSteps x₀ rule who 0 none v)) = c := by
    intro v hv hnv
    have hv0 : v ≠ [] := by
      intro h
      rw [h] at hv
      simp at hv
    rw [prob_ruleSteps hγ x₀ rule who hx₀ hrule r hr v hv0 hnv, hv, Nat.add_sub_cancel, hc]
  have hc0 : c ≠ 0 := by
    rw [hc]
    refine mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.2 fun j _ => ?_)
    exact div_ne_zero (sub_ne_zero.2 (Ne.symm (hr1 (j + 1)))) (by norm_num)
  have hval' : ∀ v ∈ (RepeatedReturns.words (m + 1)).filter (fun v => RepeatedReturns.NoRepeat v),
      (Ω.sharedDescription γ hγ).prob (walkRecord vEmpty (ruleSteps x₀ rule who 0 none v)) = c := by
    intro v hv
    rw [Finset.mem_filter] at hv
    exact hval v (RepeatedReturns.mem_words.1 hv.1) hv.2
  have hden : (∑ v ∈ (RepeatedReturns.words w.length).filter (fun v => RepeatedReturns.NoRepeat v),
      (Ω.sharedDescription γ hγ).prob (walkRecord vEmpty (ruleSteps x₀ rule who 0 none v))) =
      ((5 * 4 ^ m : ℕ) : ℝ) * c := by
    rw [hm, Finset.sum_congr rfl hval', Finset.sum_const, card_noRepeat_words, nsmul_eq_mul]
  rw [hden, hval w hm hnr, Recurrence.wordProb_eq w hw hnr, hm]
  push_cast
  have h4 : (4 : ℝ) ^ m * (1 / 4) ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  have h5 : (5 : ℝ) * 4 ^ m ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))
  rw [div_eq_iff (mul_ne_zero h5 hc0)]
  calc c = c * ((4 : ℝ) ^ m * (1 / 4) ^ m) := by rw [h4, mul_one]
    _ = 4 / 5 * (1 / 4) ^ (m + 1) * (5 * 4 ^ m * c) := by ring

/-- The uniform direction at every step singles out no line, with the weight `1/5`
of a repetition. -/
theorem uniform_rule :
    Unchanged Finset.univ ∅ uniformDir.1 ∧
      (∀ (_ : ℕ) (t : Fin 5), Unchanged (Finset.univ.erase t) {t} uniformDir.1) ∧
      (∀ (_ : ℕ) (t : Fin 5), uniformDir.1 t ^ 2 = 1 / 5) := by
  refine ⟨fun _ _ _ _ => Or.inl rfl, fun _ _ _ _ _ _ => Or.inl rfl, fun _ t => ?_⟩
  rw [uniformDir_val, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), one_div]

theorem reflect_lineDir (t s : Fin 5) :
    (uniformDir.reflect (lineDir t)).1 s = 2 / 5 - if s = t then 1 else 0 := by
  have h1 : ∑ u, uniformDir.1 u * (lineDir t).1 u = (Real.sqrt 5)⁻¹ := by
    rw [Finset.sum_eq_single t]
    · show (Real.sqrt 5)⁻¹ * (Pi.single t 1 : Fin 5 → ℝ) t = _
      rw [Pi.single_eq_same, mul_one]
    · intro u _ hu
      show (Real.sqrt 5)⁻¹ * (Pi.single t 1 : Fin 5 → ℝ) u = 0
      rw [Pi.single_eq_of_ne hu, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ t) h
  have h2 : (Real.sqrt 5)⁻¹ * (Real.sqrt 5)⁻¹ = 1 / 5 := by
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), one_div]
  show 2 * (∑ u, uniformDir.1 u * (lineDir t).1 u) * uniformDir.1 s - (lineDir t).1 s = _
  rw [h1, uniformDir_val, mul_assoc, h2]
  show 2 * (1 / 5) - (Pi.single t 1 : Fin 5 → ℝ) s = _
  rw [Pi.single_apply]
  ring

/-- The recorded line reflected in the uniform direction has the coefficients
`2/5 - [s = t]`; it singles out no line, with the weight `9/25` of a repetition and `4/25` on each other
line. -/
theorem reflected_rule (t : Fin 5) :
    (∀ s, (uniformDir.reflect (lineDir t)).1 s = 2 / 5 - if s = t then 1 else 0) ∧
      Unchanged (Finset.univ.erase t) {t} (uniformDir.reflect (lineDir t)).1 ∧
      (uniformDir.reflect (lineDir t)).1 t ^ 2 = 9 / 25 ∧
      ∀ s, s ≠ t → (uniformDir.reflect (lineDir t)).1 s ^ 2 = 4 / 25 := by
  refine ⟨reflect_lineDir t, ?_, ?_, ?_⟩
  · intro π _ hfix _
    left
    funext s
    rw [Function.comp_apply, reflect_lineDir, reflect_lineDir]
    have hπt : π t = t := hfix t (Finset.mem_singleton_self t)
    have hiff : π s = t ↔ s = t := ⟨fun h => π.injective (h.trans hπt.symm), fun h => by rw [h]; exact hπt⟩
    by_cases hs : s = t
    · rw [if_pos (hiff.2 hs), if_pos hs]
    · rw [if_neg (fun h => hs (hiff.1 h)), if_neg hs]
  · rw [reflect_lineDir, if_pos rfl]
    norm_num
  · intro s hs
    rw [reflect_lineDir, if_neg hs]
    norm_num

end WalkLaw

section Reflect

variable {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

theorem lineSum_anticomm (hγ : IsFrame J γ) (x y : Fin 5 → ℝ) :
    lineSum γ x * lineSum γ y + lineSum γ y * lineSum γ x =
      (2 * ∑ t, x t * y t) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h1 := lineSum_mul_self hγ (x + y)
  have h2 := lineSum_mul_self hγ x
  have h3 := lineSum_mul_self hγ y
  rw [lineSum_add] at h1
  have e : (∑ t, (x + y) t ^ 2) = ∑ t, x t ^ 2 + 2 * ∑ t, x t * y t + ∑ t, y t ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Pi.add_apply]
    ring
  have e2 : (lineSum γ x + lineSum γ y) * (lineSum γ x + lineSum γ y) =
      lineSum γ x * lineSum γ x + (lineSum γ x * lineSum γ y + lineSum γ y * lineSum γ x) +
        lineSum γ y * lineSum γ y := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    abel
  rw [e, add_smul, add_smul, e2, h2, h3] at h1
  exact add_left_cancel (add_right_cancel h1)

/-- **WHAT THE REFLECTED LINE IS.** -/
theorem lineSum_reflect (hγ : IsFrame J γ) (u x : Direction) :
    lineSum γ (u.reflect x).1 = lineSum γ u.1 * lineSum γ x.1 * lineSum γ u.1 := by
  rw [Direction.reflect_val, lineSum_sub, lineSum_smul]
  have hac := lineSum_anticomm hγ u.1 x.1
  have hu := lineSum_sq hγ u
  have e : lineSum γ u.1 * lineSum γ x.1 =
      (2 * ∑ t, u.1 t * x.1 t) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - lineSum γ x.1 * lineSum γ u.1 := by
    rw [← hac]
    abel
  rw [e, Matrix.sub_mul, smul_mul_assoc, Matrix.one_mul, Matrix.mul_assoc, hu, Matrix.mul_one,
    ofReal_smul_matrix]

/-- When both systems apply the direction `u` to the pair after the line `x`, the
result is the pair after the reflected line applied at one end. -/
theorem both_apply {Ω : PairState 4} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (u x : Direction) :
    lineSum γ u.1 * (lineSum γ x.1 * Ω.B) * (lineSum γ u.1)ᵀ = lineSum γ (u.reflect x).1 * Ω.B := by
  rw [lineSum_reflect hγ]
  simp only [Matrix.mul_assoc]
  rw [← lineSum_mul_B hγ u.1]

end Reflect

/-! ## Registering a line by the two one-sided readings is another description -/

section TwoRegistrations

variable {J : Matrix (Fin 4) (Fin 4) ℂ} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

theorem sharedOp_test_true_keep {T : Vtx} {Z : Matrix (Fin 4) (Fin 4) ℂ} (hZ : HasOutcome γ T Z)
    (p : Participant) (s : Fin 5) (hs : s ∉ T.1) : sharedOp γ (p, SharedSetting.test s, true) Z = Z := by
  rw [sharedOp_test_true, hZ s, if_neg hs]
  module

theorem sharedOp_test_true_kill {T : Vtx} {Z : Matrix (Fin 4) (Fin 4) ℂ} (hZ : HasOutcome γ T Z)
    (p : Participant) (s : Fin 5) (hs : s ∈ T.1) : sharedOp γ (p, SharedSetting.test s, true) Z = 0 := by
  rw [sharedOp_test_true, hZ s, if_pos hs]
  module

/-- The registration of the line `1` as a shared answer, between the applications of the lines `1` and `3`,
and the agreement on the line `0`: probability one, for every pair and frame. -/
theorem shared_value {Ω : PairState 4} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) :
    (Ω.sharedDescription γ hγ).prob [(Participant.first, SharedSetting.apply (lineDir 1), true),
      (Participant.first, SharedSetting.test 1, true), (Participant.first, SharedSetting.apply (lineDir 3), true),
      (Participant.first, SharedSetting.test 0, true)] = 1 := by
  rw [prob_eq]
  have h1 := hasOutcome_lineApply hγ (hasOutcome_B hγ) Participant.first 1
  have h3 := hasOutcome_lineApply hγ h1 Participant.first 3
  show pairNorm (sharedOp γ (Participant.first, SharedSetting.test 0, true)
    (sharedOp γ (Participant.first, SharedSetting.apply (lineDir 3), true)
      (sharedOp γ (Participant.first, SharedSetting.test 1, true)
        (sharedOp γ (Participant.first, SharedSetting.apply (lineDir 1), true) Ω.B)))) = 1
  rw [sharedOp_test_true_keep h1 Participant.first 1 (by decide),
    sharedOp_test_true_keep h3 Participant.first 0 (by decide),
    pairNorm_lineApply hγ, pairNorm_lineApply hγ, pairNorm_B]

theorem lineProj_mul_line (hγ : IsFrame J γ) (s : Fin 5) (a : Bool) :
    (lineInst γ hγ s).1 a * γ s = (if a then (1 : ℂ) else -1) • (lineInst γ hγ s).1 a := by
  rw [lineInst_val hγ s a]
  cases a
  · rw [if_neg Bool.false_ne_true, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
      hγ.line_sq s]
    module
  · rw [if_pos rfl, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hγ.line_sq s]
    module

theorem lineProj_idem (hγ : IsFrame J γ) (s : Fin 5) (a : Bool) :
    (lineInst γ hγ s).1 a * (lineInst γ hγ s).1 a = (lineInst γ hγ s).1 a := by
  rw [lineInst_val hγ s a]
  cases a
  · rw [if_neg Bool.false_ne_true]
    simp only [smul_mul_smul_comm, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hγ.line_sq s]
    module
  · rw [if_pos rfl]
    simp only [smul_mul_smul_comm, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hγ.line_sq s]
    module

theorem B_mul_lineProj_transpose {Ω : PairState 4} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (s : Fin 5) (a : Bool) :
    Ω.B * ((lineInst γ hγ s).1 a)ᵀ = (lineInst γ hγ s).1 a * Ω.B := by
  rw [lineInst_val hγ s a]
  simp only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one, Matrix.mul_smul,
    Matrix.mul_add, Matrix.mul_one, hγ.B_mul_transpose s, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul]

/-- The one-sided registration of the line `1` with the reading `a`, between the applications of the lines
`1` and `3`, then the two one-sided readings of the line `0` with equal answers summed: `1/4`. -/
theorem oneSided_term {Ω : PairState 4} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (a : Bool) :
    (∑ a' : Bool, (Ω.description Bool).prob [(Participant.first, applyInst γ hγ (lineDir 1), true),
      (Participant.first, lineInst γ hγ 1, a), (Participant.second, lineInst γ hγ 1, a),
      (Participant.first, applyInst γ hγ (lineDir 3), true), (Participant.first, lineInst γ hγ 0, a'),
      (Participant.second, lineInst γ hγ 0, a')]) = 1 / 4 := by
  have e : ∀ a' : Bool, [(Participant.first, applyInst γ hγ (lineDir 1), true),
      (Participant.first, lineInst γ hγ 1, a), (Participant.second, lineInst γ hγ 1, a),
      (Participant.first, applyInst γ hγ (lineDir 3), true), (Participant.first, lineInst γ hγ 0, a'),
      (Participant.second, lineInst γ hγ 0, a')] =
      [(Participant.first, applyInst γ hγ (lineDir 1), true),
      (Participant.first, lineInst γ hγ 1, a), (Participant.second, lineInst γ hγ 1, a),
      (Participant.first, applyInst γ hγ (lineDir 3), true)] ++ [(Participant.first, lineInst γ hγ 0, a'),
      (Participant.second, lineInst γ hγ 0, a')] := fun _ => rfl
  simp only [e, description_prob_two, Fintype.sum_bool]
  -- the state before the last two readings
  have hpre : Ω.after [(Participant.first, applyInst γ hγ (lineDir 1), true),
      (Participant.first, lineInst γ hγ 1, a), (Participant.second, lineInst γ hγ 1, a),
      (Participant.first, applyInst γ hγ (lineDir 3), true)] =
      (if a then (1 : ℂ) else -1) • (γ 3 * ((lineInst γ hγ 1).1 a * Ω.B)) := by
    have el : [(Participant.first, applyInst γ hγ (lineDir 1), true),
        (Participant.first, lineInst γ hγ 1, a), (Participant.second, lineInst γ hγ 1, a),
        (Participant.first, applyInst γ hγ (lineDir 3), true)] =
        ((([] ++ [(Participant.first, applyInst γ hγ (lineDir 1), true)]) ++
          [(Participant.first, lineInst γ hγ 1, a)]) ++ [(Participant.second, lineInst γ hγ 1, a)]) ++
          [(Participant.first, applyInst γ hγ (lineDir 3), true)] := rfl
    have hnil : Ω.after ([] : List (Participant × Instrument 4 Bool × Bool)) = Ω.B := by
      simp [PairState.after, operationOf_nil]
    have inner : (lineInst γ hγ 1).1 a * (γ 1 * Ω.B) * ((lineInst γ hγ 1).1 a)ᵀ =
        (if a then (1 : ℂ) else -1) • ((lineInst γ hγ 1).1 a * Ω.B) := by
      calc (lineInst γ hγ 1).1 a * (γ 1 * Ω.B) * ((lineInst γ hγ 1).1 a)ᵀ
          = (lineInst γ hγ 1).1 a * γ 1 * (Ω.B * ((lineInst γ hγ 1).1 a)ᵀ) := by
            simp only [Matrix.mul_assoc]
        _ = (lineInst γ hγ 1).1 a * γ 1 * ((lineInst γ hγ 1).1 a * Ω.B) := by
            rw [B_mul_lineProj_transpose hγ]
        _ = ((if a then (1 : ℂ) else -1) • (lineInst γ hγ 1).1 a) * ((lineInst γ hγ 1).1 a * Ω.B) := by
            rw [lineProj_mul_line hγ]
        _ = (if a then (1 : ℂ) else -1) • ((lineInst γ hγ 1).1 a * (lineInst γ hγ 1).1 a * Ω.B) := by
            rw [Matrix.smul_mul, Matrix.mul_assoc]
        _ = (if a then (1 : ℂ) else -1) • ((lineInst γ hγ 1).1 a * Ω.B) := by
            rw [lineProj_idem hγ]
    rw [el, Ω.after_append_first, Ω.after_append_second, Ω.after_append_first, Ω.after_append_first, hnil,
      applyInst_true, applyInst_true, lineSum_lineDir, lineSum_lineDir, inner, Matrix.mul_smul]
  rw [hpre, ← pairNorm_test_true_eq hγ 0 Participant.first, sharedOp_smul]
  have hQ : (lineInst γ hγ 1).1 a * Ω.B =
      (1 / 2 : ℂ) • (Ω.B + (if a then (1 : ℂ) else -1) • (γ 1 * Ω.B)) := by
    rw [lineInst_val hγ 1 a, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  have hk3 := hasOutcome_line_left hγ (hasOutcome_B hγ) 3
  have hk31 := hasOutcome_line_left hγ (hasOutcome_line_left hγ (hasOutcome_B hγ) 1) 3
  rw [hQ, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, sharedOp_smul, sharedOp_add, sharedOp_smul,
    sharedOp_test_true_kill hk3 Participant.first 0 (by decide),
    sharedOp_test_true_keep hk31 Participant.first 0 (by decide), zero_add,
    pairNorm_smul, pairNorm_smul, pairNorm_smul, normSq_sign, normSq_half,
    pairNorm_mul_left _ _ (hγ.line_unitary 3), pairNorm_mul_left _ _ (hγ.line_unitary 1), pairNorm_B]
  norm_num

/-- The same registration by the two one-sided readings, summed over the equal readings: `1/2`. -/
theorem oneSided_value {Ω : PairState 4} (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) :
    (∑ a : Bool, ∑ a' : Bool, (Ω.description Bool).prob
      [(Participant.first, applyInst γ hγ (lineDir 1), true),
      (Participant.first, lineInst γ hγ 1, a), (Participant.second, lineInst γ hγ 1, a),
      (Participant.first, applyInst γ hγ (lineDir 3), true), (Participant.first, lineInst γ hγ 0, a'),
      (Participant.second, lineInst γ hγ 0, a')]) = 1 / 2 := by
  rw [Fintype.sum_bool, oneSided_term hγ true, oneSided_term hγ false]
  norm_num

end TwoRegistrations

/-- The explicit frame `γ0` of the explicit pair `pair0` (half the standard pairing). -/
theorem isFrame_pair0 : IsFrame ((2 : ℂ) • pair0.B) γ0 := by
  rw [pair0_two]
  exact isFrame_γ0

/-- For the explicit pair `pair0` and its explicit frame `γ0`: one system applies the line
`1`, the line `1` is registered, the system applies the line `3`, the two agree on the line `0`. Registered as
shared answers this record has the probability `1`; registered by the two one-sided readings (summed over
equal readings) it has `1/2`. -/
theorem oneSided_ne_shared :
    (pair0.sharedDescription γ0 isFrame_pair0).prob
        [(Participant.first, .apply (lineDir 1), true), (Participant.first, .test 1, true),
          (Participant.first, .apply (lineDir 3), true), (Participant.first, .test 0, true)] ≠
      ∑ a : Bool, ∑ a' : Bool, (pair0.description Bool).prob
        [(Participant.first, applyInst γ0 isFrame_pair0 (lineDir 1), true),
          (Participant.first, lineInst γ0 isFrame_pair0 1, a),
          (Participant.second, lineInst γ0 isFrame_pair0 1, a),
          (Participant.first, applyInst γ0 isFrame_pair0 (lineDir 3), true),
          (Participant.first, lineInst γ0 isFrame_pair0 0, a'),
          (Participant.second, lineInst γ0 isFrame_pair0 0, a')] := by
  rw [shared_value isFrame_pair0, oneSided_value isFrame_pair0]
  norm_num

end

end ClosedDescription
