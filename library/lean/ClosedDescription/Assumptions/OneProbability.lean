import Mathlib
import ClosedDescription.Assumptions.Assumptions
import ClosedDescription.Assumptions.TwoAssumptions
import ClosedDescription.Assumptions.ExchangeOfParts

/-!
# One fact has one probability

No assumption about nature is declared: the two assumptions of the library are two rules of the logic
under physical names, and what is proved here rests on the standard axioms of the logic (propositional
extensionality, choice, the soundness of quotients) and on nothing else.

* **The first assumption is the construction of the domain.** What no outcome probability tells apart is
  one thing: what exists of a kind is the quotient of its alternatives by indistinguishability
  (`Kind.Physical`, `Kind.toPhysical_eq_iff`, `Kind.domain_A1`). Nothing is added to it. Two alternatives
  that it makes one can replace each other in every function of what exists (`Kind.substitution`), and a
  quantity is a function of what exists, in exactly one way, precisely when it is physical
  (`Kind.isPhysical_iff_factors`).
* **The second assumption says that one fact has one probability.** A change of names (the exchange of
  two participants with their settings and readings, a renaming of lines, a change of frame) carries a
  writing of a record to another writing. Which writings are one record is a definition: those that a
  change carries into each other, the writings without the names (`OneProbability.Unlabelled`). This
  definition is the step with content, and it is not an axiom. 'Every change keeps the probability' is
  then, word for word, 'the probability is a function of the record without the names', and that
  function is the only one (`OneProbability.invariant_iff_factors`); this holds for any function and any
  family of changes, and it uses the quotient and nothing else. Its cases: the constraint on a family of
  changes of the detector (`Kind.Changes.A2_iff_factors`); the exchange of two participants of a
  description (`Description.exchangeInvariant_iff_factors`), which is the first assumption applied to the
  whole description and its copy with the two names exchanged (`Description.renamed`,
  `Description.exchangeInvariant_iff_same_law`); the two systems of a pair
  (`PairState.swapChanges_A2_iff_factors`).
* **For a given candidate the equation is solved.** For a state of a pair, a junction or a marking, 'its
  probability is a function of the record without the names' is an equation. A candidate that does not
  solve it describes a case in which the names can be told apart, not an excluded world. In the pair of
  two systems with two amplitudes each and the coefficients `(1/2) [[1, 1], [i, -i]]` no record of one
  system alone tells the two systems apart (`PairState.examplePair_detectors`), and no function of the
  record without the names gives its probabilities (`PairState.examplePair_not_factors`): the record
  '0 at the first system, + at the second' has the probability `1/2`, and its exchange, '+ at the first,
  0 at the second', has `1/4` (`PairState.examplePair_two_probabilities`).

Thing: a description and a change of names.
Unknown: none.
Uses: `Kind`, `Kind.Indistinguishable`, `Kind.Physical`, `Kind.toPhysical`, `Kind.toPhysical_eq_iff`, `Kind.IsPhysical`, `Kind.IsPhysical.lift`, `Description`, `Description.exchange`, `Description.exchange_append`, `Description.ExchangeInvariant`, `Description.laws`, `Description.laws_indistinguishable_iff` (the first module); `Kind.Changes`, `Kind.Changes.A2`, `Description.swapChanges`, `Description.exchangeInvariant_iff_A2` (`TwoAssumptions`); `Participant`, `PairState`, `Instrument`, `Instrument.effect`, `PairState.description`, `PairState.jointProb`, `PairState.description_prob_pair`, `PairState.description_prob_pair_exchange` (`Pairing`); `PairState.examplePair`, `PairState.exampleCoefficients`, `PairState.exampleMatrix`, `PairState.examplePair_detectors`, `PairState.examplePair_not_exchangeInvariant` (`ExchangeOfParts`); Mathlib.
Gives: `OneProbability.Unlabelled`, `OneProbability.unlabel`, `OneProbability.unlabel_act`, `OneProbability.unlabel_surjective`, `OneProbability.invariant_iff_factors`; `Kind.substitution`, `Kind.isPhysical_iff_factors`; `Kind.Changes.A2_iff_factors`; `Description.exchangeInvariant_iff_factors`, `Description.renamed`, `Description.exchangeInvariant_iff_same_law`; `PairState.swapChanges_A2_iff_factors`; `PairState.examplePair_not_factors`.
-/

namespace ClosedDescription

open scoped Matrix

universe u v w

/-! ## The writings without the names -/

namespace OneProbability

/-- **The writings without the names.** A family of changes of names `act g : R → R` acts on the
writings of a record. Two writings are one record without the names when a change carries the one to
the other: the quotient of the writings by the relation `r' = act g r`. -/
def Unlabelled {R : Type*} {G : Type*} (act : G → R → R) : Type _ :=
  Quot fun r r' : R => ∃ g : G, r' = act g r

/-- The record without the names that a writing is. -/
def unlabel {R : Type*} {G : Type*} (act : G → R → R) (r : R) : Unlabelled act :=
  Quot.mk _ r

/-- A writing and the writing that a change of names makes of it are one record without the names. -/
theorem unlabel_act {R : Type*} {G : Type*} (act : G → R → R) (g : G) (r : R) :
    unlabel act (act g r) = unlabel act r :=
  Eq.symm (Quot.sound ⟨g, rfl⟩)

/-- Every record without the names has a writing. -/
theorem unlabel_surjective {R : Type*} {G : Type*} (act : G → R → R) :
    Function.Surjective (unlabel act) :=
  fun q => Quot.exists_rep q

/-- A quantity that every change of names keeps, as a function of the records without the names. -/
def factor {R : Type*} {G : Type*} (act : G → R → R) {α : Type*} (P : R → α)
    (h : ∀ g r, P (act g r) = P r) : Unlabelled act → α :=
  Quot.lift P fun r _ ⟨g, hg⟩ => (h g r).symm.trans (congrArg P hg.symm)

/-- On a writing the function of the records without the names is the quantity itself. -/
theorem factor_unlabel {R : Type*} {G : Type*} (act : G → R → R) {α : Type*} (P : R → α)
    (h : ∀ g r, P (act g r) = P r) (r : R) : factor act P h (unlabel act r) = P r :=
  rfl

/-- A function of the records without the names is kept by every change of names. -/
theorem invariant_of_factors {R : Type*} {G : Type*} (act : G → R → R) {α : Type*} {P : R → α}
    (Pbar : Unlabelled act → α) (hP : P = Pbar ∘ unlabel act) (g : G) (r : R) :
    P (act g r) = P r :=
  (congrFun hP (act g r)).trans ((congrArg Pbar (unlabel_act act g r)).trans (congrFun hP r).symm)

/-- **One fact has one probability.** A quantity is kept by every change of names exactly when it is a
function of the record without the names, and that function is then the only one. Nothing is used but
the quotient: no property of the changes (not even that they are invertible) and none of the
quantity. -/
theorem invariant_iff_factors {R : Type*} {G : Type*} (act : G → R → R) {α : Type*} (P : R → α) :
    (∀ g r, P (act g r) = P r) ↔ ∃! Pbar : Unlabelled act → α, P = Pbar ∘ unlabel act :=
  ⟨fun h => ⟨factor act P h, rfl, fun Q hQ => funext fun q =>
      Quot.ind (β := fun q => Q q = factor act P h q) (fun r => (congrFun hQ r).symm) q⟩,
    fun h => h.exists.elim fun Pbar hP => invariant_of_factors act Pbar hP⟩

end OneProbability

/-! ## What the first assumption makes one can be exchanged -/

namespace Kind

/-- **Substitution.** Two alternatives that no context tells apart give the same value to every
function of what exists. -/
theorem substitution {X : Type u} (K : Kind.{u, v} X) {α : Type*} (f : K.Physical → α) {x y : X}
    (h : K.Indistinguishable x y) : f (K.toPhysical x) = f (K.toPhysical y) :=
  congrArg f ((K.toPhysical_eq_iff x y).2 h)

/-- **A quantity is a function of what exists exactly when it is physical**, and that function is then
the only one. -/
theorem isPhysical_iff_factors {X : Type u} (K : Kind.{u, v} X) {α : Type*} (f : X → α) :
    K.IsPhysical f ↔ ∃! fbar : K.Physical → α, f = fbar ∘ K.toPhysical :=
  ⟨fun hf => ⟨IsPhysical.lift K hf, rfl, fun g hg => funext fun a =>
      Quotient.ind (motive := fun a => g a = IsPhysical.lift K hf a) (fun x => (congrFun hg x).symm) a⟩,
    fun h => h.exists.elim fun fbar hfbar x y hxy =>
      (congrFun hfbar x).trans ((K.substitution fbar hxy).trans (congrFun hfbar y).symm)⟩

/-! ## A family of changes of a kind -/

/-- **The constraint on a family of changes is one probability for one fact.** The family keeps every
outcome probability exactly when the outcome probability is a function of the measurement with its
outcome and the element, written without the names that the changes move; that function is then the
only one. -/
theorem Changes.A2_iff_factors {X : Type u} {K : Kind.{u, v} X} {G : Type w} (Γ : K.Changes G) :
    Γ.A2 ↔ ∃! pbar : OneProbability.Unlabelled (fun (g : G) (cx : K.Context × X) =>
        (Γ.onContexts g cx.1, Γ.onThings g cx.2)) → ℝ,
      (fun cx : K.Context × X => K.prob cx.1 cx.2) = pbar ∘ OneProbability.unlabel _ := by
  refine Iff.trans ?_ (OneProbability.invariant_iff_factors _ _)
  exact ⟨fun h g cx => h g cx.1 cx.2, fun h g c x => h g (c, x)⟩

end Kind

/-! ## The exchange of two participants of a description -/

namespace Description

/-- **The exchange of two participants is one probability for one fact.** The exchange of `a` and `b`
keeps the probability of every record exactly when the probability is a function of the record without
the names of the two, and that function is then the only one. -/
theorem exchangeInvariant_iff_factors {ι : Type u} {S : Type v} {O : Type w} [Fintype O]
    [DecidableEq ι] (D : Description ι S O) (a b : ι) :
    D.ExchangeInvariant a b ↔ ∃! Pbar : OneProbability.Unlabelled (fun (_ : Unit)
      (h : List (ι × S × O)) => Description.exchange a b h) → ℝ,
        D.prob = Pbar ∘ OneProbability.unlabel _ := by
  refine Iff.trans ?_ (OneProbability.invariant_iff_factors _ _)
  exact ⟨fun hinv _ h => hinv h, fun hinv h => hinv () h⟩

/-- **The description with two names exchanged.** The probability of a record is the probability of
the record in which the operations of `a` are those of `b` and the operations of `b` those of `a`, each
with its setting and its reading. -/
def renamed {ι : Type u} {S : Type v} {O : Type w} [Fintype O] [DecidableEq ι]
    (D : Description ι S O) (a b : ι) : Description ι S O where
  prob h := D.prob (exchange a b h)
  prob_nonneg h := D.prob_nonneg (exchange a b h)
  prob_nil := D.prob_nil
  prob_exhaust h p s := by
    show ∑ c : O, D.prob (exchange a b (h ++ [(p, s, c)])) = D.prob (exchange a b h)
    exact (Finset.sum_congr rfl fun c _ => congrArg D.prob (exchange_append a b h [(p, s, c)])).trans
      (D.prob_exhaust (exchange a b h) (Equiv.swap a b p) s)

/-- The probability of a record in the description with the two names exchanged. -/
theorem renamed_prob {ι : Type u} {S : Type v} {O : Type w} [Fintype O] [DecidableEq ι]
    (D : Description ι S O) (a b : ι) (h : List (ι × S × O)) :
    (D.renamed a b).prob h = D.prob (exchange a b h) :=
  rfl

/-- **The second assumption for two participants is the first assumption applied to the whole
description.** The exchange of `a` and `b` keeps every probability exactly when no record tells the
description and its copy with the two names exchanged apart as laws, that is, exactly when the two are
one element of the domain of the laws. -/
theorem exchangeInvariant_iff_same_law {ι : Type u} {S : Type v} {O : Type w} [Fintype O]
    [DecidableEq ι] (D : Description ι S O) (a b : ι) :
    (D.ExchangeInvariant a b ↔
        (laws (ι := ι) (S := S) (O := O)).Indistinguishable (D.renamed a b) D) ∧
      (D.ExchangeInvariant a b ↔
        (laws (ι := ι) (S := S) (O := O)).toPhysical (D.renamed a b) =
          (laws (ι := ι) (S := S) (O := O)).toPhysical D) :=
  ⟨Iff.rfl, ((laws (ι := ι) (S := S) (O := O)).toPhysical_eq_iff (D.renamed a b) D).symm⟩

/-- The laws are a domain: the exchange of `a` and `b` keeps every probability exactly when the
description with the two names exchanged is the description itself. -/
theorem exchangeInvariant_iff_renamed_eq {ι : Type u} {S : Type v} {O : Type w} [Fintype O]
    [DecidableEq ι] (D : Description ι S O) (a b : ι) :
    D.ExchangeInvariant a b ↔ D.renamed a b = D :=
  laws_indistinguishable_iff (D.renamed a b) D

end Description

/-! ## The pair -/

namespace PairState

/-- **For the pair, the constraint for the exchange of the two systems is one probability for one
fact**: it holds exactly when the probability of the description of the pair is a function of the
record without the names of the two participants, and that function is then the only one. -/
theorem swapChanges_A2_iff_factors {n : ℕ} (Ω : PairState n) :
    ((Ω.description Bool).swapChanges Participant.first Participant.second).A2 ↔
      ∃! Pbar : OneProbability.Unlabelled (fun (_ : Unit)
          (h : List (Participant × Instrument n Bool × Bool)) =>
            Description.exchange Participant.first Participant.second h) → ℝ,
        (Ω.description Bool).prob = Pbar ∘ OneProbability.unlabel _ :=
  ((Ω.description Bool).exchangeInvariant_iff_A2 Participant.first Participant.second).symm.trans
    ((Ω.description Bool).exchangeInvariant_iff_factors Participant.first Participant.second)

end PairState

/-! ## The control: a pair whose names can be told apart -/

namespace PairState

/-- **The control.** In the pair with the coefficients `(1/2) [[1, 1], [i, -i]]`, whose two systems no
record of one system alone tells apart (`examplePair_detectors`), no function of the record without the
names of the two participants gives the probabilities. -/
theorem examplePair_not_factors :
    ¬ ∃ Pbar : OneProbability.Unlabelled (fun (_ : Unit)
        (h : List (Participant × Instrument 2 Bool × Bool)) =>
          Description.exchange Participant.first Participant.second h) → ℝ,
      (examplePair.description Bool).prob = Pbar ∘ OneProbability.unlabel _ :=
  fun hP => examplePair_not_exchangeInvariant (hP.elim fun Pbar hPbar h =>
    OneProbability.invariant_of_factors _ Pbar hPbar () h)

/-- **There is a pair whose two systems are not told apart alone and whose probabilities are no
function of the record without the names.** -/
theorem exists_alone_not_factors : ∃ Ω : PairState 2,
    (Ω.description Bool).detectors.Indistinguishable Participant.first Participant.second ∧
      ¬ ∃ Pbar : OneProbability.Unlabelled (fun (_ : Unit)
          (h : List (Participant × Instrument 2 Bool × Bool)) =>
            Description.exchange Participant.first Participant.second h) → ℝ,
        (Ω.description Bool).prob = Pbar ∘ OneProbability.unlabel _ :=
  ⟨examplePair, examplePair_detectors, examplePair_not_factors⟩

/-- The binary test of a Hermitian projector `P` on one system: the reading `true` has the matrix `P`,
the reading `false` the matrix `1 - P`. -/
noncomputable def projectorTest {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (hH : Pᴴ = P)
    (hP : P * P = P) : Instrument n Bool :=
  ⟨fun b => bif b then P else 1 - P, by
    rw [Fintype.sum_bool]
    show Pᴴ * P + (1 - P)ᴴ * (1 - P) = 1
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH, hP, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, hP, sub_self, sub_zero]
    abel⟩

/-- The reading `true` of the test of a projector has the effect of the projector. -/
theorem projectorTest_effect_true {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (hH : Pᴴ = P)
    (hP : P * P = P) : (projectorTest P hH hP).effect true = P := by
  show Pᴴ * P = P
  rw [hH, hP]

/-- The projector on the first state of the basis, `[[1, 0], [0, 0]]`. -/
noncomputable def projZero : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, 0]

/-- The projector on the state `(e₀ + e₁)/√2`, `(1/2) [[1, 1], [1, 1]]`. -/
noncomputable def projPlus : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 / 2, 1 / 2; 1 / 2, 1 / 2]

/-- The projector on the first state of the basis is Hermitian. -/
theorem projZero_conjTranspose : projZeroᴴ = projZero := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projZero, Matrix.conjTranspose_apply]

/-- The projector on the first state of the basis is idempotent. -/
theorem projZero_mul_self : projZero * projZero = projZero := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projZero, Matrix.mul_apply, Fin.sum_univ_two]

/-- The projector on `(e₀ + e₁)/√2` is Hermitian. -/
theorem projPlus_conjTranspose : projPlusᴴ = projPlus := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projPlus, Matrix.conjTranspose_apply]

/-- The projector on `(e₀ + e₁)/√2` is idempotent. -/
theorem projPlus_mul_self : projPlus * projPlus = projPlus := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projPlus, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

/-- The test of the first state of the basis on one system: the reading `true` is the outcome `0`. -/
noncomputable def testZero : Instrument 2 Bool :=
  projectorTest projZero projZero_conjTranspose projZero_mul_self

/-- The test of the state `(e₀ + e₁)/√2` on one system: the reading `true` is the outcome `+`. -/
noncomputable def testPlus : Instrument 2 Bool :=
  projectorTest projPlus projPlus_conjTranspose projPlus_mul_self

/-- The outcome `0` has the effect of the projector on the first state of the basis. -/
theorem testZero_effect_true : testZero.effect true = projZero :=
  projectorTest_effect_true _ _ _

/-- The outcome `+` has the effect of the projector on `(e₀ + e₁)/√2`. -/
theorem testPlus_effect_true : testPlus.effect true = projPlus :=
  projectorTest_effect_true _ _ _

/-- `Bᴴ E₀ B E₊ᵀ = (1/4) [[1, 1], [1, 1]]` for the coefficients of the example. -/
theorem example_zero_plus :
    exampleCoefficientsᴴ * projZero * exampleCoefficients * projPlusᵀ =
      !![1 / 4, 1 / 4; 1 / 4, 1 / 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exampleCoefficients, exampleMatrix, projZero, projPlus, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Complex.ext_iff] <;> norm_num

/-- `Bᴴ E₊ B E₀ᵀ = (1/4) [[1, 0], [i, 0]]` for the coefficients of the example. -/
theorem example_plus_zero :
    exampleCoefficientsᴴ * projPlus * exampleCoefficients * projZeroᵀ =
      !![1 / 4, 0; Complex.I / 4, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exampleCoefficients, exampleMatrix, projZero, projPlus, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Complex.ext_iff] <;> norm_num

/-- **Two records exchanged into each other with different probabilities.** In the pair of the
control, the record '0 at the first system, + at the second' and the record into which the exchange of
the two participants carries it, '+ at the first, 0 at the second', have the probabilities `1/2` and
`1/4`. -/
theorem examplePair_two_probabilities :
    Description.exchange Participant.first Participant.second
        [(Participant.first, testZero, true), (Participant.second, testPlus, true)] =
      [(Participant.second, testZero, true), (Participant.first, testPlus, true)] ∧
    (examplePair.description Bool).prob
        [(Participant.first, testZero, true), (Participant.second, testPlus, true)] = 1 / 2 ∧
    (examplePair.description Bool).prob
        [(Participant.second, testZero, true), (Participant.first, testPlus, true)] = 1 / 4 := by
  have hex : Description.exchange Participant.first Participant.second
      [(Participant.first, testZero, true), (Participant.second, testPlus, true)] =
      [(Participant.second, testZero, true), (Participant.first, testPlus, true)] := by
    simp [Description.exchange]
  refine ⟨hex, ?_, ?_⟩
  · rw [description_prob_pair, testZero_effect_true, testPlus_effect_true]
    show (exampleCoefficientsᴴ * projZero * exampleCoefficients * projPlusᵀ).trace.re = 1 / 2
    rw [example_zero_plus]
    norm_num [Matrix.trace_fin_two]
  · rw [← hex, description_prob_pair_exchange, testZero_effect_true, testPlus_effect_true]
    show (exampleCoefficientsᴴ * projPlus * exampleCoefficients * projZeroᵀ).trace.re = 1 / 4
    rw [example_plus_zero]
    norm_num [Matrix.trace_fin_two]

end PairState

end ClosedDescription
