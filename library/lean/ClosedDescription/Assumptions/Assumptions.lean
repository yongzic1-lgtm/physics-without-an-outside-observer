import Mathlib

/-!
# Existence, fact, completeness

Things are observed by things. An observation has a result, a probability. Nothing here refers to a
particular way of writing the things (amplitudes, matrices, words): those are names, and
`ClosedDescription` treats them as descriptions of the same things (section "Completeness" below).

Everything rests on two assumptions. A description returns the probability `p_b(C[x])` of the outcome
`b` of a measurement `C` on each of its elements `x`, such as a state, a relation or a history.

**A1 (existence).** What exists is what some outcome probability depends on:
`x = y ⟺ p_b(C[x]) = p_b(C[y])` for all `C` and `b`.

**A2 (physical fact).** A physical fact is what is the same for every system, whichever is the
detector: `p_{gb}((gC)[gx]) = p_b(C[x])` for all `g`, where `g` changes the detector, with its
measurements and outcomes, to another system of the same kind: a second system in any state and frame,
the system itself as it was earlier, or the system in place of its detector.

A1 gives the domain of the facts and A2 the constraint on it. This module has the pieces. The two
assumptions in this form, the domain (`Kind.A1`, `Kind.domain`) and the one constraint for a family of
changes of the detector (`Kind.Changes.A2`), are the module `TwoAssumptions`; every later chapter names
its domain and its changes there.

A1 is one statement about everything in a description: states, operations, laws, detectors, and every
further thing that a derivation introduces (a marking, a path, a label at an endpoint, the description
itself). It is therefore written once, for an arbitrary *kind* of thing (`Kind`): the elements of that
kind, the measurements with their outcomes in which an element can stand (its contexts), and the result
of each.

* `Kind.Indistinguishable`: the one relation of A1. `Kind.Physical`, the alternatives up to that
  relation, is what exists of the kind; `Kind.physical_ne_iff` is the sentence above.
* `Kind.NoResponse`: an alternative whose presence changes no result does not exist.
* `Kind.IsPhysical`: a quantity that is a function of what exists.

**Completeness.** A description names the things: a map from the alternatives onto a set of names
(`Kind.Naming`). It is complete when two alternatives have one name exactly when no context tells them
apart (`Kind.Naming.Complete`). Two complete descriptions of the same things and results differ by
exactly one bijection of their names, a change of names (`Kind.Naming.exists_unique_change`), and a
quantity has a value in every complete description exactly when it is physical
(`Kind.Naming.Complete.factors_iff`). So a statement that holds in one complete description holds in
every other, in its names.

**Exchanges.** An exchange is a bijection of the elements together with a bijection of the contexts that
keeps every result (`Kind.Exchange`), and `Kind.IsFact` is what every exchange keeps. An exchange leaves
the action on the contexts free; a change of the detector acts on the elements and on the measurements
as one thing, and A2 is stated for families of such changes in `TwoAssumptions` (`Kind.Changes`). What
observes is among the things: a closed description (`Description`) holds the participants and their
recorded operations and nothing else. `Description.A2` is the constraint for one change, a participant
in place of another that A1 makes the same kind of detector.

Thing: a closed description (no thing yet).
Unknown: none (no thing yet).
Uses: none (no earlier chapter).
Gives: `Description` (participants, settings, readings, the probability of every record); `Kind.Indistinguishable` (A1, one relation for every kind of thing); `Description.A2`; `Description.segments_append` (a representative can be replaced); `Description.Equivalent` with `Description.translate`, `Description.Reproduces`; `Description.rank_eq_of_equivalent`; `Kind.Naming.exists_unique_change`.
-/

namespace ClosedDescription

universe u v w

/-! ## A1: existence -/

/-- A kind of thing in a description: `X` is the type of its alternatives, `Context` the accessible
contexts in which an alternative of this kind can stand (everything that can be done and recorded
around it), and `prob c x` the result of the context `c` with the alternative `x` in it. -/
structure Kind (X : Type u) where
  /-- the accessible contexts -/
  Context : Type v
  /-- the result of a context with an alternative in it -/
  prob : Context → X → ℝ

namespace Kind

variable {X : Type u} (K : Kind.{u, v} X)

/-- **A1.** Two alternatives are indistinguishable when every accessible context gives them the same
result. -/
def Indistinguishable (x y : X) : Prop :=
  ∀ c : K.Context, K.prob c x = K.prob c y

theorem indistinguishable_refl (x : X) : K.Indistinguishable x x := fun _ => rfl

theorem Indistinguishable.symm {x y : X} (h : K.Indistinguishable x y) : K.Indistinguishable y x :=
  fun c => (h c).symm

theorem Indistinguishable.trans {x y z : X} (h : K.Indistinguishable x y)
    (h' : K.Indistinguishable y z) : K.Indistinguishable x z :=
  fun c => (h c).trans (h' c)

/-- Indistinguishability is an equivalence relation. -/
def setoid : Setoid X where
  r := K.Indistinguishable
  iseqv := ⟨K.indistinguishable_refl, fun h => h.symm, fun h h' => Indistinguishable.trans K h h'⟩

/-- What exists of a kind: its alternatives up to indistinguishability. -/
def Physical : Type u := Quotient K.setoid

/-- The physical thing that an alternative is. -/
def toPhysical (x : X) : K.Physical := Quotient.mk K.setoid x

/-- Two alternatives are the same physical thing exactly when they are indistinguishable. -/
theorem toPhysical_eq_iff (x y : X) : K.toPhysical x = K.toPhysical y ↔ K.Indistinguishable x y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- **A1, in its own words.** A physical distinction exists precisely when two alternatives give
different probabilities for some accessible outcome. -/
theorem physical_ne_iff (x y : X) :
    K.toPhysical x ≠ K.toPhysical y ↔ ∃ c : K.Context, K.prob c x ≠ K.prob c y := by
  constructor
  · intro h
    by_contra hne
    apply h
    rw [K.toPhysical_eq_iff]
    intro c
    by_contra hc
    exact hne ⟨c, hc⟩
  · rintro ⟨c, hc⟩ h
    exact hc ((K.toPhysical_eq_iff x y).1 h c)

/-- An alternative gives no response when its presence changes no result: `vacant c` is the result of
the context `c` with its place left empty. What gives no response does not exist. -/
def NoResponse (vacant : K.Context → ℝ) (x : X) : Prop :=
  ∀ c : K.Context, K.prob c x = vacant c

/-- Two alternatives that give no response are one. -/
theorem NoResponse.indistinguishable {vacant : K.Context → ℝ} {x y : X}
    (hx : K.NoResponse vacant x) (hy : K.NoResponse vacant y) : K.Indistinguishable x y :=
  fun c => (hx c).trans (hy c).symm

/-- A quantity is physical when it has the same value on indistinguishable alternatives. -/
def IsPhysical {α : Type w} (f : X → α) : Prop :=
  ∀ x y, K.Indistinguishable x y → f x = f y

/-- Every result is physical. -/
theorem prob_isPhysical (c : K.Context) : K.IsPhysical (K.prob c) := fun _ _ h => h c

/-- A physical quantity is a function of what exists. -/
def IsPhysical.lift {α : Type w} {f : X → α} (hf : K.IsPhysical f) : K.Physical → α :=
  Quotient.lift f hf

theorem IsPhysical.lift_toPhysical {α : Type w} {f : X → α} (hf : K.IsPhysical f) (x : X) :
    IsPhysical.lift K hf (K.toPhysical x) = f x :=
  rfl

/-- On what exists, the results tell every two things apart. -/
theorem physical_ext (a b : K.Physical)
    (h : ∀ c : K.Context,
      IsPhysical.lift K (K.prob_isPhysical c) a = IsPhysical.lift K (K.prob_isPhysical c) b) :
    a = b := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep (s := K.setoid) a
  obtain ⟨y, rfl⟩ := Quotient.exists_rep (s := K.setoid) b
  exact Quotient.sound fun c => h c

/-! ## Completeness -/

/-- A description of a kind by names: a map from the alternatives onto a set of names. -/
structure Naming (K : Kind.{u, v} X) (A : Type w) where
  /-- the name of an alternative -/
  name : X → A
  /-- every name is the name of an alternative -/
  onto : Function.Surjective name

/-- A description is complete when two alternatives have one name exactly when no context tells them
apart. -/
def Naming.Complete {A : Type w} (N : K.Naming A) : Prop :=
  ∀ x y, N.name x = N.name y ↔ K.Indistinguishable x y

/-- What exists, as a description. -/
def physicalNaming : K.Naming K.Physical where
  name := K.toPhysical
  onto := Quotient.mk_surjective

theorem physicalNaming_complete : K.physicalNaming.Complete := by
  intro x y
  exact K.toPhysical_eq_iff x y

/-- In a complete description every result is a function of the names alone. -/
theorem Naming.Complete.result {A : Type w} {N : K.Naming A} (hN : N.Complete) (c : K.Context) :
    ∃ r : A → ℝ, ∀ x, K.prob c x = r (N.name x) := by
  refine ⟨fun a => K.prob c (Function.surjInv N.onto a), fun x => ?_⟩
  have h1 : N.name (Function.surjInv N.onto (N.name x)) = N.name x :=
    Function.surjInv_eq N.onto (N.name x)
  exact (((hN _ _).1 h1) c).symm

/-- **Changes of names.** Two complete descriptions of the same things and results differ by exactly
one bijection of their names. -/
theorem Naming.exists_unique_change {A : Type w} {A' : Type w} (N : K.Naming A) (N' : K.Naming A')
    (hN : N.Complete) (hN' : N'.Complete) :
    ∃! e : A ≃ A', ∀ x, e (N.name x) = N'.name x := by
  have key : ∀ x y, N.name x = N.name y ↔ N'.name x = N'.name y := fun x y =>
    (hN x y).trans (hN' x y).symm
  have hf : ∀ x, N'.name (Function.surjInv N.onto (N.name x)) = N'.name x := fun x =>
    (key _ _).1 (Function.surjInv_eq N.onto (N.name x))
  have hg : ∀ x, N.name (Function.surjInv N'.onto (N'.name x)) = N.name x := fun x =>
    (key _ _).2 (Function.surjInv_eq N'.onto (N'.name x))
  refine ⟨⟨fun a => N'.name (Function.surjInv N.onto a),
    fun a' => N.name (Function.surjInv N'.onto a'), ?_, ?_⟩, hf, ?_⟩
  · intro a
    obtain ⟨x, rfl⟩ := N.onto a
    exact (congrArg (fun a' => N.name (Function.surjInv N'.onto a')) (hf x)).trans (hg x)
  · intro a'
    obtain ⟨x, rfl⟩ := N'.onto a'
    exact (congrArg (fun a => N'.name (Function.surjInv N.onto a)) (hg x)).trans (hf x)
  · intro e' he'
    ext a
    obtain ⟨x, rfl⟩ := N.onto a
    rw [he' x]
    exact (hf x).symm

/-- A quantity has a value in a complete description exactly when it is physical: the statements that
can be made in one complete description are those that can be made in every other. -/
theorem Naming.Complete.factors_iff {A : Type w} {N : K.Naming A} (hN : N.Complete) {α : Type w}
    (f : X → α) : (∃ f' : A → α, ∀ x, f x = f' (N.name x)) ↔ K.IsPhysical f := by
  constructor
  · rintro ⟨f', hf'⟩ x y hxy
    rw [hf' x, hf' y, (hN x y).2 hxy]
  · intro hf
    refine ⟨fun a => f (Function.surjInv N.onto a), fun x => ?_⟩
    exact (hf _ _ ((hN _ _).1 (Function.surjInv_eq N.onto (N.name x)))).symm

/-! ## Exchanges and facts -/

/-- An exchange: a bijection of the alternatives, with the bijection of the contexts that it induces,
that keeps every result. -/
structure Exchange where
  /-- the bijection of the alternatives -/
  onThings : X ≃ X
  /-- the bijection of the contexts -/
  onContexts : K.Context ≃ K.Context
  /-- every result is kept -/
  keeps : ∀ c x, K.prob (onContexts c) (onThings x) = K.prob c x

/-- A fact: a quantity that every exchange keeps. -/
def IsFact {α : Type w} (f : X → α) : Prop :=
  ∀ g : K.Exchange, ∀ x, f (g.onThings x) = f x

/-- An exchange carries indistinguishable alternatives to indistinguishable alternatives: it acts on what
exists. -/
theorem Exchange.indistinguishable (g : K.Exchange) {x y : X} (h : K.Indistinguishable x y) :
    K.Indistinguishable (g.onThings x) (g.onThings y) := by
  intro c
  calc K.prob c (g.onThings x)
      = K.prob (g.onContexts (g.onContexts.symm c)) (g.onThings x) := by
        rw [Equiv.apply_symm_apply]
    _ = K.prob (g.onContexts.symm c) x := g.keeps _ _
    _ = K.prob (g.onContexts.symm c) y := h _
    _ = K.prob (g.onContexts (g.onContexts.symm c)) (g.onThings y) := (g.keeps _ _).symm
    _ = K.prob c (g.onThings y) := by rw [Equiv.apply_symm_apply]

end Kind

/-! ## A closed description -/

/-- A closed description. `ι` is the type of the participants (a second system, or the same system at an
earlier record, is a participant), `S` the type of the settings (what a participant can do) and `O` the
type of the readings. A recorded operation is a participant with a setting and the reading that it gave;
`prob h` is the probability of the recorded sequence `h`, the earliest operation first, given the
settings in it. A setting can be chosen after every record, and its readings exhaust
(`prob_exhaust`); which records can follow which is the table itself (`Description.CanFollow`): a
continuation that cannot occur has the probability zero. Nothing but the participants, their settings
and their readings enters: what observes is among the things, and the participants supply every
record. -/
structure Description (ι : Type u) (S : Type v) (O : Type w) [Fintype O] where
  /-- the probability of a recorded sequence -/
  prob : List (ι × S × O) → ℝ
  /-- probabilities are not negative -/
  prob_nonneg : ∀ h, 0 ≤ prob h
  /-- the empty record is certain -/
  prob_nil : prob [] = 1
  /-- the readings of a setting exhaust: nothing is lost -/
  prob_exhaust : ∀ (h : List (ι × S × O)) (p : ι) (s : S), ∑ b : O, prob (h ++ [(p, s, b)]) = prob h

namespace Description

variable {ι : Type u} {S : Type v} {O : Type w} [Fintype O]

/-- The record of one participant acting alone. -/
def alone (p : ι) (h : List (S × O)) : List (ι × S × O) :=
  h.map fun a => (p, a)

/-- The exchange of two participants: every operation of the one is carried over to the other with its
setting and its reading, and the order of the operations is kept. -/
def exchange [DecidableEq ι] (a b : ι) (h : List (ι × S × O)) : List (ι × S × O) :=
  h.map fun x => (Equiv.swap a b x.1, x.2)

@[simp] theorem exchange_exchange [DecidableEq ι] (a b : ι) (h : List (ι × S × O)) :
    exchange a b (exchange a b h) = h := by
  induction h with
  | nil => rfl
  | cons x t ih =>
    show (Equiv.swap a b (Equiv.swap a b x.1), x.2) :: exchange a b (exchange a b t) = x :: t
    rw [ih, Equiv.swap_apply_self]

@[simp] theorem exchange_append [DecidableEq ι] (a b : ι) (h w : List (ι × S × O)) :
    exchange a b (h ++ w) = exchange a b h ++ exchange a b w := by
  unfold exchange
  exact List.map_append

theorem exchange_alone [DecidableEq ι] (a b : ι) (h : List (S × O)) :
    exchange a b (alone a h) = alone b h := by
  induction h with
  | nil => rfl
  | cons x t ih =>
    show (Equiv.swap a b a, x) :: exchange a b (alone a t) = (b, x) :: alone b t
    rw [ih, Equiv.swap_apply_left]

variable (D : Description ι S O)

/-- One further operation is not more probable than the record before it. -/
theorem prob_append_single_le (h : List (ι × S × O)) (x : ι × S × O) :
    D.prob (h ++ [x]) ≤ D.prob h := by
  obtain ⟨p, q, b⟩ := x
  have hle : D.prob (h ++ [(p, q, b)]) ≤ ∑ b' : O, D.prob (h ++ [(p, q, b')]) :=
    Finset.single_le_sum (fun b' _ => D.prob_nonneg (h ++ [(p, q, b')])) (Finset.mem_univ b)
  exact hle.trans (D.prob_exhaust h p q).le

/-- A longer record is not more probable. -/
theorem prob_append_le (h w : List (ι × S × O)) : D.prob (h ++ w) ≤ D.prob h := by
  induction w generalizing h with
  | nil => simp only [List.append_nil, le_refl]
  | cons x w ih =>
    have e : h ++ x :: w = (h ++ [x]) ++ w := by
      rw [List.append_assoc, List.singleton_append]
    rw [e]
    exact (ih (h ++ [x])).trans (D.prob_append_single_le h x)

theorem prob_le_one (h : List (ι × S × O)) : D.prob h ≤ 1 := by
  have h1 := D.prob_append_le [] h
  rw [List.nil_append, D.prob_nil] at h1
  exact h1

/-- What can follow what: the continuation `w` can follow the record `h` when the record `h ++ w` has a
probability that is not zero. -/
def CanFollow (h w : List (ι × S × O)) : Prop :=
  D.prob (h ++ w) ≠ 0

/-- What can follow a record can be recorded by itself up to that point: the record itself can occur. -/
theorem CanFollow.prob_ne_zero {h w : List (ι × S × O)} (H : D.CanFollow h w) : D.prob h ≠ 0 := by
  have H' : D.prob (h ++ w) ≠ 0 := H
  have h1 : 0 < D.prob (h ++ w) := lt_of_le_of_ne (D.prob_nonneg _) (Ne.symm H')
  exact (lt_of_lt_of_le h1 (D.prob_append_le h w)).ne'

/-! ### The kinds of a description: instances of A1 -/

/-- The states: the recorded histories. The contexts of a history are its continuations: what can
follow it. -/
def states : Kind (List (ι × S × O)) where
  Context := List (ι × S × O)
  prob w h := D.prob (h ++ w)

/-- The recorded operations. The contexts of an operation are what is recorded before it and after
it. -/
def operations : Kind (ι × S × O) where
  Context := List (ι × S × O) × List (ι × S × O)
  prob c a := D.prob (c.1 ++ a :: c.2)

/-- The context of an operation with its place left empty. -/
def vacant (c : List (ι × S × O) × List (ι × S × O)) : ℝ :=
  D.prob (c.1 ++ c.2)

/-- The settings of the participants. A context of a setting is what is recorded before it, the reading
that it gives, and what is recorded after it. -/
def settings : Kind (ι × S) where
  Context := List (ι × S × O) × O × List (ι × S × O)
  prob c a := D.prob (c.1 ++ (a.1, a.2, c.2.1) :: c.2.2)

/-- The participants as detectors. The contexts of a detector are the records that one participant
makes alone. -/
def detectors : Kind ι where
  Context := List (S × O)
  prob h p := D.prob (alone p h)

/-- The laws: the descriptions with given participants, settings and readings. The contexts of a law
are all recorded sequences. -/
def laws : Kind (Description ι S O) where
  Context := List (ι × S × O)
  prob h D' := D'.prob h

/-- A description is its table: the other fields are propositions. -/
theorem ext_of_prob {D₁ D₂ : Description ι S O} (h : D₁.prob = D₂.prob) : D₁ = D₂ := by
  cases D₁
  cases D₂
  cases h
  rfl

/-- Two laws that no record tells apart are one law. -/
theorem laws_indistinguishable_iff (D₁ D₂ : Description ι S O) :
    (laws (ι := ι) (S := S) (O := O)).Indistinguishable D₁ D₂ ↔ D₁ = D₂ := by
  constructor
  · intro H
    exact ext_of_prob (funext fun h => H h)
  · rintro rfl
    exact Kind.indistinguishable_refl _ _

/-- States that are the same remain the same after any further recorded operations: what exists of the
states carries the operations. -/
theorem states_append {h h' : List (ι × S × O)} (H : D.states.Indistinguishable h h')
    (a : List (ι × S × O)) : D.states.Indistinguishable (h ++ a) (h' ++ a) := by
  show ∀ w : List (ι × S × O), D.prob ((h ++ a) ++ w) = D.prob ((h' ++ a) ++ w)
  intro w
  rw [List.append_assoc, List.append_assoc]
  exact H (a ++ w)

/-- States that are the same have the same probability. -/
theorem states_prob_eq {h h' : List (ι × S × O)} (H : D.states.Indistinguishable h h') :
    D.prob h = D.prob h' := by
  have h1 : D.prob (h ++ []) = D.prob (h' ++ []) := H []
  rwa [List.append_nil, List.append_nil] at h1

/-- Operations that are the same can replace each other after every history. -/
theorem operations_states {a b : ι × S × O} (H : D.operations.Indistinguishable a b)
    (h : List (ι × S × O)) : D.states.Indistinguishable (h ++ [a]) (h ++ [b]) := by
  show ∀ w : List (ι × S × O), D.prob ((h ++ [a]) ++ w) = D.prob ((h ++ [b]) ++ w)
  intro w
  rw [List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append]
  exact H (h, w)

/-- An operation that gives no response can be left out of every history: it is no operation. -/
theorem noResponse_states {a : ι × S × O} (H : D.operations.NoResponse D.vacant a)
    (h : List (ι × S × O)) : D.states.Indistinguishable (h ++ [a]) h := by
  show ∀ w : List (ι × S × O), D.prob ((h ++ [a]) ++ w) = D.prob (h ++ w)
  intro w
  rw [List.append_assoc, List.singleton_append]
  exact H (h, w)

/-! ### Sameness is compatible with what follows

A1 has its full meaning only with continuation: two recorded sequences are told apart when something
that can be recorded before and after them gives them different probabilities. The first theorem is that
this sameness is compatible with putting sequences one after the other, so that in every derivation one
representative can take the place of another. What exists of the operations is then a monoid, and it
acts on what exists of the states. -/

/-- The recorded sequences as operations. The contexts of a sequence are what is recorded before it and
after it. -/
def segments : Kind (List (ι × S × O)) where
  Context := List (ι × S × O) × List (ι × S × O)
  prob c a := D.prob (c.1 ++ a ++ c.2)

/-- **Sameness is compatible with what follows.** Two sequences that no record tells apart, each followed
by one of two sequences that no record tells apart, give sequences that no record tells apart. -/
theorem segments_append {a a' b b' : List (ι × S × O)} (ha : D.segments.Indistinguishable a a')
    (hb : D.segments.Indistinguishable b b') : D.segments.Indistinguishable (a ++ b) (a' ++ b') := by
  show ∀ c : List (ι × S × O) × List (ι × S × O),
    D.prob (c.1 ++ (a ++ b) ++ c.2) = D.prob (c.1 ++ (a' ++ b') ++ c.2)
  rintro ⟨u, w⟩
  -- `a` replaced by `a'` in the context `(u, b ++ w)`, then `b` by `b'` in the context `(u ++ a', w)`
  have h1 : D.prob (u ++ a ++ (b ++ w)) = D.prob (u ++ a' ++ (b ++ w)) := ha (u, b ++ w)
  have h2 : D.prob (u ++ a' ++ b ++ w) = D.prob (u ++ a' ++ b' ++ w) := hb (u ++ a', w)
  show D.prob (u ++ (a ++ b) ++ w) = D.prob (u ++ (a' ++ b') ++ w)
  calc D.prob (u ++ (a ++ b) ++ w) = D.prob (u ++ a ++ (b ++ w)) := by
        simp only [List.append_assoc]
    _ = D.prob (u ++ a' ++ (b ++ w)) := h1
    _ = D.prob (u ++ a' ++ b ++ w) := by simp only [List.append_assoc]
    _ = D.prob (u ++ a' ++ b' ++ w) := h2
    _ = D.prob (u ++ (a' ++ b') ++ w) := by simp only [List.append_assoc]

/-- A recorded operation is the sequence of length one. -/
theorem operations_iff_segments (a b : ι × S × O) :
    D.operations.Indistinguishable a b ↔ D.segments.Indistinguishable [a] [b] := by
  -- the two kinds have the same contexts: `u ++ x :: w = u ++ [x] ++ w`
  have e : ∀ (u w : List (ι × S × O)) (x : ι × S × O), u ++ [x] ++ w = u ++ x :: w :=
    fun u w x => by rw [List.append_assoc, List.singleton_append]
  constructor
  · intro H
    show ∀ c : List (ι × S × O) × List (ι × S × O),
      D.prob (c.1 ++ [a] ++ c.2) = D.prob (c.1 ++ [b] ++ c.2)
    intro c
    rw [e c.1 c.2 a, e c.1 c.2 b]
    exact H c
  · intro H
    show ∀ c : List (ι × S × O) × List (ι × S × O),
      D.prob (c.1 ++ a :: c.2) = D.prob (c.1 ++ b :: c.2)
    intro c
    rw [← e c.1 c.2 a, ← e c.1 c.2 b]
    exact H c

/-- Sequences that are the same have the same probability. -/
theorem segments_prob_eq {a a' : List (ι × S × O)} (H : D.segments.Indistinguishable a a') :
    D.prob a = D.prob a' := by
  have h1 : D.prob ([] ++ a ++ []) = D.prob ([] ++ a' ++ []) := H ([], [])
  rwa [List.nil_append, List.nil_append, List.append_nil, List.append_nil] at h1

/-- Sequences that are the same lead from states that are the same to states that are the same. -/
theorem states_segments {h h' a a' : List (ι × S × O)} (Hh : D.states.Indistinguishable h h')
    (Ha : D.segments.Indistinguishable a a') : D.states.Indistinguishable (h ++ a) (h' ++ a') := by
  show ∀ w : List (ι × S × O), D.prob (h ++ a ++ w) = D.prob (h' ++ a' ++ w)
  intro w
  -- `h` replaced by `h'` with the continuation `a ++ w`, then `a` by `a'` in the context `(h', w)`
  have h1 : D.prob (h ++ (a ++ w)) = D.prob (h' ++ (a ++ w)) := Hh (a ++ w)
  have h2 : D.prob (h' ++ a ++ w) = D.prob (h' ++ a' ++ w) := Ha (h', w)
  calc D.prob (h ++ a ++ w) = D.prob (h ++ (a ++ w)) := by rw [List.append_assoc]
    _ = D.prob (h' ++ (a ++ w)) := h1
    _ = D.prob (h' ++ a ++ w) := by rw [List.append_assoc]
    _ = D.prob (h' ++ a' ++ w) := h2

/-- What exists of the operations: the recorded sequences up to indistinguishability. -/
def Operation : Type _ := D.segments.Physical

/-- The composition of two operations: first the one, then the other. -/
def Operation.comp : D.Operation → D.Operation → D.Operation :=
  Quotient.map₂ (fun a b => a ++ b) (fun _ _ ha _ _ hb => D.segments_append ha hb)

/-- The operation of doing nothing. -/
def Operation.id : D.Operation := D.segments.toPhysical []

theorem Operation.comp_toPhysical (a b : List (ι × S × O)) :
    Operation.comp D (D.segments.toPhysical a) (D.segments.toPhysical b) =
      D.segments.toPhysical (a ++ b) :=
  rfl

/-- What exists of the operations is a monoid. -/
theorem Operation.comp_assoc (x y z : D.Operation) :
    Operation.comp D (Operation.comp D x y) z = Operation.comp D x (Operation.comp D y z) := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep (s := D.segments.setoid) x
  obtain ⟨b, rfl⟩ := Quotient.exists_rep (s := D.segments.setoid) y
  obtain ⟨c, rfl⟩ := Quotient.exists_rep (s := D.segments.setoid) z
  show D.segments.toPhysical (a ++ b ++ c) = D.segments.toPhysical (a ++ (b ++ c))
  rw [List.append_assoc]

theorem Operation.id_comp (x : D.Operation) : Operation.comp D (Operation.id D) x = x := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep (s := D.segments.setoid) x
  show D.segments.toPhysical ([] ++ a) = D.segments.toPhysical a
  rw [List.nil_append]

theorem Operation.comp_id (x : D.Operation) : Operation.comp D x (Operation.id D) = x := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep (s := D.segments.setoid) x
  show D.segments.toPhysical (a ++ []) = D.segments.toPhysical a
  rw [List.append_nil]

/-- The probability of an operation. -/
def Operation.prob : D.Operation → ℝ :=
  Quotient.lift D.prob (fun _ _ H => D.segments_prob_eq H)

/-- The state after an operation: what exists of the operations acts on what exists of the states. -/
def Operation.act : D.states.Physical → D.Operation → D.states.Physical :=
  Quotient.map₂ (fun h a => h ++ a) (fun _ _ hh _ _ ha => D.states_segments hh ha)

theorem Operation.act_comp (σ : D.states.Physical) (x y : D.Operation) :
    Operation.act D σ (Operation.comp D x y) = Operation.act D (Operation.act D σ x) y := by
  obtain ⟨h, rfl⟩ := Quotient.exists_rep (s := D.states.setoid) σ
  obtain ⟨a, rfl⟩ := Quotient.exists_rep (s := D.segments.setoid) x
  obtain ⟨b, rfl⟩ := Quotient.exists_rep (s := D.segments.setoid) y
  show D.states.toPhysical (h ++ (a ++ b)) = D.states.toPhysical (h ++ a ++ b)
  rw [List.append_assoc]

theorem Operation.act_id (σ : D.states.Physical) : Operation.act D σ (Operation.id D) = σ := by
  obtain ⟨h, rfl⟩ := Quotient.exists_rep (s := D.states.setoid) σ
  show D.states.toPhysical (h ++ []) = D.states.toPhysical h
  rw [List.append_nil]

/-- The probability of the operation of a recorded sequence is the probability of the sequence. -/
theorem Operation.prob_toPhysical (a : List (ι × S × O)) :
    Operation.prob D (D.segments.toPhysical a) = D.prob a :=
  rfl

/-- The state after the operation of a recorded sequence is the state of the history followed by it. -/
theorem Operation.act_toPhysical (h a : List (ι × S × O)) :
    Operation.act D (D.states.toPhysical h) (D.segments.toPhysical a) =
      D.states.toPhysical (h ++ a) :=
  rfl

/-- What exists of the operations is a monoid: the product `x * y` is first `x`, then `y`, and the unit
is the operation of doing nothing. -/
instance instMonoidOperation : Monoid D.Operation where
  mul := Operation.comp D
  mul_assoc := Operation.comp_assoc D
  one := Operation.id D
  one_mul := Operation.id_comp D
  mul_one := Operation.comp_id D

theorem Operation.mul_def (x y : D.Operation) : x * y = Operation.comp D x y :=
  rfl

theorem Operation.one_def : (1 : D.Operation) = Operation.id D :=
  rfl

/-- The monoid acts on what exists of the states from the right, by `Operation.act`: the state after
`x * y` is the state after `x`, then after `y`. As a monoid action in the usual left form this is the
action of the opposite monoid, `op x • σ = Operation.act D σ x`. -/
instance instMulActionOperation : MulAction D.Operationᵐᵒᵖ D.states.Physical where
  smul x σ := Operation.act D σ x.unop
  one_smul σ := Operation.act_id D σ
  mul_smul x y σ := Operation.act_comp D σ y.unop x.unop

theorem Operation.op_smul (x : D.Operation) (σ : D.states.Physical) :
    MulOpposite.op x • σ = Operation.act D σ x :=
  rfl

theorem Operation.act_mul (σ : D.states.Physical) (x y : D.Operation) :
    Operation.act D σ (x * y) = Operation.act D (Operation.act D σ x) y :=
  Operation.act_comp D σ x y

theorem Operation.act_one (σ : D.states.Physical) : Operation.act D σ 1 = σ :=
  Operation.act_id D σ

/-! ### The same things in another description -/

/-- A translation of the recorded operations of one description into sequences of recorded operations
of another, participant by participant. Sequences are translated operation by operation, so that what
follows what is kept. -/
def translate {S' : Type v} {O' : Type w} (f : S × O → List (S' × O')) (h : List (ι × S × O)) :
    List (ι × S' × O') :=
  h.flatMap fun x => (f x.2).map fun y => (x.1, y)

theorem translate_nil {S' : Type v} {O' : Type w} (f : S × O → List (S' × O')) :
    translate f ([] : List (ι × S × O)) = [] :=
  rfl

theorem translate_cons {S' : Type v} {O' : Type w} (f : S × O → List (S' × O'))
    (x : ι × S × O) (h : List (ι × S × O)) :
    translate f (x :: h) = (f x.2).map (fun y => (x.1, y)) ++ translate f h :=
  rfl

theorem translate_append {S' : Type v} {O' : Type w} (f : S × O → List (S' × O'))
    (h w : List (ι × S × O)) : translate f (h ++ w) = translate f h ++ translate f w := by
  induction h with
  | nil => rfl
  | cons x t ih =>
    rw [List.cons_append, translate_cons, translate_cons, ih, List.append_assoc]

/-- The translation of every operation into itself. -/
theorem translate_self (h : List (ι × S × O)) : translate (fun x => [x]) h = h := by
  induction h with
  | nil => rfl
  | cons x t ih =>
    simp only [translate_cons, ih, List.map_cons, List.map_nil, List.singleton_append,
      List.cons_append, List.nil_append, Prod.mk.eta]

/-- The translation of the operations of one participant, given by its settings and readings. -/
theorem translate_map {S' : Type v} {O' : Type w} (g : S × O → List (S' × O')) (p : ι)
    (l : List (S × O)) :
    translate g (l.map fun y => (p, y)) = (l.flatMap g).map fun z => (p, z) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    simp only [List.map_cons, translate_cons, ih, List.flatMap_cons, List.map_append]

/-- Two translations in a row are one translation. -/
theorem translate_translate {S' S'' : Type v} {O' O'' : Type w} [Fintype O']
    (f : S × O → List (S' × O')) (g : S' × O' → List (S'' × O'')) (l : List (ι × S × O)) :
    translate g (translate f l) = translate (fun a => (f a).flatMap g) l := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [translate_cons, translate_append, translate_map, ih]

/-- `D'` reproduces `D`: there is a translation of the operations of `D` into those of `D'` under which
every recorded sequence keeps its probability. -/
def Reproduces {S' : Type v} {O' : Type w} [Fintype O'] (D' : Description ι S' O')
    (D : Description ι S O) : Prop :=
  ∃ f : S × O → List (S' × O'), ∀ h : List (ι × S × O), D.prob h = D'.prob (translate f h)

/-- A translation that keeps the probability of every record keeps what can follow what. -/
theorem canFollow_translate {S' : Type v} {O' : Type w} [Fintype O'] (D' : Description ι S' O')
    {f : S × O → List (S' × O')} (hf : ∀ h : List (ι × S × O), D.prob h = D'.prob (translate f h))
    (h w : List (ι × S × O)) :
    D.CanFollow h w ↔ D'.CanFollow (translate f h) (translate f w) := by
  show D.prob (h ++ w) ≠ 0 ↔ D'.prob (translate f h ++ translate f w) ≠ 0
  rw [hf (h ++ w), translate_append]

/-- A translation that keeps the probability of every record carries states that are the same in the
description `D'` back to states that are the same in `D`. -/
theorem states_of_translate {S' : Type v} {O' : Type w} [Fintype O'] (D' : Description ι S' O')
    {f : S × O → List (S' × O')} (hf : ∀ h : List (ι × S × O), D.prob h = D'.prob (translate f h))
    {h h' : List (ι × S × O)}
    (H : D'.states.Indistinguishable (translate f h) (translate f h')) :
    D.states.Indistinguishable h h' := by
  show ∀ w : List (ι × S × O), D.prob (h ++ w) = D.prob (h' ++ w)
  intro w
  rw [hf (h ++ w), hf (h' ++ w), translate_append, translate_append]
  exact H (translate f w)

/-- A translation that keeps the probability of every record carries sequences that are the same in the
description `D'` back to sequences that are the same in `D`: translating two steps at once and
translating them one by one and joining give the same records with the same probabilities
(`translate_append`), so sameness can be decided in either description. -/
theorem segments_of_translate {S' : Type v} {O' : Type w} [Fintype O'] (D' : Description ι S' O')
    {f : S × O → List (S' × O')} (hf : ∀ h : List (ι × S × O), D.prob h = D'.prob (translate f h))
    {a a' : List (ι × S × O)}
    (H : D'.segments.Indistinguishable (translate f a) (translate f a')) :
    D.segments.Indistinguishable a a' := by
  show ∀ c : List (ι × S × O) × List (ι × S × O),
    D.prob (c.1 ++ a ++ c.2) = D.prob (c.1 ++ a' ++ c.2)
  rintro ⟨u, w⟩
  -- the context `(u, w)` of `D` is translated into the context `(translate f u, translate f w)` of `D'`
  have h1 : D'.prob (translate f u ++ translate f a ++ translate f w) =
      D'.prob (translate f u ++ translate f a' ++ translate f w) := H (translate f u, translate f w)
  show D.prob (u ++ a ++ w) = D.prob (u ++ a' ++ w)
  rw [hf (u ++ a ++ w), hf (u ++ a' ++ w), translate_append, translate_append, translate_append,
    translate_append]
  exact h1

/-- Two descriptions are equivalent when each reproduces the other: a translation in both directions
that keeps what follows what and the probability of every record. -/
def Equivalent {S' : Type v} {O' : Type w} [Fintype O'] (D : Description ι S O)
    (D' : Description ι S' O') : Prop :=
  D'.Reproduces D ∧ D.Reproduces D'

/-- A description is equivalent to itself. -/
theorem Equivalent.refl : D.Equivalent D :=
  ⟨⟨fun x => [x], fun h => by rw [translate_self]⟩, ⟨fun x => [x], fun h => by rw [translate_self]⟩⟩

/-- Equivalence does not depend on the side from which it is read. -/
theorem Equivalent.symm {S' : Type v} {O' : Type w} [Fintype O'] {D₁ : Description ι S O}
    {D₂ : Description ι S' O'} (h : D₁.Equivalent D₂) : D₂.Equivalent D₁ :=
  ⟨h.2, h.1⟩

/-- Reproduction can be carried through a third description. -/
theorem Reproduces.trans {S' S'' : Type v} {O' O'' : Type w} [Fintype O'] [Fintype O'']
    {D₁ : Description ι S O} {D₂ : Description ι S' O'} {D₃ : Description ι S'' O''}
    (h : D₂.Reproduces D₁) (h' : D₃.Reproduces D₂) : D₃.Reproduces D₁ := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  exact ⟨fun a => (f a).flatMap g, fun l => by
    rw [hf l, hg (translate f l), translate_translate]⟩

/-- Equivalence can be carried through a third description. -/
theorem Equivalent.trans {S' S'' : Type v} {O' O'' : Type w} [Fintype O'] [Fintype O'']
    {D₁ : Description ι S O} {D₂ : Description ι S' O'} {D₃ : Description ι S'' O''}
    (h : D₁.Equivalent D₂) (h' : D₂.Equivalent D₃) : D₁.Equivalent D₃ :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

/-- The rows of the table of a description: for each history the probabilities of its continuations. -/
def row (h : List (ι × S × O)) : List (ι × S × O) → ℝ :=
  fun w => D.prob (h ++ w)

/-- The rank of the table of a description: the dimension of the space that its rows span. It is the
dimension of the smallest linear description of the same records. -/
noncomputable def rank : Cardinal :=
  Module.rank ℝ (Submodule.span ℝ (Set.range D.row))

/-- A description that another reproduces has at most the rank of that other. -/
theorem rank_le_of_reproduces {S' : Type v} {O' : Type w} [Fintype O'] (D' : Description ι S' O')
    (h : D'.Reproduces D) : D.rank ≤ D'.rank := by
  obtain ⟨f, hf⟩ := h
  have hrow : ∀ l : List (ι × S × O),
      LinearMap.funLeft ℝ ℝ (translate f) (D'.row (translate f l)) = D.row l := by
    intro l
    funext w
    rw [LinearMap.funLeft_apply]
    show D'.prob (translate f l ++ translate f w) = D.prob (l ++ w)
    rw [← translate_append, ← hf]
  have hle : Submodule.span ℝ (Set.range D.row) ≤
      (Submodule.span ℝ (Set.range D'.row)).map (LinearMap.funLeft ℝ ℝ (translate f)) := by
    rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_map]
    exact ⟨D'.row (translate f l), Submodule.subset_span (Set.mem_range_self _), hrow l⟩
  unfold Description.rank
  exact (Submodule.rank_mono hle).trans (rank_map_le _ _)

/-- Equivalent descriptions have the same rank: the rank belongs to the things, not to the names. -/
theorem rank_eq_of_equivalent {S' : Type v} {O' : Type w} [Fintype O'] (D' : Description ι S' O')
    (h : D.Equivalent D') : D.rank = D'.rank :=
  le_antisymm (D.rank_le_of_reproduces D' h.1) (D'.rank_le_of_reproduces D h.2)

/-! ### A2: physical facts -/

/-- The exchange of two participants preserves the probability of every recorded sequence. -/
def ExchangeInvariant [DecidableEq ι] (a b : ι) : Prop :=
  ∀ h, D.prob (exchange a b h) = D.prob h

/-- **A2 (physical facts).** Two participants that are indistinguishable as detectors can be exchanged:
when their roles are exchanged together with their settings and readings, the probability of every
event is preserved. -/
def A2 [DecidableEq ι] : Prop :=
  ∀ a b : ι, D.detectors.Indistinguishable a b → D.ExchangeInvariant a b

/-- Under an exchange of two participants that preserves the probabilities, exchanged histories of the
same state are the same state. -/
theorem ExchangeInvariant.states_exchange [DecidableEq ι] {a b : ι} (hinv : D.ExchangeInvariant a b)
    {h h' : List (ι × S × O)} (H : D.states.Indistinguishable h h') :
    D.states.Indistinguishable (exchange a b h) (exchange a b h') := by
  have hinv' : ∀ l, D.prob (exchange a b l) = D.prob l := hinv
  show ∀ w : List (ι × S × O), D.prob (exchange a b h ++ w) = D.prob (exchange a b h' ++ w)
  intro w
  have e1 : exchange a b h ++ w = exchange a b (h ++ exchange a b w) := by
    rw [exchange_append, exchange_exchange]
  have e2 : exchange a b h' ++ w = exchange a b (h' ++ exchange a b w) := by
    rw [exchange_append, exchange_exchange]
  rw [e1, e2, hinv', hinv']
  exact H (exchange a b w)

end Description

end ClosedDescription
