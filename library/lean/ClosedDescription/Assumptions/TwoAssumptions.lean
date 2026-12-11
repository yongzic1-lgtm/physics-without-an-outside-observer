import Mathlib
import ClosedDescription.Assumptions.Assumptions
import ClosedDescription.Unit.Pairing
import ClosedDescription.Unit.Uniqueness

/-!
# The two assumptions: A1 the domain, A2 the constraint on it

Everything rests on two assumptions. A description returns the probability `p_b(C[x])` of the outcome
`b` of a measurement `C` on each of its elements `x`, such as a state, a relation or a history. (For a
kind of element, `Kind`, a context `c` is the measurement with its outcome, and `p_b(C[x])` is
`K.prob c x`.)

* **A1 (existence).** What exists is what some outcome probability depends on:
  `x = y ⟺ p_b(C[x]) = p_b(C[y])` for all `C` and `b`.
* **A2 (physical fact).** A physical fact is what is the same for every system, whichever is the
  detector: `p_{gb}((gC)[gx]) = p_b(C[x])` for all `g`. Here `g` changes the detector, with its
  measurements and outcomes, to another system of the same kind: a second system in any state and
  frame, the system itself as it was earlier, or the system in place of its detector.
* **A1 gives the domain of the facts and A2 the constraint on it.** For an unknown `x` they read: `x`
  has no component on which no outcome probability depends, and `g x = x`.

What is proved. `Kind.A1` is the property of a kind that its elements are a domain. The elements of
any kind up to indistinguishability form a domain (`Kind.domain`), and everything in it obeys A1
(`Kind.domain_A1`). `Kind.Changes.A2` is one constraint on a family of changes, for all `g`: under it
every change is an exchange, carries what exists to what exists and acts on the domain, where the
constraint holds again (`Kind.Changes.toDomain`); the exchanges form a group, and what the changes keep
is a fact. One participant of a closed description in place of another is one such change, and
`Description.A2` is the constraint for it (`Description.exchangeInvariant_iff_A2`). A change of frame
that keeps a pair satisfies the constraint with no hypothesis (`PairState.frameChanges_A2`).

Thing: a closed description (no thing yet): its elements, its measurements with their outcomes, the changes of the detector.
Unknown: none.
Uses: `Kind`, `Kind.Indistinguishable`, `Kind.Physical`, `Kind.Exchange`, `Kind.IsFact`, `Description` (the first module); for the last two stages `PairState.description`, `Instrument.conj`.
Gives: `Kind.A1`, `Kind.domain`, `Kind.domain_A1`; `Kind.Changes`, `Kind.Changes.A2`, `Kind.Changes.toDomain`; `Kind.Changes.Fixed`, `Kind.Changes.Keeps`; `Description.swapChanges`, `Description.exchangeInvariant_iff_A2`; `PairState.frameChanges`, `PairState.frameChanges_A2`.
-/

namespace ClosedDescription

universe u v w

/-! ## A1: the domain, and everything in it obeys A1 -/

namespace Kind

variable {X : Type u} (K : Kind.{u, v} X)

/-- **A1 (existence): the domain.** The elements of the kind are a domain: two of them to which every
measurement gives the same outcome probabilities are identical. -/
def A1 : Prop := ∀ x y : X, K.Indistinguishable x y → x = y

/-- **The domain of a kind**: what exists of it, with the same measurements and outcomes. -/
def domain : Kind.{u, v} K.Physical where
  Context := K.Context
  prob c := IsPhysical.lift K (K.prob_isPhysical c)

/-- **The displayed equation of the first assumption.** A kind obeys A1 exactly when two of its
elements are identical precisely when every measurement gives them the same outcome probability. -/
theorem A1_iff : K.A1 ↔ ∀ x y : X, x = y ↔ ∀ c : K.Context, K.prob c x = K.prob c y := by
  constructor
  · intro h x y
    constructor
    · rintro rfl c
      rfl
    · intro hc
      exact h x y hc
  · intro h x y hxy
    exact (h x y).2 hxy

/-- Every thing of what exists is an element of the kind, read up to indistinguishability. -/
theorem toPhysical_surjective : Function.Surjective K.toPhysical :=
  Quotient.mk_surjective

/-- In the domain an element has the outcome probabilities of every element that it is. -/
theorem domain_prob (c : K.Context) (x : X) : K.domain.prob c (K.toPhysical x) = K.prob c x :=
  rfl

/-- Two elements are indistinguishable in the domain exactly when they are indistinguishable. -/
theorem domain_indistinguishable_iff (x y : X) :
    K.domain.Indistinguishable (K.toPhysical x) (K.toPhysical y) ↔ K.Indistinguishable x y :=
  Iff.rfl

/-- **Everything in the domain obeys A1.** -/
theorem domain_A1 : K.domain.A1 := fun a b h => K.physical_ext a b h

/-- **A kind obeys A1 exactly when nothing in it is identified**: when it is its own domain. -/
theorem A1_iff_injective : K.A1 ↔ Function.Injective K.toPhysical :=
  ⟨fun h x y hxy => h x y ((K.toPhysical_eq_iff x y).1 hxy),
    fun h x y hxy => h ((K.toPhysical_eq_iff x y).2 hxy)⟩

/-- On a domain every element is one thing of what exists and every thing of what exists is one
element. -/
theorem toPhysical_bijective (h : K.A1) : Function.Bijective K.toPhysical :=
  ⟨K.A1_iff_injective.1 h, K.toPhysical_surjective⟩

/-- **The domain of a domain is that domain.** -/
theorem domain_toPhysical_bijective : Function.Bijective K.domain.toPhysical :=
  K.domain.toPhysical_bijective K.domain_A1

/-- **In a domain every quantity is a function of what exists.** -/
theorem isPhysical_of_A1 : K.A1 → ∀ {α} (f : X → α), K.IsPhysical f := by
  intro h α f x y hxy
  rw [h x y hxy]

/-- **Two elements of a domain that give no response are one element.** -/
theorem NoResponse.eq_of_A1 (h : K.A1) {vacant : K.Context → ℝ} {x y : X}
    (hx : K.NoResponse vacant x) (hy : K.NoResponse vacant y) : x = y :=
  h x y (NoResponse.indistinguishable K hx hy)

/-- Two elements that give no response are one thing of what exists. -/
theorem NoResponse.toPhysical_eq {vacant : K.Context → ℝ} {x y : X}
    (hx : K.NoResponse vacant x) (hy : K.NoResponse vacant y) : K.toPhysical x = K.toPhysical y :=
  (K.toPhysical_eq_iff x y).2 (NoResponse.indistinguishable K hx hy)

/-- In the domain two things that give no response are one. -/
theorem domain_noResponse_eq {vacant : K.Context → ℝ} {a b : K.Physical}
    (ha : K.domain.NoResponse vacant a) (hb : K.domain.NoResponse vacant b) : a = b :=
  NoResponse.eq_of_A1 K.domain K.domain_A1 ha hb

end Kind

/-! ### The domains of the kinds of a closed description

* The laws: the descriptions themselves; they are a domain (`Description.laws_A1`): a description is
  its table.
* The segments: their domain is `D.Operation`, by definition (`Description.operation_eq_physical`),
  the monoid of the operations with its probability and its action on the states.
* The recorded operations: their domain `D.operations.Physical` sits in `D.Operation` as the sequences
  of length one (`Description.Operation.ofSingle_injective`).
* The states: their domain is `D.states.Physical`, on which `D.Operation` acts
  (`Description.Operation.act`); it has no other name.
* The settings: their domain is `D.settings.Physical`; it has no other name.
* The detectors: their domain is `D.detectors.Physical`; `Description.A2` exchanges two participants
  that are one element of it (`Description.A2_iff_detectors`). -/

namespace Description

variable {ι : Type u} {S : Type v} {O : Type w} [Fintype O]

/-- **The laws are a domain.** Two descriptions with the same participants, settings and readings
that no record tells apart are one description: a description is its table. -/
theorem laws_A1 : (laws (ι := ι) (S := S) (O := O)).A1 :=
  fun D₁ D₂ h => (laws_indistinguishable_iff D₁ D₂).1 h

variable (D : Description ι S O)

/-- **The domain of the segments is `D.Operation`.** -/
theorem operation_eq_physical : D.Operation = D.segments.Physical :=
  rfl

/-- What exists of a recorded operation, as an operation: the sequence of length one. -/
def Operation.ofSingle : D.operations.Physical → D.Operation :=
  Kind.IsPhysical.lift D.operations (f := fun a => D.segments.toPhysical [a])
    (fun a b h => (D.segments.toPhysical_eq_iff [a] [b]).2 ((D.operations_iff_segments a b).1 h))

theorem Operation.ofSingle_toPhysical (a : ι × S × O) :
    Operation.ofSingle D (D.operations.toPhysical a) = D.segments.toPhysical [a] :=
  rfl

/-- The domain of the recorded operations sits in the domain of the segments. -/
theorem Operation.ofSingle_injective : Function.Injective (Operation.ofSingle D) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := D.operations.toPhysical_surjective x
  obtain ⟨b, rfl⟩ := D.operations.toPhysical_surjective y
  have h : D.segments.Indistinguishable [a] [b] := (D.segments.toPhysical_eq_iff [a] [b]).1 hxy
  exact (D.operations.toPhysical_eq_iff a b).2 ((D.operations_iff_segments a b).2 h)

/-- `Description.A2` in the domain of the detectors: two participants that are one element of it can
be exchanged. -/
theorem A2_iff_detectors [DecidableEq ι] :
    D.A2 ↔ ∀ a b : ι, D.detectors.toPhysical a = D.detectors.toPhysical b → D.ExchangeInvariant a b :=
  ⟨fun h a b hab => h a b ((D.detectors.toPhysical_eq_iff a b).1 hab),
    fun h a b hab => h a b ((D.detectors.toPhysical_eq_iff a b).2 hab)⟩

end Description

/-! ## A2: one constraint, for all changes; its object is the domain -/

namespace Kind

variable {X : Type u} (K : Kind.{u, v} X)

/-- A family of changes of the detector on a kind: each `g` acts on the elements and on the
measurements with their outcomes. -/
structure Changes (G : Type w) where
  /-- the change of the elements -/
  onThings : G → X ≃ X
  /-- the change of the measurements with their outcomes -/
  onContexts : G → K.Context ≃ K.Context

/-- A bijection of the elements that keeps indistinguishability both ways acts on what exists. -/
def physicalEquiv (e : X ≃ X)
    (he : ∀ x y, K.Indistinguishable (e x) (e y) ↔ K.Indistinguishable x y) :
    K.Physical ≃ K.Physical where
  toFun := IsPhysical.lift K (f := fun x => K.toPhysical (e x))
    (fun x y hxy => (K.toPhysical_eq_iff (e x) (e y)).2 ((he x y).2 hxy))
  invFun := IsPhysical.lift K (f := fun x => K.toPhysical (e.symm x))
    (fun x y hxy => (K.toPhysical_eq_iff (e.symm x) (e.symm y)).2
      ((he (e.symm x) (e.symm y)).1 (by simpa only [Equiv.apply_symm_apply] using hxy)))
  left_inv a := by
    obtain ⟨x, rfl⟩ := K.toPhysical_surjective a
    show K.toPhysical (e.symm (e x)) = K.toPhysical x
    rw [Equiv.symm_apply_apply]
  right_inv a := by
    obtain ⟨x, rfl⟩ := K.toPhysical_surjective a
    show K.toPhysical (e (e.symm x)) = K.toPhysical x
    rw [Equiv.apply_symm_apply]

theorem physicalEquiv_toPhysical (e : X ≃ X)
    (he : ∀ x y, K.Indistinguishable (e x) (e y) ↔ K.Indistinguishable x y) (x : X) :
    K.physicalEquiv e he (K.toPhysical x) = K.toPhysical (e x) :=
  rfl

/-- The identity exchange. -/
def Exchange.refl : K.Exchange where
  onThings := Equiv.refl X
  onContexts := Equiv.refl K.Context
  keeps _ _ := rfl

/-- The family of all exchanges of a kind, each acting by itself. -/
def Exchange.changes : K.Changes K.Exchange where
  onThings e := e.onThings
  onContexts e := e.onContexts

section Changes

variable {K}

/-- **A2 (physical fact): the constraint.** Every change keeps every outcome probability:
`p_{gb}((gC)[gx]) = p_b(C[x])` for all `g`. -/
def Changes.A2 {G : Type w} (Γ : K.Changes G) : Prop :=
  ∀ (g : G) (c : K.Context) (x : X), K.prob (Γ.onContexts g c) (Γ.onThings g x) = K.prob c x

/-- A physical fact among the elements: an element that every change keeps (`g x = x`). -/
def Changes.Fixed {G : Type w} (Γ : K.Changes G) (x : X) : Prop := ∀ g : G, Γ.onThings g x = x

/-- A physical fact among the quantities: a quantity that every change keeps. -/
def Changes.Keeps {G : Type w} (Γ : K.Changes G) {α : Type*} (f : X → α) : Prop :=
  ∀ (g : G) (x : X), f (Γ.onThings g x) = f x

/-- What the changes make of an element. -/
def Changes.reach {G : Type w} (Γ : K.Changes G) (x : X) : Set X := Set.range fun g => Γ.onThings g x

/-- **The constraint says that every change is an exchange** (`Kind.Exchange`). -/
theorem Changes.A2_iff_exchange {G : Type w} (Γ : K.Changes G) :
    Γ.A2 ↔ ∀ g, ∃ e : K.Exchange, e.onThings = Γ.onThings g ∧ e.onContexts = Γ.onContexts g := by
  constructor
  · intro h g
    exact ⟨⟨Γ.onThings g, Γ.onContexts g, h g⟩, rfl, rfl⟩
  · intro H g c x
    obtain ⟨e, h₁, h₂⟩ := H g
    rw [← h₁, ← h₂]
    exact e.keeps c x

/-- Under the constraint each change is an exchange. -/
def Changes.toExchange {G : Type w} {Γ : K.Changes G} (h : Γ.A2) (g : G) : K.Exchange :=
  ⟨Γ.onThings g, Γ.onContexts g, h g⟩

/-- **The object of A2 is the domain.** Under the constraint a change carries what exists to what
exists, both ways. -/
theorem Changes.indistinguishable_iff {G : Type w} (Γ : K.Changes G) :
    Γ.A2 → ∀ g x y, K.Indistinguishable (Γ.onThings g x) (Γ.onThings g y) ↔ K.Indistinguishable x y := by
  intro h g x y
  constructor
  · intro hxy c
    calc K.prob c x = K.prob (Γ.onContexts g c) (Γ.onThings g x) := (h g c x).symm
      _ = K.prob (Γ.onContexts g c) (Γ.onThings g y) := hxy _
      _ = K.prob c y := h g c y
  · intro hxy
    exact Exchange.indistinguishable K (Changes.toExchange h g) hxy

/-- **Under the constraint the family acts on the domain**, with the same action on the measurements. -/
def Changes.toDomain {G : Type w} (Γ : K.Changes G) (h : Γ.A2) : K.domain.Changes G where
  onThings g := K.physicalEquiv (Γ.onThings g) (Γ.indistinguishable_iff h g)
  onContexts := Γ.onContexts

theorem Changes.toDomain_onThings {G : Type w} (Γ : K.Changes G) (h : Γ.A2) (g : G) (x : X) :
    (Γ.toDomain h).onThings g (K.toPhysical x) = K.toPhysical (Γ.onThings g x) :=
  rfl

theorem Changes.toDomain_onContexts {G : Type w} (Γ : K.Changes G) (h : Γ.A2) (g : G)
    (c : K.Context) : (Γ.toDomain h).onContexts g c = Γ.onContexts g c :=
  rfl

/-- **The constraint holds on the domain.** -/
theorem Changes.toDomain_A2 {G : Type w} (Γ : K.Changes G) (h : Γ.A2) : (Γ.toDomain h).A2 := by
  intro g c a
  obtain ⟨x, rfl⟩ := K.toPhysical_surjective a
  exact h g c x

/-- The inverse of an exchange. -/
def Exchange.symm (e : K.Exchange) : K.Exchange where
  onThings := e.onThings.symm
  onContexts := e.onContexts.symm
  keeps c x := by
    have h := e.keeps (e.onContexts.symm c) (e.onThings.symm x)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h.symm

/-- First the one exchange, then the other. -/
def Exchange.trans (e f : K.Exchange) : K.Exchange where
  onThings := e.onThings.trans f.onThings
  onContexts := e.onContexts.trans f.onContexts
  keeps c x := by
    rw [Equiv.trans_apply, Equiv.trans_apply, f.keeps, e.keeps]

theorem Exchange.refl_onThings : (Exchange.refl K).onThings = Equiv.refl X :=
  rfl

theorem Exchange.refl_onContexts : (Exchange.refl K).onContexts = Equiv.refl K.Context :=
  rfl

/-- The inverse exchange has the inverse maps. -/
theorem Exchange.symm_onThings (e : K.Exchange) : e.symm.onThings = e.onThings.symm :=
  rfl

theorem Exchange.symm_onContexts (e : K.Exchange) : e.symm.onContexts = e.onContexts.symm :=
  rfl

/-- The composed exchange has the composed maps. -/
theorem Exchange.trans_onThings (e f : K.Exchange) :
    (e.trans f).onThings = e.onThings.trans f.onThings :=
  rfl

theorem Exchange.trans_onContexts (e f : K.Exchange) :
    (e.trans f).onContexts = e.onContexts.trans f.onContexts :=
  rfl

/-- Two exchanges with the same maps are one exchange. -/
theorem Exchange.ext {e f : K.Exchange} (h₁ : e.onThings = f.onThings)
    (h₂ : e.onContexts = f.onContexts) : e = f := by
  obtain ⟨a, b, hk⟩ := e
  obtain ⟨a', b', hk'⟩ := f
  change a = a' at h₁
  change b = b' at h₂
  subst h₁
  subst h₂
  rfl

/-- The product of two exchanges: `e * f` is first `f`, then `e`. -/
instance instMulExchange : Mul K.Exchange :=
  ⟨fun e f => f.trans e⟩

/-- The unit: the identity exchange. -/
instance instOneExchange : One K.Exchange :=
  ⟨Exchange.refl K⟩

/-- The inverse exchange. -/
instance instInvExchange : Inv K.Exchange :=
  ⟨Exchange.symm⟩

theorem Exchange.mul_onThings (e f : K.Exchange) : (e * f).onThings = f.onThings.trans e.onThings :=
  rfl

theorem Exchange.mul_onContexts (e f : K.Exchange) :
    (e * f).onContexts = f.onContexts.trans e.onContexts :=
  rfl

theorem Exchange.one_onThings : (1 : K.Exchange).onThings = Equiv.refl X :=
  rfl

theorem Exchange.one_onContexts : (1 : K.Exchange).onContexts = Equiv.refl K.Context :=
  rfl

theorem Exchange.inv_onThings (e : K.Exchange) : e⁻¹.onThings = e.onThings.symm :=
  rfl

theorem Exchange.inv_onContexts (e : K.Exchange) : e⁻¹.onContexts = e.onContexts.symm :=
  rfl

/-- **The exchanges form a group.** -/
instance instGroupExchange : Group K.Exchange :=
  Group.ofLeftAxioms
    (fun a b c => Exchange.ext
      (by simp only [Exchange.mul_onThings, Equiv.trans_assoc])
      (by simp only [Exchange.mul_onContexts, Equiv.trans_assoc]))
    (fun a => Exchange.ext
      (by simp only [Exchange.mul_onThings, Exchange.one_onThings, Equiv.trans_refl])
      (by simp only [Exchange.mul_onContexts, Exchange.one_onContexts, Equiv.trans_refl]))
    (fun a => Exchange.ext
      (by simp only [Exchange.mul_onThings, Exchange.inv_onThings, Exchange.one_onThings,
        Equiv.self_trans_symm])
      (by simp only [Exchange.mul_onContexts, Exchange.inv_onContexts, Exchange.one_onContexts,
        Equiv.self_trans_symm]))

end Changes

end Kind

/-! ## The facts -/

namespace Kind

variable {X : Type u} (K : Kind.{u, v} X)

/-- The family of all exchanges satisfies the constraint. -/
theorem Exchange.changes_A2 : (Exchange.changes K).A2 :=
  fun e c x => e.keeps c x

/-- The facts (`Kind.IsFact`) are what the family of all exchanges keeps. -/
theorem isFact_iff_keeps {α : Type*} (f : X → α) : K.IsFact f ↔ (Exchange.changes K).Keeps f :=
  Iff.rfl

section Facts

variable {K}

/-- **Under the constraint every fact (`Kind.IsFact`) is kept.** -/
theorem Changes.keeps_of_isFact {G : Type w} (Γ : K.Changes G) {α : Type*} {f : X → α} :
    Γ.A2 → K.IsFact f → Γ.Keeps f :=
  fun h hf g x => hf (Changes.toExchange h g) x

/-- A kept quantity is constant on what the changes make of an element. -/
theorem Changes.Keeps.eq_of_mem_reach {G : Type w} {Γ : K.Changes G} {α : Type*} {f : X → α}
    (hf : Γ.Keeps f) (x : X) : ∀ y ∈ Γ.reach x, f y = f x := by
  intro y hy
  obtain ⟨g, rfl⟩ := Set.mem_range.1 hy
  exact hf g x

/-- **A kept quantity that is physical is a function of what exists, and the changes of the domain
keep it.** -/
theorem Changes.Keeps.toDomain {G : Type w} {Γ : K.Changes G} (h : Γ.A2) {α : Type*} {f : X → α}
    (hf : K.IsPhysical f) (hk : Γ.Keeps f) : (Γ.toDomain h).Keeps (IsPhysical.lift K hf) := by
  intro g a
  obtain ⟨x, rfl⟩ := K.toPhysical_surjective a
  exact hk g x

/-- **A fact among the elements is a fact of the domain.** -/
theorem Changes.Fixed.toDomain {G : Type w} {Γ : K.Changes G} (h : Γ.A2) {x : X}
    (hx : Γ.Fixed x) : (Γ.toDomain h).Fixed (K.toPhysical x) := by
  intro g
  rw [Γ.toDomain_onThings h g x, hx g]

/-- **On a domain the two statements are one**: an element is a fact exactly when its image in what
exists is one. -/
theorem Changes.fixed_iff_toDomain_fixed (hK : K.A1) {G : Type w} {Γ : K.Changes G} (h : Γ.A2)
    (x : X) : Γ.Fixed x ↔ (Γ.toDomain h).Fixed (K.toPhysical x) := by
  constructor
  · exact Changes.Fixed.toDomain h
  · intro hx g
    apply hK
    rw [← K.toPhysical_eq_iff, ← Γ.toDomain_onThings h g x]
    exact hx g

end Facts

end Kind

/-! ## One participant in place of another: `Description.A2` is this constraint for one change -/

namespace Description

variable {ι : Type u} {S : Type v} {O : Type w} [Fintype O]

/-- The exchange of two participants is its own inverse. -/
theorem exchange_involutive [DecidableEq ι] (a b : ι) :
    Function.Involutive (exchange (S := S) (O := O) a b) :=
  exchange_exchange a b

/-- The exchange of two participants as a bijection of the recorded sequences, its own inverse. -/
def exchangeEquiv [DecidableEq ι] (a b : ι) : List (ι × S × O) ≃ List (ι × S × O) where
  toFun := exchange a b
  invFun := exchange a b
  left_inv := exchange_exchange a b
  right_inv := exchange_exchange a b

variable (D : Description ι S O)

/-- **One participant in place of another**: the participants `a` and `b` exchanged, with their
settings and readings, on the histories and on their continuations. -/
def swapChanges [DecidableEq ι] (a b : ι) : D.states.Changes Unit where
  onThings _ := exchangeEquiv a b
  onContexts _ := (exchangeEquiv a b : List (ι × S × O) ≃ List (ι × S × O))

theorem swapChanges_onThings [DecidableEq ι] (a b : ι) (h : List (ι × S × O)) :
    (D.swapChanges a b).onThings () h = exchange a b h :=
  rfl

/-- **Exchange invariance is the constraint for one change.** -/
theorem exchangeInvariant_iff_A2 [DecidableEq ι] (a b : ι) :
    D.ExchangeInvariant a b ↔ (D.swapChanges a b).A2 := by
  constructor
  · intro hinv
    show ∀ (_ : Unit) (w h : List (ι × S × O)),
      D.prob (exchange a b h ++ exchange a b w) = D.prob (h ++ w)
    intro _ w h
    rw [← exchange_append]
    exact hinv (h ++ w)
  · intro hA h
    have h1 : D.prob (exchange a b h ++ exchange a b []) = D.prob (h ++ []) :=
      hA () ([] : List (ι × S × O)) h
    rw [show exchange a b ([] : List (ι × S × O)) = [] from rfl, List.append_nil,
      List.append_nil] at h1
    exact h1

/-- **`Description.A2` is the constraint** for the changes 'one participant in place of another
of the same kind', where 'of the same kind' is decided by A1 on the detectors. -/
theorem A2_iff_swapChanges [DecidableEq ι] :
    D.A2 ↔ ∀ a b, D.detectors.Indistinguishable a b → (D.swapChanges a b).A2 :=
  ⟨fun h a b hab => (D.exchangeInvariant_iff_A2 a b).1 (h a b hab),
    fun h a b hab => (D.exchangeInvariant_iff_A2 a b).2 (h a b hab)⟩

end Description

namespace PairState

variable {n : ℕ}

/-- For the pair, the constraint for the exchange of its two participants gives reciprocity. -/
theorem reciprocal_of_swapChanges_A2 (Ω : PairState n) :
    ((Ω.description Bool).swapChanges Participant.first Participant.second).A2 → Ω.Reciprocal :=
  fun h => Ω.reciprocal_of_exchangeInvariant
    (((Ω.description Bool).exchangeInvariant_iff_A2 Participant.first Participant.second).2 h)

end PairState

/-! ## A change of frame, which every pair satisfies -/

open scoped Matrix

variable {n : ℕ}

/-- An instrument conjugated by `V` and then by `W`, with `W V = 1`, is the instrument itself. -/
theorem Instrument.conj_conj_of_mul_eq_one {O : Type} [Fintype O]
    {V W : Matrix (Fin n) (Fin n) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hW : W ∈ Matrix.unitaryGroup (Fin n) ℂ) (hWV : W * V = 1) (K : Instrument n O) :
    Instrument.conj hW (Instrument.conj hV K) = K := by
  apply Subtype.ext
  funext b
  rw [Instrument.conj_val, Instrument.conj_val]
  have e : Vᴴ * Wᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hWV, Matrix.conjTranspose_one]
  calc W * (V * K.1 b * Vᴴ) * Wᴴ = (W * V) * K.1 b * (Vᴴ * Wᴴ) := by simp only [Matrix.mul_assoc]
    _ = K.1 b := by rw [hWV, e, Matrix.one_mul, Matrix.mul_one]

namespace PairState

/-- The conjugate of a unitary is unitary. -/
theorem conjTranspose_mem_unitary {V : Matrix (Fin n) (Fin n) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) : Vᴴ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.1 hV

/-- The recorded sequences of the pair in the frame changed by the unitary `V`: every setting `K`
replaced by `V K Vᴴ`, the participants and the readings kept. -/
noncomputable def frameMap {V : Matrix (Fin n) (Fin n) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ)
    {O : Type} [Fintype O] (h : List (Participant × Instrument n O × O)) :
    List (Participant × Instrument n O × O) :=
  Description.translate (fun x => [(Instrument.conj hV x.1, x.2)]) h

theorem frameMap_cons {V : Matrix (Fin n) (Fin n) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ)
    {O : Type} [Fintype O] (p : Participant) (K : Instrument n O) (r : O)
    (h : List (Participant × Instrument n O × O)) :
    frameMap hV ((p, K, r) :: h) = (p, Instrument.conj hV K, r) :: frameMap hV h :=
  rfl

/-- The change of frame acts operation by operation. -/
theorem frameMap_append {V : Matrix (Fin n) (Fin n) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ)
    {O : Type} [Fintype O] (h w : List (Participant × Instrument n O × O)) :
    frameMap hV (h ++ w) = frameMap hV h ++ frameMap hV w :=
  Description.translate_append _ h w

/-- A change of frame by `V` followed by one by `W`, with `W V = 1`, gives every record back. -/
theorem frameMap_frameMap {V W : Matrix (Fin n) (Fin n) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hW : W ∈ Matrix.unitaryGroup (Fin n) ℂ) (hWV : W * V = 1) {O : Type} [Fintype O]
    (h : List (Participant × Instrument n O × O)) : frameMap hW (frameMap hV h) = h := by
  induction h with
  | nil => rfl
  | cons x t ih =>
    obtain ⟨p, K, r⟩ := x
    rw [frameMap_cons, frameMap_cons, ih, Instrument.conj_conj_of_mul_eq_one hV hW hWV]

/-- **The change of frame is a bijection of the recorded sequences**; its inverse is the change by
`Vᴴ`. -/
noncomputable def frameEquiv {V : Matrix (Fin n) (Fin n) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (O : Type) [Fintype O] :
    List (Participant × Instrument n O × O) ≃ List (Participant × Instrument n O × O) where
  toFun := frameMap hV
  invFun := frameMap (conjTranspose_mem_unitary hV)
  left_inv := frameMap_frameMap hV (conjTranspose_mem_unitary hV) (Matrix.mem_unitaryGroup_iff'.1 hV)
  right_inv := frameMap_frameMap (conjTranspose_mem_unitary hV) hV (Matrix.mem_unitaryGroup_iff.1 hV)

/-- **A change of frame that keeps the pair**: the unitaries `V` with `B = V B Vᵀ`, each acting on the
histories and on their continuations by the change of frame of every setting. -/
noncomputable def frameChanges (Ω : PairState n) (O : Type) [Fintype O] :
    (Ω.description O).states.Changes
      {V : Matrix (Fin n) (Fin n) ℂ // V ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ Ω.B = V * Ω.B * Vᵀ} where
  onThings g := frameEquiv g.2.1 O
  onContexts g := frameEquiv g.2.1 O

/-- **The constraint holds for every change of frame that keeps the pair**, with no hypothesis. -/
theorem frameChanges_A2 (Ω : PairState n) (O : Type) [Fintype O] : (Ω.frameChanges O).A2 := by
  rintro ⟨V, hV, hB⟩ (c : List (Participant × Instrument n O × O)) h
  show (Ω.description O).prob (frameMap hV h ++ frameMap hV c) = (Ω.description O).prob (h ++ c)
  rw [← frameMap_append]
  show (Ω.after (frameMap hV (h ++ c)) * (Ω.after (frameMap hV (h ++ c)))ᴴ).trace.re =
    (Ω.after (h ++ c) * (Ω.after (h ++ c))ᴴ).trace.re
  unfold frameMap
  rw [after_translate Ω Ω hV hB, trace_conj_unitary (Matrix.mem_unitaryGroup_iff'.1 hV)]

end PairState

end ClosedDescription
