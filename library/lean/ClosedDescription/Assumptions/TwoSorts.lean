import Mathlib
import ClosedDescription.Assumptions.Assumptions
import ClosedDescription.Assumptions.TwoAssumptions
import ClosedDescription.Assumptions.ExchangeOfParts
import ClosedDescription.Assumptions.ClosedDomain

/-!
# The two sorts: of the domain, or of the description

The two assumptions divide everything that a description contains into two sorts, and there is no third.
Of the DOMAIN is what some outcome probability depends on: a quantity with one value on indistinguishable
elements (`Kind.IsPhysical`). Of the DESCRIPTION is what no outcome probability depends on: what a
rearrangement of the elements that the first assumption cannot tell apart moves (`Kind.IsRearrangement`),
and, for the parts of a description, what an exchange of parts that are indistinguishable alone moves (the
changes of the second assumption, `Description.kindChanges`). The division is stated once, for every kind
of thing and every quantity, so that a later chapter can say of each of its variables which sort it is of.

* **A kind of thing.** The exchange of two indistinguishable elements is a rearrangement
  (`Kind.isRearrangement_swap`). A quantity is of the domain exactly when no rearrangement moves it
  (`Kind.isPhysical_iff_forall_isRearrangement`), that is, when it is a fact of the family of all
  rearrangements (`Kind.isPhysical_iff_rearrangements_keeps`). So every quantity is of the domain or is
  moved by a rearrangement, and never both (`Kind.two_sorts`).
* **Names.** A name takes each of its values on every element up to indistinguishability (`Kind.IsName`):
  a rearrangement gives it, at any element, any of its values (`Kind.isName_iff_exists_isRearrangement`),
  and no outcome probability depends on it (`Kind.isName_prob`). Of the domain and a name is constant
  (`Kind.isPhysical_isName_const`). A name is independent of the domain: every thing of the domain carries
  every value of the name, and conversely (`Kind.isName_iff_forall_physical`). The second sort is larger
  than the names: a quantity can carry the domain and a name at once (`Kind.exists_moved_not_isName`).
* **The form in which a chapter says it.** Elements written `x a n`, with `n` free within one thing of
  the domain (`hN`) and `a` telling the things apart (`hA`). On the kind pulled back to the pairs
  (`Kind.pullback`) the first coordinate is of the domain (`Kind.pullback_fst_isPhysical`, from `hA`), the
  second is a name (`Kind.pullback_snd_isName`, from `hN`), two pairs are indistinguishable exactly when
  their first coordinates agree (`Kind.pullback_indistinguishable_iff_fst`), and with `N` not empty what
  exists of the pairs is `A`, by the first coordinate and by no other map (`Kind.pullbackPhysicalEquiv`,
  `Kind.existsUnique_pullbackPhysicalEquiv`).
* **The parts of a description.** A renaming keeps the number of parts that occur in a record
  (`Parts.card_supp_act`, `Description.kindChanges_keeps_card`). The exchange of two parts of one kind,
  the one occurring in a record and the other not, keeps the kinds and moves which part occurs
  (`Description.swap_mem_sameKind`, `Parts.notMem_supp_act_swap`, `Parts.mem_supp_act_swap`,
  `Description.kindChanges_not_keeps_mem`); under the second assumption for the parts these changes keep
  every outcome probability (`Description.kindChanges_A2_of_A2For`). In one statement: the probability of
  every record kept, the number of parts that occur kept, which part occurs moved
  (`Description.two_sorts_parts`).
* **The two cases of the library.** In the description of what the two systems of a pair register in
  common, which system is called the first (`sharedDescription_participants_two_sorts`, with a record of one
  operation of the first system) and which line is called which (`sharedDescription_lines_two_sorts`, with
  the record of one application of one line) are of the description.

Thing: any kind of thing in a description, with a quantity on its elements; the parts of a description.
Unknown: the sort of the quantity: of the domain, or of the description.
Uses: `Kind`, `Kind.Indistinguishable`, `Kind.indistinguishable_refl`, `Kind.Indistinguishable.symm`, `Kind.Physical`, `Kind.toPhysical`, `Kind.toPhysical_eq_iff`, `Kind.IsPhysical`, `Kind.IsPhysical.lift`, `Description` (the first module); `Kind.toPhysical_surjective`, `Kind.Changes.A2`, `Kind.Changes.Keeps` (`TwoAssumptions`); `Kind.IsRearrangement`, `Kind.rearrangements`, `Parts` with its field `Parts.supp_act`, `Description.AloneIndistinguishable`, `Description.A2For`, `participantParts`, `participantParts_act_swap`, `lineParts`, `settingLines_lineDir`, `lineParts_aloneIndistinguishable`, `sharedDescription_A2For_lineParts`, `sharedDescription_A2For_participantParts` (`ExchangeOfParts`); `Description.aloneIndistinguishable_swap`, `Description.sameKind`, `Description.mem_sameKind`, `Description.kindChanges`, `Description.A2For_iff_kindChanges` (`ClosedDomain`); `PairState.sharedDescription`, `SharedSetting`, `lineDir`, `sharedDescription_exchangeInvariant` (`SharedRecords`); `IsPairing`, `IsFrame`; Mathlib (permutations, finite sets).
Gives: `Kind.isRearrangement_swap` (1); `Kind.isPhysical_iff_forall_isRearrangement`, `Kind.isPhysical_iff_rearrangements_keeps` (2); `Kind.two_sorts` (3); `Kind.IsName`, `Kind.isName_iff_exists_isRearrangement`, `Kind.isName_prob` (4); `Kind.isPhysical_isName_const` (5); `Kind.isName_iff_forall_physical` (6); `Kind.pullback`, `Kind.pullback_fst_isPhysical`, `Kind.pullback_snd_isName`, `Kind.pullback_indistinguishable_iff_fst`, `Kind.pullbackPhysicalEquiv`, `Kind.existsUnique_pullbackPhysicalEquiv` (7); `Parts.card_supp_act`, `Description.kindChanges_keeps_card`, `Description.swap_mem_sameKind`, `Parts.notMem_supp_act_swap`, `Parts.mem_supp_act_swap`, `Description.kindChanges_not_keeps_mem`, `Description.kindChanges_A2_of_A2For`, `Description.two_sorts_parts` (8); `sharedDescription_participants_two_sorts`, `sharedDescription_lines_two_sorts` (9); `Kind.exists_moved_not_isName` (the second sort is larger than the names).
-/

namespace ClosedDescription

universe u v w

/-- A quantity is a NAME when it takes each of its values on every element up to indistinguishability: no
outcome probability depends on it. -/
def Kind.IsName {X : Type u} (K : Kind.{u, v} X) {α : Type w} (f : X → α) : Prop :=
  ∀ x y : X, ∃ z : X, K.Indistinguishable z x ∧ f z = f y

/-- A kind pulled back along a map: the elements `y` read as `φ y`. -/
def Kind.pullback {X : Type u} {Y : Type*} (K : Kind.{u, v} X) (φ : Y → X) : Kind Y where
  Context := K.Context
  prob c y := K.prob c (φ y)

/-! ## A. A kind of thing: the domain and what lies outside it -/

namespace Kind

section Sorts

variable {X : Type u} (K : Kind.{u, v} X)

/-- **1. The exchange of two indistinguishable elements is a rearrangement.** -/
theorem isRearrangement_swap [DecidableEq X] {x y : X} (h : K.Indistinguishable x y) :
    K.IsRearrangement (Equiv.swap x y) := by
  intro z
  rcases eq_or_ne z x with rfl | hzx
  · rw [Equiv.swap_apply_left]
    exact Indistinguishable.symm K h
  · rcases eq_or_ne z y with rfl | hzy
    · rw [Equiv.swap_apply_right]
      exact h
    · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
      exact K.indistinguishable_refl z

/-- **2. Of the domain exactly when no rearrangement moves it.** -/
theorem isPhysical_iff_forall_isRearrangement {α : Type w} (f : X → α) :
    K.IsPhysical f ↔ ∀ g : X ≃ X, K.IsRearrangement g → ∀ x, f (g x) = f x := by
  constructor
  · intro hf g hg x
    exact hf (g x) x (hg x)
  · intro H x y hxy
    classical
    have h1 := H (Equiv.swap x y) (K.isRearrangement_swap hxy) x
    rw [Equiv.swap_apply_left] at h1
    exact h1.symm

/-- **2, as a fact.** A quantity is of the domain exactly when the family of all rearrangements keeps it. -/
theorem isPhysical_iff_rearrangements_keeps {α : Type w} (f : X → α) :
    K.IsPhysical f ↔ K.rearrangements.Keeps f := by
  rw [K.isPhysical_iff_forall_isRearrangement f]
  constructor
  · intro H
    exact fun g x => H g.1 g.2 x
  · intro H g hg x
    exact H ⟨g, hg⟩ x

/-- **3. The two sorts, and no third.** Every quantity is of the domain or is moved by a rearrangement,
and never both. -/
theorem two_sorts {α : Type w} (f : X → α) :
    (K.IsPhysical f ∨ ∃ g : X ≃ X, K.IsRearrangement g ∧ ∃ x, f (g x) ≠ f x) ∧
      ¬ (K.IsPhysical f ∧ ∃ g : X ≃ X, K.IsRearrangement g ∧ ∃ x, f (g x) ≠ f x) := by
  refine ⟨?_, ?_⟩
  · by_cases hf : K.IsPhysical f
    · exact Or.inl hf
    · right
      rw [K.isPhysical_iff_forall_isRearrangement f] at hf
      by_contra hne
      apply hf
      intro g hg x
      by_contra hx
      exact hne ⟨g, hg, x, hx⟩
  · rintro ⟨hf, g, hg, x, hx⟩
    exact hx ((K.isPhysical_iff_forall_isRearrangement f).1 hf g hg x)

/-- **4. A name can be set at will**: at any element a rearrangement gives a name any of its values. -/
theorem isName_iff_exists_isRearrangement {α : Type w} (f : X → α) :
    K.IsName f ↔ ∀ x y : X, ∃ g : X ≃ X, K.IsRearrangement g ∧ f (g x) = f y := by
  constructor
  · intro H x y
    classical
    obtain ⟨z, hz, hfz⟩ := H x y
    refine ⟨Equiv.swap x z, K.isRearrangement_swap (Indistinguishable.symm K hz), ?_⟩
    rw [Equiv.swap_apply_left]
    exact hfz
  · intro H x y
    obtain ⟨g, hg, hgx⟩ := H x y
    exact ⟨g x, hg x, hgx⟩

/-- **4. No outcome probability depends on a name**: whatever value it is given, some element has that
value and every outcome probability of the element given. -/
theorem isName_prob {α : Type w} (f : X → α) :
    K.IsName f → ∀ x y : X, ∃ z : X, f z = f y ∧ ∀ c : K.Context, K.prob c z = K.prob c x := by
  intro H x y
  obtain ⟨z, hz, hfz⟩ := H x y
  exact ⟨z, hfz, hz⟩

/-- **5. Of the domain and a name: constant.** -/
theorem isPhysical_isName_const {α : Type w} (f : X → α) :
    K.IsPhysical f → K.IsName f → ∀ x y, f x = f y := by
  intro hp hn x y
  obtain ⟨z, hz, hfz⟩ := hn x y
  exact (hp z x hz).symm.trans hfz

/-- **6. A name and the domain are independent**: every thing of the domain carries every value of a
name, and a quantity with this property is a name. -/
theorem isName_iff_forall_physical {α : Type w} (f : X → α) :
    K.IsName f ↔ ∀ (q : K.Physical) (y : X), ∃ x : X, K.toPhysical x = q ∧ f x = f y := by
  constructor
  · intro H q y
    obtain ⟨x0, rfl⟩ := K.toPhysical_surjective q
    obtain ⟨z, hz, hfz⟩ := H x0 y
    exact ⟨z, (K.toPhysical_eq_iff z x0).2 hz, hfz⟩
  · intro H x y
    obtain ⟨z, hz, hfz⟩ := H (K.toPhysical x) y
    exact ⟨z, (K.toPhysical_eq_iff z x).1 hz, hfz⟩

end Sorts

/-! ### 7. The form in which a chapter says it -/

section Product

variable {X : Type u} (K : Kind.{u, v} X)

/-- Two elements of a pulled-back kind are indistinguishable exactly when their readings are. -/
theorem pullback_indistinguishable_iff {Y : Type*} (φ : Y → X) (y y' : Y) :
    (K.pullback φ).Indistinguishable y y' ↔ K.Indistinguishable (φ y) (φ y') :=
  Iff.rfl

variable {A : Type*} {N : Type*} (x : A → N → X)

/-- **7 (i).** The first coordinate is of the domain (from `hA` alone). -/
theorem pullback_fst_isPhysical
    (hA : ∀ a a' n n', K.Indistinguishable (x a n) (x a' n') → a = a') :
    (K.pullback (fun p : A × N => x p.1 p.2)).IsPhysical (Prod.fst : A × N → A) :=
  fun p p' h => hA p.1 p'.1 p.2 p'.2 h

/-- **7 (ii).** The second coordinate is a name (from `hN` alone). -/
theorem pullback_snd_isName (hN : ∀ a n n', K.Indistinguishable (x a n) (x a n')) :
    (K.pullback (fun p : A × N => x p.1 p.2)).IsName (Prod.snd : A × N → N) :=
  fun p q => ⟨(p.1, q.2), hN p.1 q.2 p.2, rfl⟩

/-- **7 (iii).** Two pairs are indistinguishable exactly when their first coordinates agree (`hA` gives
one direction, `hN` the other). -/
theorem pullback_indistinguishable_iff_fst (hN : ∀ a n n', K.Indistinguishable (x a n) (x a n'))
    (hA : ∀ a a' n n', K.Indistinguishable (x a n) (x a' n') → a = a') (p p' : A × N) :
    (K.pullback (fun p : A × N => x p.1 p.2)).Indistinguishable p p' ↔ p.1 = p'.1 := by
  constructor
  · exact fun h => hA p.1 p'.1 p.2 p'.2 h
  · intro h
    obtain ⟨a, n⟩ := p
    obtain ⟨a', n'⟩ := p'
    have e : a = a' := h
    rw [← e]
    exact hN a n n'

/-- **7 (iv).** With `N` not empty, what exists of the pairs is `A`: the bijection that sends the thing
`[(a, n)]` to `a` (from `hA`, `hN` and an element of `N`). -/
noncomputable def pullbackPhysicalEquiv [Nonempty N]
    (hN : ∀ a n n', K.Indistinguishable (x a n) (x a n'))
    (hA : ∀ a a' n n', K.Indistinguishable (x a n) (x a' n') → a = a') :
    (K.pullback (fun p : A × N => x p.1 p.2)).Physical ≃ A where
  toFun := IsPhysical.lift (K.pullback (fun p : A × N => x p.1 p.2)) (K.pullback_fst_isPhysical x hA)
  invFun a := (K.pullback (fun p : A × N => x p.1 p.2)).toPhysical (a, Classical.arbitrary N)
  left_inv q := by
    obtain ⟨p, rfl⟩ := (K.pullback (fun p : A × N => x p.1 p.2)).toPhysical_surjective q
    exact ((K.pullback (fun p : A × N => x p.1 p.2)).toPhysical_eq_iff _ _).2
      ((K.pullback_indistinguishable_iff_fst x hN hA _ _).2 rfl)
  right_inv _ := rfl

theorem pullbackPhysicalEquiv_toPhysical [Nonempty N]
    (hN : ∀ a n n', K.Indistinguishable (x a n) (x a n'))
    (hA : ∀ a a' n n', K.Indistinguishable (x a n) (x a' n') → a = a') (p : A × N) :
    K.pullbackPhysicalEquiv x hN hA ((K.pullback (fun p : A × N => x p.1 p.2)).toPhysical p) = p.1 :=
  rfl

/-- **7 (iv).** There is exactly one bijection from what exists of the pairs onto `A` that sends `[p]` to
the first coordinate of `p`. -/
theorem existsUnique_pullbackPhysicalEquiv [Nonempty N]
    (hN : ∀ a n n', K.Indistinguishable (x a n) (x a n'))
    (hA : ∀ a a' n n', K.Indistinguishable (x a n) (x a' n') → a = a') :
    ∃! e : (K.pullback (fun p : A × N => x p.1 p.2)).Physical ≃ A,
      ∀ p : A × N, e ((K.pullback (fun p : A × N => x p.1 p.2)).toPhysical p) = p.1 := by
  refine ⟨K.pullbackPhysicalEquiv x hN hA, K.pullbackPhysicalEquiv_toPhysical x hN hA, ?_⟩
  intro e he
  ext q
  obtain ⟨p, rfl⟩ := (K.pullback (fun p : A × N => x p.1 p.2)).toPhysical_surjective q
  rw [he p]
  exact (K.pullbackPhysicalEquiv_toPhysical x hN hA p).symm

end Product

/-! ### The second sort is larger than the names -/

/-- Two things told apart by one measurement: the result `1` for `true` and `0` for `false`. -/
def twoThings : Kind.{0, 0} Bool where
  Context := Unit
  prob _ b := if b then 1 else 0

theorem twoThings_indistinguishable_iff (a a' : Bool) :
    twoThings.Indistinguishable a a' ↔ a = a' := by
  constructor
  · intro h
    have h0 : (if a then (1 : ℝ) else 0) = if a' then 1 else 0 := h ()
    cases a <;> cases a' <;> simp at h0 ⊢
  · rintro rfl
    exact twoThings.indistinguishable_refl a

/-- **Not of the domain is more than a name.** On the pairs `(a, n)` of two booleans read as the thing `a`
(the product form with two things and two names for each), the pair itself is moved by a rearrangement,
so it is not of the domain, and it is not a name: it carries the thing. -/
theorem exists_moved_not_isName :
    ∃ (X : Type) (K : Kind.{0, 0} X) (f : X → X),
      (∃ g : X ≃ X, K.IsRearrangement g ∧ ∃ x, f (g x) ≠ f x) ∧ ¬ K.IsName f := by
  have hN : ∀ a n n' : Bool,
      twoThings.Indistinguishable ((fun (a _ : Bool) => a) a n) ((fun (a _ : Bool) => a) a n') :=
    fun a _ _ => twoThings.indistinguishable_refl a
  have hA : ∀ a a' n n' : Bool,
      twoThings.Indistinguishable ((fun (a _ : Bool) => a) a n) ((fun (a _ : Bool) => a) a' n') →
        a = a' :=
    fun a a' _ _ h => (twoThings_indistinguishable_iff a a').1 h
  have key := twoThings.pullback_indistinguishable_iff_fst (fun (a _ : Bool) => a) hN hA
  refine ⟨Bool × Bool, twoThings.pullback (fun p : Bool × Bool => (fun (a _ : Bool) => a) p.1 p.2), id,
    ⟨Equiv.swap (false, false) (false, true), ?_, (false, false), ?_⟩, ?_⟩
  · exact isRearrangement_swap _ ((key (false, false) (false, true)).2 rfl)
  · rw [Equiv.swap_apply_left]
    decide
  · intro H
    obtain ⟨z, hz, hfz⟩ := H (false, false) (true, true)
    have h1 : z.1 = (false, false).1 := (key z (false, false)).1 hz
    have h2 : z = (true, true) := hfz
    rw [h2] at h1
    exact absurd h1 (by decide)

end Kind

/-! ## B. The parts of a description: the changes of the second assumption -/

section PartsSupport

variable {ι : Type u} {S : Type v} {O : Type w} {P : Type*} [DecidableEq P]

/-- **8 (i). How many parts occur is kept** by every renaming. -/
theorem Parts.card_supp_act (Q : Parts ι S O P) (π : Equiv.Perm P) (h : List (ι × S × O)) :
    (Q.supp (Q.act π h)).card = (Q.supp h).card := by
  rw [Q.supp_act]
  exact Finset.card_image_of_injective _ π.injective

/-- **8 (ii).** After the exchange of `a` with a part `b` that does not occur, `a` does not occur. -/
theorem Parts.notMem_supp_act_swap (Q : Parts ι S O P) {a b : P} {h : List (ι × S × O)}
    (hb : b ∉ Q.supp h) : a ∉ Q.supp (Q.act (Equiv.swap a b) h) := by
  rw [Q.supp_act, Finset.mem_image]
  rintro ⟨y, hy, hya⟩
  have hyb : y = b := (Equiv.swap a b).injective (hya.trans (Equiv.swap_apply_right a b).symm)
  subst hyb
  exact hb hy

/-- **8 (ii).** After the exchange of a part `a` that occurs with `b`, `b` occurs. -/
theorem Parts.mem_supp_act_swap (Q : Parts ι S O P) {a b : P} {h : List (ι × S × O)}
    (ha : a ∈ Q.supp h) : b ∈ Q.supp (Q.act (Equiv.swap a b) h) := by
  rw [Q.supp_act, Finset.mem_image]
  exact ⟨a, ha, Equiv.swap_apply_left a b⟩

end PartsSupport

section KindsOfParts

variable {ι : Type u} {S : Type v} {O : Type w} [Fintype O] {P : Type*} [DecidableEq P]
  (D : Description ι S O)

/-- **8 (i).** The changes of the second assumption keep the number of parts that occur. -/
theorem Description.kindChanges_keeps_card (Q : Parts ι S O P) :
    (D.kindChanges Q).Keeps (fun h => (Q.supp h).card) :=
  fun g h => Q.card_supp_act g.1 h

/-- **8 (ii).** The exchange of two parts that are indistinguishable alone keeps the kinds. -/
theorem Description.swap_mem_sameKind (Q : Parts ι S O P) {a b : P}
    (hab : D.AloneIndistinguishable Q a b) : Equiv.swap a b ∈ D.sameKind Q :=
  (D.mem_sameKind Q _).2 (D.aloneIndistinguishable_swap Q hab)

/-- **8 (ii). Which part occurs is moved**: when `a` occurs in a record and `b`, of the same kind, does
not, the changes of the second assumption do not keep 'whether `a` occurs'. -/
theorem Description.kindChanges_not_keeps_mem (Q : Parts ι S O P) {a b : P}
    (hab : D.AloneIndistinguishable Q a b) {h : List (ι × S × O)} (ha : a ∈ Q.supp h)
    (hb : b ∉ Q.supp h) : ¬ (D.kindChanges Q).Keeps (fun h => decide (a ∈ Q.supp h)) := by
  intro hk
  have e : decide (a ∈ Q.supp (Q.act (Equiv.swap a b) h)) = decide (a ∈ Q.supp h) :=
    hk ⟨Equiv.swap a b, D.swap_mem_sameKind Q hab⟩ h
  have h1 : decide (a ∈ Q.supp h) = true := decide_eq_true ha
  have h2 : decide (a ∈ Q.supp (Q.act (Equiv.swap a b) h)) = false :=
    decide_eq_false (Q.notMem_supp_act_swap hb)
  rw [h1, h2] at e
  exact Bool.false_ne_true e

/-- **8 (iii).** Under the second assumption for the parts the changes keep every outcome probability. -/
theorem Description.kindChanges_A2_of_A2For [Fintype P] (Q : Parts ι S O P) (hA2 : D.A2For Q) :
    (D.kindChanges Q).A2 :=
  (D.A2For_iff_kindChanges Q).1 hA2

/-- **8. The two sorts for the parts of a description.** Under the second assumption for the parts, and
for two parts of one kind of which one occurs in a record and the other does not: the changes keep the
probability of every record and the number of parts that occur; the exchange of the two is one of them,
and it moves which part occurs. -/
theorem Description.two_sorts_parts [Fintype P] (Q : Parts ι S O P) (hA2 : D.A2For Q) {a b : P}
    (hab : D.AloneIndistinguishable Q a b) {h : List (ι × S × O)} (ha : a ∈ Q.supp h)
    (hb : b ∉ Q.supp h) :
    (D.kindChanges Q).A2 ∧ (D.kindChanges Q).Keeps (fun h => (Q.supp h).card) ∧
      Equiv.swap a b ∈ D.sameKind Q ∧ a ∉ Q.supp (Q.act (Equiv.swap a b) h) ∧
      b ∈ Q.supp (Q.act (Equiv.swap a b) h) ∧
      ¬ (D.kindChanges Q).Keeps (fun h => decide (a ∈ Q.supp h)) :=
  ⟨D.kindChanges_A2_of_A2For Q hA2, D.kindChanges_keeps_card Q, D.swap_mem_sameKind Q hab,
    Q.notMem_supp_act_swap hb, Q.mem_supp_act_swap ha, D.kindChanges_not_keeps_mem Q hab ha hb⟩

end KindsOfParts

/-! ### 9. The two cases of the library -/

/-- In the record of one operation of one participant, that participant alone occurs. -/
theorem participantParts_supp_single {ι : Type u} {S : Type v} {O : Type w} [DecidableEq ι] (p : ι)
    (s : S) (r : O) : (participantParts : Parts ι S O ι).supp [(p, s, r)] = {p} := by
  ext q
  show q ∈ ([(p, s, r)].map fun y => y.1).toFinset ↔ q ∈ ({p} : Finset ι)
  simp

/-- In the record of one application of the line `a`, the line `a` alone occurs. -/
theorem lineParts_supp_apply (a : Fin 5) (p : Participant) (c : Bool) :
    lineParts.supp [(p, SharedSetting.apply (lineDir a), c)] = {a} := by
  show settingLines (SharedSetting.apply (lineDir a)) ∪ ∅ = {a}
  rw [settingLines_lineDir, Finset.union_empty]

section TheTwoCases

variable {Ω : PairState 4} {γ : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ}

/-- The two systems of the pair are indistinguishable alone. -/
theorem sharedDescription_aloneIndistinguishable_participants (hJ : IsPairing ((2 : ℂ) • Ω.B))
    (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) :
    (Ω.sharedDescription γ hγ).AloneIndistinguishable participantParts Participant.first
      Participant.second := by
  intro h _
  rw [participantParts_act_swap]
  exact sharedDescription_exchangeInvariant hJ hγ h

/-- **9. Which of the two systems is called the first is of the description.** In the record of one
operation of the first system the first occurs and the second does not; the changes of the second
assumption keep every outcome probability and the number of systems that occur, and the exchange of the
two systems, one of them, moves which system occurs. -/
theorem sharedDescription_participants_two_sorts (hJ : IsPairing ((2 : ℂ) • Ω.B))
    (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) (s : SharedSetting) (r : Bool) :
    Participant.first ∈ participantParts.supp [(Participant.first, s, r)] ∧
      Participant.second ∉ participantParts.supp [(Participant.first, s, r)] ∧
      ((Ω.sharedDescription γ hγ).kindChanges participantParts).A2 ∧
      ((Ω.sharedDescription γ hγ).kindChanges participantParts).Keeps
        (fun h => (participantParts.supp h).card) ∧
      Equiv.swap Participant.first Participant.second ∈
        (Ω.sharedDescription γ hγ).sameKind participantParts ∧
      Participant.first ∉ participantParts.supp
        (participantParts.act (Equiv.swap Participant.first Participant.second)
          [(Participant.first, s, r)]) ∧
      Participant.second ∈ participantParts.supp
        (participantParts.act (Equiv.swap Participant.first Participant.second)
          [(Participant.first, s, r)]) ∧
      ¬ ((Ω.sharedDescription γ hγ).kindChanges participantParts).Keeps
        (fun h => decide (Participant.first ∈ participantParts.supp h)) := by
  have : Fintype Participant :=
    ⟨{Participant.first, Participant.second}, fun y => by cases y <;> simp⟩
  have hs : participantParts.supp [(Participant.first, s, r)] = {Participant.first} :=
    participantParts_supp_single Participant.first s r
  have ha : Participant.first ∈ participantParts.supp [(Participant.first, s, r)] := by
    rw [hs]
    exact Finset.mem_singleton_self _
  have hb : Participant.second ∉ participantParts.supp [(Participant.first, s, r)] := by
    rw [hs]
    simp
  exact ⟨ha, hb, (Ω.sharedDescription γ hγ).two_sorts_parts participantParts
    (sharedDescription_A2For_participantParts hJ hγ)
    (sharedDescription_aloneIndistinguishable_participants hJ hγ) ha hb⟩

/-- **9. Which line is called which is of the description.** In the record of one application of the
line `a` the line `a` occurs and a second line `b` does not; the changes of the second assumption keep
every outcome probability and the number of lines that occur, and the exchange of `a` and `b`, one of
them, moves which line occurs. -/
theorem sharedDescription_lines_two_sorts (hJ : IsPairing ((2 : ℂ) • Ω.B))
    (hγ : IsFrame ((2 : ℂ) • Ω.B) γ) {a b : Fin 5} (hab : a ≠ b) (p : Participant) (c : Bool) :
    a ∈ lineParts.supp [(p, SharedSetting.apply (lineDir a), c)] ∧
      b ∉ lineParts.supp [(p, SharedSetting.apply (lineDir a), c)] ∧
      ((Ω.sharedDescription γ hγ).kindChanges lineParts).A2 ∧
      ((Ω.sharedDescription γ hγ).kindChanges lineParts).Keeps (fun h => (lineParts.supp h).card) ∧
      Equiv.swap a b ∈ (Ω.sharedDescription γ hγ).sameKind lineParts ∧
      a ∉ lineParts.supp (lineParts.act (Equiv.swap a b) [(p, SharedSetting.apply (lineDir a), c)]) ∧
      b ∈ lineParts.supp (lineParts.act (Equiv.swap a b) [(p, SharedSetting.apply (lineDir a), c)]) ∧
      ¬ ((Ω.sharedDescription γ hγ).kindChanges lineParts).Keeps
        (fun h => decide (a ∈ lineParts.supp h)) := by
  have hs := lineParts_supp_apply a p c
  have ha : a ∈ lineParts.supp [(p, SharedSetting.apply (lineDir a), c)] := by
    rw [hs]
    exact Finset.mem_singleton_self a
  have hb : b ∉ lineParts.supp [(p, SharedSetting.apply (lineDir a), c)] := by
    rw [hs, Finset.mem_singleton]
    exact fun e => hab e.symm
  exact ⟨ha, hb, (Ω.sharedDescription γ hγ).two_sorts_parts lineParts
    (sharedDescription_A2For_lineParts hJ hγ) (lineParts_aloneIndistinguishable hJ hγ a b) ha hb⟩

end TheTwoCases

end ClosedDescription
