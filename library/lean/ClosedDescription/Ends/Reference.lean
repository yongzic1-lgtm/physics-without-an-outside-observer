import Mathlib
import Problem.Graph
import Problem.FirstSteps
import ClosedDescription.Assumptions.Assumptions
import ClosedDescription.Return.RestEnergy
import ClosedDescription.History.Recurrence

/-!
# The reference of a turn: two orbits of the exchanges of the walk

A turn records the point at which it stands and the line along which it leaves. An exchange of the walk
is a renaming of the eighty arrivals that keeps which arrival can follow which (`IsWalkExchange`). The
exchanges form a group (`walkExchanges`); each is an exchange, in the sense of `Kind.Exchange`, of the
arrivals as a kind of thing, with the contexts renamed on both arrivals (`walkExchange`), and conversely
(`isWalkExchange_of_exchange`). Two families are exchanges: the translations by an even set
(`translate`) and the renamings of the five lines, the odd ones as well (`rename`); the step goes with a
renaming (`renamePoint_step`).

The reference of a turn is DEFINED by two orbits (`InReference`, `reference`): what the exchanges that
keep the arrivals at its point make of its arrival, together with what the exchanges that keep the two
arrivals along its line make of the arrival to which it leads. The orbits are the five arrivals at the
point (`orbit_atPoint`) and the two arrivals along the line (`orbit_alongLine`). So the reference is
`atPoint e ∪ alongLine e` (`reference_eq`); it does not depend on the line of arrival
(`reference_eq_of_point_line`); for a turn at the origin it is the set of arrivals that the source
records (`reference_originTurn`), the complement of `Problem.FirstSteps.K` (`K_eq_compl_reference`),
and the turns that start outside it are the retained turns (`retained_iff`).

An exchange carries the reference with the turn (`reference_translateTurn`, `reference_renameTurn`).
Every turn is the translate of a turn at the origin (`eq_translateTurn_originTurn`), and every two turns
are images of one another, a renaming followed by a translation (`exists_rename_translate`). Hence the
numbers hold for every turn, carried from the turn at the origin: the reference has six arrivals
(`card_reference`); `296` turns start outside it, `60` of them along the line of the turn and `59` along
each other line (`counts_outside`); counted once for each arrival of the reference and once more along
the line, they make `1836` (`sum_reference`). The count of detections is read on the reference
(`detections_eq_reference`).

On the turns as a kind of thing (`turns`) every exchange of the walk is an exchange (`turnExchange`) and
these carry every turn to every other, so a quantity on the turns is a fact exactly when it has one
value on all of them (`isFact_turns_iff`); the counts are facts (`isFact_counts`). The renaming of the
contexts in `Kind.Exchange` is free, and for the arrivals as a kind of thing every permutation of the
eighty arrivals is an exchange (`exists_arrivals_exchange`), also one that is no exchange of the walk
(`exists_arrivals_exchange_not_walk`): the exchanges of the walk are the ones that rename the contexts by
the same renaming of the arrivals.

Finite facts on the sixteen points are decided by the kernel (`decide +kernel`); nothing is enumerated
over the turns.

Thing: the walk on the eighty arrivals, with one of its turns as the reference.
Unknown: which arrivals belong to the reference of a turn; how many turns start outside it, along which lines.
Uses: `Problem.Graph` (`Vtx`, `g`, `card_g`, `g_inj`, `step`, `vEmpty`, `Flag`, `B`, `row_sums`, `column_sums`); `Problem.FirstSteps.K`; `Kind`, `Kind.Exchange`, `Kind.IsFact`; `RestEnergy.Turn`, `Turn.target`, `sourceArrivals`, `card_sourceArrivals`, `sourceArrivals_eq_compl`, `detections`, `sum_detections`; `Recurrence.Retained`, `retainedTurns`, `retainedTurns_counts`; Mathlib (finite sets, permutations, finite sums).
Gives: `IsWalkExchange`, `walkExchanges`, `walkExchange`; `translate`, `rename`, `isWalkExchange_translate`, `isWalkExchange_rename`, `renamePoint_step`; `orbit_atPoint`, `orbit_alongLine`; `reference`, `reference_eq`, `card_reference`, `reference_eq_of_point_line`, `reference_originTurn`, `K_eq_compl_reference`, `retained_iff`; `translateTurn`, `renameTurn`, `reference_translateTurn`, `reference_renameTurn`, `eq_translateTurn_originTurn`, `exists_rename_translate`; `counts_outside`, `sum_reference`, `turns`, `isFact_turns_iff`, `isFact_counts`; `detections_eq_reference`.
-/

namespace ClosedDescription.Reference

open Problem.Graph

/-! ## The table of the walk -/

/-- An entry of the table of the walk. -/
theorem B_apply (x y : Flag) :
    B x y = if x.2 ≠ y.2 ∧ x.1.1 = symmDiff y.1.1 (g x.2) then 1 else 0 := rfl

/-- An entry of the table is one exactly when the arrival `x` can follow the arrival `y`. -/
theorem B_eq_one_iff (x y : Flag) : B x y = 1 ↔ (x.2 ≠ y.2 ∧ x.1.1 = symmDiff y.1.1 (g x.2)) := by
  rw [B_apply]
  split_ifs with hc
  · exact ⟨fun _ => hc, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h hc⟩

/-- An entry of the table is zero or one. -/
theorem B_eq_zero_or_one (x y : Flag) : B x y = 0 ∨ B x y = 1 := by
  rw [B_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Every arrival can be followed by some arrival. -/
theorem exists_after (x : Flag) : ∃ z, B z x = 1 := by
  by_contra h
  have h0 : ∀ z, B z x = 0 := fun z =>
    (B_eq_zero_or_one z x).resolve_right fun hz => h ⟨z, hz⟩
  have hs := column_sums x
  simp [h0] at hs

/-- Every arrival can follow some arrival. -/
theorem exists_before (x : Flag) : ∃ w, B x w = 1 := by
  by_contra h
  have h0 : ∀ w, B x w = 0 := fun w =>
    (B_eq_zero_or_one x w).resolve_right fun hw => h ⟨w, hw⟩
  have hs := row_sums x
  simp [h0] at hs

/-! ## The exchanges of the walk -/

/-- An exchange of the arrivals of the walk: a renaming of the eighty arrivals that keeps which arrival can
follow which. -/
def IsWalkExchange (φ : Equiv.Perm Flag) : Prop := ∀ x y : Flag, B (φ x) (φ y) = B x y

/-- The arrivals of the walk as a kind of thing: a context is an arrival before and an arrival after. -/
def arrivals : Kind Flag where
  Context := Flag × Flag
  prob c a := (B a c.1 : ℝ) * (B c.2 a : ℝ)

/-- The identity is an exchange of the walk. -/
theorem isWalkExchange_one : IsWalkExchange 1 := fun _ _ => rfl

/-- The composition of two exchanges of the walk is one. -/
theorem IsWalkExchange.mul {φ ψ : Equiv.Perm Flag} (hφ : IsWalkExchange φ) (hψ : IsWalkExchange ψ) :
    IsWalkExchange (φ * ψ) := fun x y => by
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hφ, hψ]

/-- The inverse of an exchange of the walk is one. -/
theorem IsWalkExchange.inv {φ : Equiv.Perm Flag} (hφ : IsWalkExchange φ) : IsWalkExchange φ⁻¹ :=
  fun x y => by
    have h := hφ (φ.symm x) (φ.symm y)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h.symm

/-- **The exchanges of the walk form a group.** -/
def walkExchanges : Subgroup (Equiv.Perm Flag) where
  carrier := {φ | IsWalkExchange φ}
  one_mem' := isWalkExchange_one
  mul_mem' := fun hφ hψ => IsWalkExchange.mul hφ hψ
  inv_mem' := fun hφ => IsWalkExchange.inv hφ

theorem mem_walkExchanges (φ : Equiv.Perm Flag) : φ ∈ walkExchanges ↔ IsWalkExchange φ := Iff.rfl

/-- **Each exchange of the walk is an exchange of the arrivals as a kind of thing**: the contexts are
renamed by the same renaming on both arrivals, and every result is kept. -/
def walkExchange (φ : Equiv.Perm Flag) (hφ : IsWalkExchange φ) : arrivals.Exchange where
  onThings := φ
  onContexts := Equiv.prodCongr φ φ
  keeps c a := by
    show (B (φ a) (φ c.1) : ℝ) * (B (φ c.2) (φ a) : ℝ) = (B a c.1 : ℝ) * (B c.2 a : ℝ)
    rw [hφ, hφ]

theorem walkExchange_onThings (φ : Equiv.Perm Flag) (hφ : IsWalkExchange φ) :
    (walkExchange φ hφ).onThings = φ := rfl

theorem walkExchange_onContexts (φ : Equiv.Perm Flag) (hφ : IsWalkExchange φ) (c : Flag × Flag) :
    (walkExchange φ hφ).onContexts c = (φ c.1, φ c.2) := rfl

/-- **Conversely**, an exchange of the arrivals as a kind of thing that renames the contexts by its own
renaming of the arrivals, on both arrivals, is an exchange of the walk. -/
theorem isWalkExchange_of_exchange (ex : arrivals.Exchange)
    (hex : ∀ c : Flag × Flag, ex.onContexts c = (ex.onThings c.1, ex.onThings c.2)) :
    IsWalkExchange ex.onThings := by
  intro x y
  obtain ⟨w, hw⟩ := exists_before x
  obtain ⟨z, hz⟩ := exists_after x
  have k1 : (B (ex.onThings x) (ex.onThings w) : ℝ) * (B (ex.onThings z) (ex.onThings x) : ℝ) =
      (B x w : ℝ) * (B z x : ℝ) := by
    have h := ex.keeps (w, z) x
    rw [hex] at h
    exact h
  have k2 : (B (ex.onThings x) (ex.onThings y) : ℝ) * (B (ex.onThings z) (ex.onThings x) : ℝ) =
      (B x y : ℝ) * (B z x : ℝ) := by
    have h := ex.keeps (y, z) x
    rw [hex] at h
    exact h
  have hz' : B (ex.onThings z) (ex.onThings x) = 1 := by
    rcases B_eq_zero_or_one (ex.onThings z) (ex.onThings x) with h | h
    · rw [h, hw, hz] at k1
      norm_num at k1
    · exact h
  rw [hz', hz] at k2
  simpa using k2

/-! ## Two families of exchanges: the translations and the renamings of the lines -/

/-- The symmetric difference of two even sets of lines is even. -/
theorem even_symmDiff_vtx : ∀ S a : Vtx, Even (symmDiff S.1 a.1).card := by
  decide +kernel

/-- The translation of a point by an even set `a`: `S ↦ S △ a`. -/
def translatePoint (a S : Vtx) : Vtx := ⟨symmDiff S.1 a.1, even_symmDiff_vtx S a⟩

theorem translatePoint_translatePoint (a S : Vtx) : translatePoint a (translatePoint a S) = S := by
  apply Subtype.ext
  show symmDiff (symmDiff S.1 a.1) a.1 = S.1
  rw [symmDiff_symmDiff_cancel_right]

/-- The translation by `P △ R` carries `R` to `P`. -/
theorem translatePoint_translatePoint_left (R P : Vtx) :
    translatePoint (translatePoint P R) R = P := by
  apply Subtype.ext
  show symmDiff R.1 (symmDiff R.1 P.1) = P.1
  rw [symmDiff_symmDiff_cancel_left]

theorem translatePoint_self : ∀ P : Vtx, translatePoint P P = vEmpty := by
  decide +kernel

theorem translatePoint_vEmpty : ∀ P : Vtx, translatePoint P vEmpty = P := by
  decide +kernel

theorem translatePoint_eq_self_iff : ∀ P Y : Vtx, translatePoint P Y = P ↔ Y = vEmpty := by
  decide +kernel

theorem translatePoint_eq_vEmpty_iff : ∀ P Y : Vtx, translatePoint P Y = vEmpty ↔ Y = P := by
  decide +kernel

/-- The step goes with a translation. -/
theorem step_translatePoint (a S : Vtx) (t : Fin 5) :
    step (translatePoint a S) t = translatePoint a (step S t) := by
  apply Subtype.ext
  show symmDiff (symmDiff S.1 a.1) (g t) = symmDiff (symmDiff S.1 (g t)) a.1
  rw [symmDiff_right_comm]

/-- **The translation of the arrivals by an even set** `a`: `(S, t) ↦ (S △ a, t)`, a permutation of the
eighty arrivals (its own inverse). -/
def translate (a : Vtx) : Equiv.Perm Flag where
  toFun x := (translatePoint a x.1, x.2)
  invFun x := (translatePoint a x.1, x.2)
  left_inv x := by
    show (translatePoint a (translatePoint a x.1), x.2) = x
    rw [translatePoint_translatePoint]
  right_inv x := by
    show (translatePoint a (translatePoint a x.1), x.2) = x
    rw [translatePoint_translatePoint]

theorem translate_apply (a : Vtx) (x : Flag) : translate a x = (translatePoint a x.1, x.2) := rfl

theorem translate_translate (a : Vtx) (x : Flag) : translate a (translate a x) = x := by
  show (translatePoint a (translatePoint a x.1), x.2) = x
  rw [translatePoint_translatePoint]

theorem translate_eq_iff (a : Vtx) (x y : Flag) : translate a x = y ↔ x = translate a y := by
  constructor
  · rintro rfl
    rw [translate_translate]
  · rintro rfl
    rw [translate_translate]

/-- **The translations are exchanges of the walk.** -/
theorem isWalkExchange_translate (a : Vtx) : IsWalkExchange (translate a) := by
  intro x y
  have key : (symmDiff x.1.1 a.1 = symmDiff (symmDiff y.1.1 a.1) (g x.2)) ↔
      (x.1.1 = symmDiff y.1.1 (g x.2)) := by
    rw [symmDiff_right_comm, symmDiff_left_inj]
  show (if x.2 ≠ y.2 ∧ symmDiff x.1.1 a.1 = symmDiff (symmDiff y.1.1 a.1) (g x.2) then 1 else 0) =
    (if x.2 ≠ y.2 ∧ x.1.1 = symmDiff y.1.1 (g x.2) then 1 else 0)
  simp only [key]

/-- The image of a point under a renaming `π` of the five lines: the image of the set. -/
def renamePoint (π : Equiv.Perm (Fin 5)) (S : Vtx) : Vtx :=
  ⟨S.1.map π.toEmbedding, by rw [Finset.card_map]; exact S.2⟩

/-- The renamed point is the image of the set under the renaming. -/
theorem renamePoint_val (π : Equiv.Perm (Fin 5)) (S : Vtx) : (renamePoint π S).1 = S.1.image π := by
  simp [renamePoint, Finset.map_eq_image]

theorem renamePoint_symm_renamePoint (π : Equiv.Perm (Fin 5)) (S : Vtx) :
    renamePoint π.symm (renamePoint π S) = S := by
  apply Subtype.ext
  ext i
  simp [renamePoint, Finset.mem_map_equiv]

theorem renamePoint_renamePoint_symm (π : Equiv.Perm (Fin 5)) (S : Vtx) :
    renamePoint π (renamePoint π.symm S) = S := by
  apply Subtype.ext
  ext i
  simp [renamePoint, Finset.mem_map_equiv]

theorem renamePoint_vEmpty (π : Equiv.Perm (Fin 5)) : renamePoint π vEmpty = vEmpty :=
  Subtype.ext (Finset.map_empty _)

theorem renamePoint_eq_vEmpty_iff (π : Equiv.Perm (Fin 5)) (S : Vtx) :
    renamePoint π S = vEmpty ↔ S = vEmpty := by
  rw [Subtype.ext_iff, Subtype.ext_iff]
  show S.1.map π.toEmbedding = ∅ ↔ S.1 = ∅
  exact Finset.map_eq_empty

/-- **The renaming of the arrivals by a renaming `π` of the five lines**: `(S, t) ↦ (π S, π t)`, with
`π S` the image of the set `S`; a permutation of the eighty arrivals for every `π`, odd or even. -/
def rename (π : Equiv.Perm (Fin 5)) : Equiv.Perm Flag where
  toFun x := (renamePoint π x.1, π x.2)
  invFun x := (renamePoint π.symm x.1, π.symm x.2)
  left_inv x := by
    show (renamePoint π.symm (renamePoint π x.1), π.symm (π x.2)) = x
    rw [renamePoint_symm_renamePoint, Equiv.symm_apply_apply]
  right_inv x := by
    show (renamePoint π (renamePoint π.symm x.1), π (π.symm x.2)) = x
    rw [renamePoint_renamePoint_symm, Equiv.apply_symm_apply]

theorem rename_apply (π : Equiv.Perm (Fin 5)) (x : Flag) :
    rename π x = (renamePoint π x.1, π x.2) := rfl

/-- A renaming of the lines carries `g t` to `g (π t)`. -/
theorem map_g (π : Equiv.Perm (Fin 5)) (t : Fin 5) : (g t).map π.toEmbedding = g (π t) := by
  ext i
  simp [g]

/-- A renaming of the lines goes with the symmetric difference. -/
theorem map_symmDiff (π : Equiv.Perm (Fin 5)) (A C : Finset (Fin 5)) :
    (symmDiff A C).map π.toEmbedding = symmDiff (A.map π.toEmbedding) (C.map π.toEmbedding) := by
  ext i
  simp only [Finset.mem_map_equiv, Finset.mem_symmDiff]

/-- **The step goes with a renaming of the lines**: `π (step S t) = step (π S) (π t)`. -/
theorem renamePoint_step (π : Equiv.Perm (Fin 5)) (S : Vtx) (t : Fin 5) :
    renamePoint π (step S t) = step (renamePoint π S) (π t) := by
  apply Subtype.ext
  show (symmDiff S.1 (g t)).map π.toEmbedding = symmDiff (S.1.map π.toEmbedding) (g (π t))
  rw [map_symmDiff, map_g]

/-- **The renamings of the lines are exchanges of the walk**, the odd ones as well. -/
theorem isWalkExchange_rename (π : Equiv.Perm (Fin 5)) : IsWalkExchange (rename π) := by
  intro x y
  have key : (x.1.1.map π.toEmbedding = symmDiff (y.1.1.map π.toEmbedding) (g (π x.2))) ↔
      (x.1.1 = symmDiff y.1.1 (g x.2)) := by
    rw [← map_g π x.2, ← map_symmDiff, Finset.map_inj]
  have key2 : (π x.2 ≠ π y.2) ↔ (x.2 ≠ y.2) := not_congr (Equiv.apply_eq_iff_eq π)
  show (if π x.2 ≠ π y.2 ∧ x.1.1.map π.toEmbedding = symmDiff (y.1.1.map π.toEmbedding) (g (π x.2))
      then 1 else 0) = (if x.2 ≠ y.2 ∧ x.1.1 = symmDiff y.1.1 (g x.2) then 1 else 0)
  simp only [key, key2]

/-! ## The reference of a turn -/

/-- The arrivals at the point of a turn. -/
def atPoint (e : RestEnergy.Turn) : Finset Flag := Finset.univ.filter fun a => a.1 = e.1.1.1

/-- The two arrivals along the line by which a turn leaves (at its own point, and at the other end). -/
def alongLine (e : RestEnergy.Turn) : Finset Flag := {(e.1.1.1, e.1.2), e.target}

theorem mem_atPoint (e : RestEnergy.Turn) (a : Flag) : a ∈ atPoint e ↔ a.1 = e.1.1.1 := by
  simp only [atPoint, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_alongLine (e : RestEnergy.Turn) (a : Flag) :
    a ∈ alongLine e ↔ a = (e.1.1.1, e.1.2) ∨ a = e.target := by
  simp only [alongLine, Finset.mem_insert, Finset.mem_singleton]

/-- **The reference of a turn**: what the exchanges that keep the arrivals at its point make of its arrival,
together with what the exchanges that keep the two arrivals along its line make of its departure. -/
def InReference (e : RestEnergy.Turn) (a : Flag) : Prop :=
  (∃ φ : Equiv.Perm Flag, IsWalkExchange φ ∧ (∀ x, φ x ∈ atPoint e ↔ x ∈ atPoint e) ∧ φ e.1.1 = a) ∨
  (∃ φ : Equiv.Perm Flag, IsWalkExchange φ ∧ (∀ x, φ x ∈ alongLine e ↔ x ∈ alongLine e) ∧ φ e.target = a)

open Classical in
/-- The reference of a turn as a finite set: the arrivals with `InReference` (decided classically;
`reference_eq` gives the decidable form). -/
noncomputable def reference (e : RestEnergy.Turn) : Finset Flag :=
  Finset.univ.filter fun a => InReference e a

theorem mem_reference (e : RestEnergy.Turn) (a : Flag) : a ∈ reference e ↔ InReference e a := by
  classical
  simp only [reference, Finset.mem_filter, Finset.mem_univ, true_and]

/-! ## The two orbits -/

/-- **The first orbit**: the exchanges of the walk that keep the arrivals at the point of a turn carry its
arrival to exactly the five arrivals at that point. -/
theorem orbit_atPoint (e : RestEnergy.Turn) (a : Flag) :
    (∃ φ : Equiv.Perm Flag, IsWalkExchange φ ∧ (∀ x, φ x ∈ atPoint e ↔ x ∈ atPoint e) ∧ φ e.1.1 = a) ↔
      a ∈ atPoint e := by
  constructor
  · rintro ⟨φ, -, hφ, rfl⟩
    exact (hφ e.1.1).2 ((mem_atPoint e e.1.1).2 rfl)
  · intro ha
    rw [mem_atPoint] at ha
    refine ⟨translate e.1.1.1 * rename (Equiv.swap e.1.1.2 a.2) * translate e.1.1.1,
      ((isWalkExchange_translate _).mul (isWalkExchange_rename _)).mul (isWalkExchange_translate _),
      fun x => ?_, ?_⟩
    · rw [mem_atPoint, mem_atPoint]
      show translatePoint e.1.1.1 (renamePoint (Equiv.swap e.1.1.2 a.2)
          (translatePoint e.1.1.1 x.1)) = e.1.1.1 ↔ x.1 = e.1.1.1
      rw [translatePoint_eq_self_iff, renamePoint_eq_vEmpty_iff, translatePoint_eq_vEmpty_iff]
    · show (translatePoint e.1.1.1 (renamePoint (Equiv.swap e.1.1.2 a.2)
          (translatePoint e.1.1.1 e.1.1.1)), Equiv.swap e.1.1.2 a.2 e.1.1.2) = a
      rw [translatePoint_self, renamePoint_vEmpty, translatePoint_vEmpty, Equiv.swap_apply_left, ← ha]

/-- The even set of the four lines other than `s`: the translation by it moves along the line `s`. -/
def lineSet (s : Fin 5) : Vtx := ⟨g s, by rw [card_g]; exact ⟨2, rfl⟩⟩

/-- The translation by the line of a turn carries the arrival at its point along that line to the arrival
to which the turn leads. -/
theorem translate_departure (e : RestEnergy.Turn) :
    translate (lineSet e.1.2) (e.1.1.1, e.1.2) = e.target := rfl

theorem translate_target (e : RestEnergy.Turn) :
    translate (lineSet e.1.2) e.target = (e.1.1.1, e.1.2) := by
  rw [← translate_departure e, translate_translate]

/-- **The second orbit**: the exchanges of the walk that keep the two arrivals along the line of a turn
carry the arrival to which it leads to exactly those two arrivals. -/
theorem orbit_alongLine (e : RestEnergy.Turn) (a : Flag) :
    (∃ φ : Equiv.Perm Flag, IsWalkExchange φ ∧ (∀ x, φ x ∈ alongLine e ↔ x ∈ alongLine e) ∧
      φ e.target = a) ↔ a ∈ alongLine e := by
  constructor
  · rintro ⟨φ, -, hφ, rfl⟩
    exact (hφ e.target).2 ((mem_alongLine e e.target).2 (Or.inr rfl))
  · intro ha
    rw [mem_alongLine] at ha
    rcases ha with rfl | rfl
    · refine ⟨translate (lineSet e.1.2), isWalkExchange_translate _, fun x => ?_, translate_target e⟩
      rw [mem_alongLine, mem_alongLine, translate_eq_iff, translate_eq_iff, translate_departure,
        translate_target]
      exact or_comm
    · exact ⟨1, isWalkExchange_one, fun x => Iff.rfl, rfl⟩

/-! ## The reference -/

theorem inReference_iff (e : RestEnergy.Turn) (a : Flag) :
    InReference e a ↔ a ∈ atPoint e ∨ a ∈ alongLine e :=
  or_congr (orbit_atPoint e a) (orbit_alongLine e a)

/-- **The reference of a turn is the five arrivals at its point and the two along its line.** -/
theorem reference_eq (e : RestEnergy.Turn) : reference e = atPoint e ∪ alongLine e := by
  ext a
  rw [mem_reference, inReference_iff, Finset.mem_union]

/-- **The reference does not depend on the line by which a turn arrives**: two turns at one point that
leave along one line have one reference. -/
theorem reference_eq_of_point_line (e e' : RestEnergy.Turn) (hP : e.1.1.1 = e'.1.1.1)
    (hs : e.1.2 = e'.1.2) : reference e = reference e' := by
  rw [reference_eq, reference_eq]
  have h1 : atPoint e = atPoint e' := by
    ext a
    rw [mem_atPoint, mem_atPoint, hP]
  have h2 : alongLine e = alongLine e' := by
    simp only [alongLine, RestEnergy.Turn.target, hP, hs]
  rw [h1, h2]

/-- The turn at the origin that arrives along `k` and leaves along `h`. -/
def originTurn (k h : Fin 5) (hkh : h ≠ k) : RestEnergy.Turn := ⟨((vEmpty, k), h), hkh⟩

theorem origin_arrivals : ∀ h : Fin 5, ∀ x : Flag,
    (x.1 = vEmpty ∨ x = (vEmpty, h) ∨ x = (step vEmpty h, h)) ↔
      (x.1.1 = ∅ ∨ (x.1.1 = g h ∧ x.2 = h)) := by
  decide +kernel

/-- **At the origin the reference is the set of arrivals that the source records.** -/
theorem reference_originTurn (k h : Fin 5) (hkh : h ≠ k) :
    reference (originTurn k h hkh) = RestEnergy.sourceArrivals h := by
  rw [reference_eq]
  ext x
  rw [Finset.mem_union, mem_atPoint, mem_alongLine]
  simp only [RestEnergy.sourceArrivals, Finset.mem_filter, Finset.mem_univ, true_and]
  exact origin_arrivals h x

/-- The retained arrivals `K h` are the complement of the reference of the turn at the origin. -/
theorem K_eq_compl_reference (k h : Fin 5) (hkh : h ≠ k) :
    Problem.FirstSteps.K h = (reference (originTurn k h hkh))ᶜ := by
  rw [reference_originTurn, RestEnergy.sourceArrivals_eq_compl, compl_compl]

/-- A turn is retained exactly when it starts outside the reference of the turn at the origin. -/
theorem retained_iff (k h : Fin 5) (hkh : h ≠ k) (τ : RestEnergy.Turn) :
    Recurrence.Retained h τ ↔ τ.1.1 ∉ reference (originTurn k h hkh) := by
  rw [reference_originTurn]
  simp only [Recurrence.Retained, RestEnergy.sourceArrivals, Finset.mem_filter, Finset.mem_univ,
    true_and]

/-! ## An exchange carries the reference with the turn -/

/-- The image of a turn under the translation by an even set (a turn again). -/
def translateTurn (a : Vtx) (e : RestEnergy.Turn) : RestEnergy.Turn := ⟨(translate a e.1.1, e.1.2), e.2⟩

/-- The image of a turn under a renaming of the lines (a turn again). -/
def renameTurn (π : Equiv.Perm (Fin 5)) (e : RestEnergy.Turn) : RestEnergy.Turn :=
  ⟨(rename π e.1.1, π e.1.2), fun h => e.2 (π.injective h)⟩

theorem translateTurn_translateTurn (a : Vtx) (e : RestEnergy.Turn) :
    translateTurn a (translateTurn a e) = e :=
  Subtype.ext (Prod.ext (translate_translate a e.1.1) rfl)

/-- The translation of the turns, as a permutation of the turns. -/
def translateTurnPerm (a : Vtx) : Equiv.Perm RestEnergy.Turn where
  toFun := translateTurn a
  invFun := translateTurn a
  left_inv := translateTurn_translateTurn a
  right_inv := translateTurn_translateTurn a

theorem target_translateTurn (a : Vtx) (e : RestEnergy.Turn) :
    (translateTurn a e).target = translate a e.target := by
  show (step (translatePoint a e.1.1.1) e.1.2, e.1.2) = (translatePoint a (step e.1.1.1 e.1.2), e.1.2)
  rw [step_translatePoint]

theorem target_renameTurn (π : Equiv.Perm (Fin 5)) (e : RestEnergy.Turn) :
    (renameTurn π e).target = rename π e.target := by
  show (step (renamePoint π e.1.1.1) (π e.1.2), π e.1.2) =
    (renamePoint π (step e.1.1.1 e.1.2), π e.1.2)
  rw [renamePoint_step]

theorem atPoint_translateTurn (a : Vtx) (e : RestEnergy.Turn) :
    atPoint (translateTurn a e) = (atPoint e).map (translate a).toEmbedding := by
  ext x
  rw [Finset.mem_map_equiv, mem_atPoint, mem_atPoint]
  show x.1 = translatePoint a e.1.1.1 ↔ translatePoint a x.1 = e.1.1.1
  constructor
  · intro hx
    rw [hx, translatePoint_translatePoint]
  · intro hx
    rw [← hx, translatePoint_translatePoint]

theorem alongLine_translateTurn (a : Vtx) (e : RestEnergy.Turn) :
    alongLine (translateTurn a e) = (alongLine e).map (translate a).toEmbedding := by
  rw [alongLine, alongLine, Finset.map_insert, Finset.map_singleton, target_translateTurn]
  rfl

theorem atPoint_renameTurn (π : Equiv.Perm (Fin 5)) (e : RestEnergy.Turn) :
    atPoint (renameTurn π e) = (atPoint e).map (rename π).toEmbedding := by
  ext x
  rw [Finset.mem_map_equiv, mem_atPoint, mem_atPoint]
  show x.1 = renamePoint π e.1.1.1 ↔ renamePoint π.symm x.1 = e.1.1.1
  constructor
  · intro hx
    rw [hx, renamePoint_symm_renamePoint]
  · intro hx
    rw [← hx, renamePoint_renamePoint_symm]

theorem alongLine_renameTurn (π : Equiv.Perm (Fin 5)) (e : RestEnergy.Turn) :
    alongLine (renameTurn π e) = (alongLine e).map (rename π).toEmbedding := by
  rw [alongLine, alongLine, Finset.map_insert, Finset.map_singleton, target_renameTurn]
  rfl

/-- **The reference of the translate of a turn is the translate of its reference.** -/
theorem reference_translateTurn (a : Vtx) (e : RestEnergy.Turn) :
    reference (translateTurn a e) = (reference e).map (translate a).toEmbedding := by
  rw [reference_eq, reference_eq, Finset.map_union, atPoint_translateTurn, alongLine_translateTurn]

/-- **The reference of a renamed turn is the renamed reference.** -/
theorem reference_renameTurn (π : Equiv.Perm (Fin 5)) (e : RestEnergy.Turn) :
    reference (renameTurn π e) = (reference e).map (rename π).toEmbedding := by
  rw [reference_eq, reference_eq, Finset.map_union, atPoint_renameTurn, alongLine_renameTurn]

theorem mem_reference_translateTurn (a : Vtx) (e : RestEnergy.Turn) (x : Flag) :
    x ∈ reference (translateTurn a e) ↔ translate a x ∈ reference e := by
  rw [reference_translateTurn, Finset.mem_map_equiv]
  exact Iff.rfl

theorem card_reference_translateTurn (a : Vtx) (e : RestEnergy.Turn) :
    (reference (translateTurn a e)).card = (reference e).card := by
  rw [reference_translateTurn, Finset.card_map]

/-- **Every turn is the translate of a turn at the origin**: of the turn with its two lines, by its point. -/
theorem eq_translateTurn_originTurn (e : RestEnergy.Turn) :
    e = translateTurn e.1.1.1 (originTurn e.1.1.2 e.1.2 e.2) :=
  Subtype.ext (Prod.ext (Prod.ext (translatePoint_vEmpty e.1.1.1).symm rfl) rfl)

theorem exists_translateTurn_originTurn (e : RestEnergy.Turn) :
    ∃ (a : Vtx) (k h : Fin 5) (hkh : h ≠ k), e = translateTurn a (originTurn k h hkh) :=
  ⟨e.1.1.1, e.1.1.2, e.1.2, e.2, eq_translateTurn_originTurn e⟩

/-- A renaming of the lines carries two different lines to any two different lines. -/
theorem exists_perm_pair (k s k' s' : Fin 5) (hs : s ≠ k) (hs' : s' ≠ k') :
    ∃ π : Equiv.Perm (Fin 5), π k = k' ∧ π s = s' := by
  refine ⟨Equiv.swap (Equiv.swap k k' s) s' * Equiv.swap k k', ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h
      exact hs ((Equiv.swap k k').injective (h.symm.trans (Equiv.swap_apply_left k k').symm))
    · exact fun h => hs' h.symm
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

/-- **Every two turns are images of one another**: a renaming of the lines followed by a translation. -/
theorem exists_rename_translate (e e' : RestEnergy.Turn) :
    ∃ (π : Equiv.Perm (Fin 5)) (a : Vtx), translateTurn a (renameTurn π e) = e' := by
  obtain ⟨π, hk, hs⟩ := exists_perm_pair e.1.1.2 e.1.2 e'.1.1.2 e'.1.2 e.2 e'.2
  exact ⟨π, translatePoint e'.1.1.1 (renamePoint π e.1.1.1),
    Subtype.ext (Prod.ext (Prod.ext
      (translatePoint_translatePoint_left (renamePoint π e.1.1.1) e'.1.1.1) hk) hs)⟩

/-- **The reference of every turn has six arrivals**, carried from the turn at the origin. -/
theorem card_reference (e : RestEnergy.Turn) : (reference e).card = 6 := by
  obtain ⟨a, k, h, hkh, rfl⟩ := exists_translateTurn_originTurn e
  rw [card_reference_translateTurn, reference_originTurn, RestEnergy.card_sourceArrivals]

/-! ## The count of detections, read on the reference -/

/-- **The library's count of detections, read on the reference**: once for each arrival of the reference
and once more along the recorded line, nothing on a turn that starts in the reference. -/
theorem detections_eq_reference (k h : Fin 5) (hkh : h ≠ k) (τ : RestEnergy.Turn) :
    RestEnergy.detections h τ =
      if τ.1.1 ∈ reference (originTurn k h hkh) then 0
      else (reference (originTurn k h hkh)).card + (if τ.1.2 = h then 1 else 0) := by
  rw [reference_originTurn, RestEnergy.card_sourceArrivals, RestEnergy.detections]

/-! ## The counts are the same for every turn -/

theorem card_outside_translateTurn (a : Vtx) (e : RestEnergy.Turn) :
    (Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.1 ∉ reference (translateTurn a e)).card =
      (Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.1 ∉ reference e).card := by
  rw [Finset.card_filter, Finset.card_filter]
  refine Fintype.sum_equiv (translateTurnPerm a) _ _ (fun τ => ?_)
  simp only [mem_reference_translateTurn]
  rfl

theorem card_outside_along_translateTurn (a : Vtx) (e : RestEnergy.Turn) (s : Fin 5) :
    ((Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.1 ∉ reference (translateTurn a e)).filter
        fun τ => τ.1.2 = s).card =
      ((Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.1 ∉ reference e).filter
        fun τ => τ.1.2 = s).card := by
  rw [Finset.filter_filter, Finset.filter_filter, Finset.card_filter, Finset.card_filter]
  refine Fintype.sum_equiv (translateTurnPerm a) _ _ (fun τ => ?_)
  simp only [mem_reference_translateTurn]
  rfl

theorem sum_translateTurn (a : Vtx) (e : RestEnergy.Turn) :
    ∑ τ : RestEnergy.Turn, (if τ.1.1 ∈ reference (translateTurn a e) then 0 else
        (reference (translateTurn a e)).card + (if τ.1.2 = (translateTurn a e).1.2 then 1 else 0)) =
      ∑ τ : RestEnergy.Turn, (if τ.1.1 ∈ reference e then 0 else
        (reference e).card + (if τ.1.2 = e.1.2 then 1 else 0)) := by
  refine Fintype.sum_equiv (translateTurnPerm a) _ _ (fun τ => ?_)
  simp only [mem_reference_translateTurn, card_reference_translateTurn]
  rfl

/-- At the origin, the turns that start outside the reference are the retained turns. -/
theorem outside_originTurn (k h : Fin 5) (hkh : h ≠ k) :
    (Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.1 ∉ reference (originTurn k h hkh)) =
      Recurrence.retainedTurns h := by
  unfold Recurrence.retainedTurns
  exact Finset.filter_congr fun τ _ => (retained_iff k h hkh τ).symm

/-- **The counts on the turns hold for every turn**: `296` turns start outside its reference, `60` of them
along its own line and `59` along each other line. -/
theorem counts_outside (e : RestEnergy.Turn) :
    (Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.1 ∉ reference e).card = 296 ∧
    ((Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.1 ∉ reference e).filter
        fun τ => τ.1.2 = e.1.2).card = 60 ∧
    ∀ s : Fin 5, s ≠ e.1.2 →
      ((Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.1 ∉ reference e).filter
        fun τ => τ.1.2 = s).card = 59 := by
  obtain ⟨a, k, h, hkh, rfl⟩ := exists_translateTurn_originTurn e
  refine ⟨?_, ?_, fun s hs => ?_⟩
  · rw [card_outside_translateTurn, outside_originTurn]
    exact (Recurrence.retainedTurns_counts h).1
  · rw [card_outside_along_translateTurn, outside_originTurn]
    exact (Recurrence.retainedTurns_counts h).2.1
  · rw [card_outside_along_translateTurn, outside_originTurn]
    exact (Recurrence.retainedTurns_counts h).2.2 s hs

/-- **The sum `1836` holds for every turn**: once for each arrival of its reference and once more along
its line, on every turn that starts outside the reference. -/
theorem sum_reference (e : RestEnergy.Turn) :
    ∑ τ : RestEnergy.Turn, (if τ.1.1 ∈ reference e then 0 else
      (reference e).card + (if τ.1.2 = e.1.2 then 1 else 0)) = 1836 := by
  obtain ⟨a, k, h, hkh, rfl⟩ := exists_translateTurn_originTurn e
  rw [sum_translateTurn]
  calc _ = ∑ τ : RestEnergy.Turn, RestEnergy.detections h τ :=
        Finset.sum_congr rfl fun τ _ => (detections_eq_reference k h hkh τ).symm
    _ = 1836 := RestEnergy.sum_detections h

/-! ## The counts as facts of the turns as a kind of thing -/

/-- The turns of the walk as a kind of thing: a context is an arrival before the turn and an arrival after
the arrival to which it leads. -/
def turns : Kind RestEnergy.Turn where
  Context := Flag × Flag
  prob c τ := (B τ.1.1 c.1 : ℝ) * (B c.2 τ.target : ℝ)

/-- The arrival to which a turn leads can follow the arrival at which it starts. -/
theorem B_target (τ : RestEnergy.Turn) : B τ.target τ.1.1 = 1 :=
  (B_eq_one_iff _ _).2 ⟨τ.2, rfl⟩

/-- The turn that starts at the arrival `x` and leads to the arrival `y`, when `y` can follow `x`. -/
def turnOf (x y : Flag) (h : B y x = 1) : RestEnergy.Turn := ⟨(x, y.2), ((B_eq_one_iff y x).1 h).1⟩

theorem turnOf_target (x y : Flag) (h : B y x = 1) : (turnOf x y h).target = y := by
  have hc := (B_eq_one_iff y x).1 h
  exact Prod.ext (Subtype.ext hc.2.symm) rfl

/-- Two turns with the same arrival and the same target are one. -/
theorem turn_ext {τ σ : RestEnergy.Turn} (h1 : τ.1.1 = σ.1.1) (h2 : τ.target = σ.target) :
    τ = σ := by
  have h3 : τ.target.2 = σ.target.2 := congrArg Prod.snd h2
  exact Subtype.ext (Prod.ext h1 h3)

/-- The image of a turn under an exchange of the walk: the turn from `φ x` to `φ y` for the turn from `x`
to `y`. -/
def turnMap (φ : Equiv.Perm Flag) (hφ : IsWalkExchange φ) (τ : RestEnergy.Turn) : RestEnergy.Turn :=
  turnOf (φ τ.1.1) (φ τ.target) ((hφ τ.target τ.1.1).trans (B_target τ))

theorem turnMap_arrival (φ : Equiv.Perm Flag) (hφ : IsWalkExchange φ) (τ : RestEnergy.Turn) :
    (turnMap φ hφ τ).1.1 = φ τ.1.1 := rfl

theorem turnMap_target (φ : Equiv.Perm Flag) (hφ : IsWalkExchange φ) (τ : RestEnergy.Turn) :
    (turnMap φ hφ τ).target = φ τ.target :=
  turnOf_target _ _ _

theorem turnMap_inv (φ : Equiv.Perm Flag) (hφ : IsWalkExchange φ) (τ : RestEnergy.Turn) :
    turnMap φ⁻¹ hφ.inv (turnMap φ hφ τ) = τ :=
  turn_ext (φ.symm_apply_apply τ.1.1)
    (by rw [turnMap_target, turnMap_target]; exact φ.symm_apply_apply τ.target)

theorem turnMap_inv' (φ : Equiv.Perm Flag) (hφ : IsWalkExchange φ) (τ : RestEnergy.Turn) :
    turnMap φ hφ (turnMap φ⁻¹ hφ.inv τ) = τ :=
  turn_ext (φ.apply_symm_apply τ.1.1)
    (by rw [turnMap_target, turnMap_target]; exact φ.apply_symm_apply τ.target)

/-- An exchange of the walk, as a permutation of the turns. -/
def turnPerm (φ : Equiv.Perm Flag) (hφ : IsWalkExchange φ) : Equiv.Perm RestEnergy.Turn where
  toFun := turnMap φ hφ
  invFun := turnMap φ⁻¹ hφ.inv
  left_inv := turnMap_inv φ hφ
  right_inv := turnMap_inv' φ hφ

/-- **Each exchange of the walk is an exchange of the turns as a kind of thing.** -/
def turnExchange (φ : Equiv.Perm Flag) (hφ : IsWalkExchange φ) : turns.Exchange where
  onThings := turnPerm φ hφ
  onContexts := Equiv.prodCongr φ φ
  keeps c τ := by
    show (B (turnMap φ hφ τ).1.1 (φ c.1) : ℝ) * (B (φ c.2) (turnMap φ hφ τ).target : ℝ) =
      (B τ.1.1 c.1 : ℝ) * (B c.2 τ.target : ℝ)
    rw [turnMap_arrival, turnMap_target, hφ, hφ]

theorem turnMap_translate_rename (a : Vtx) (π : Equiv.Perm (Fin 5)) (τ : RestEnergy.Turn) :
    turnMap (translate a * rename π) ((isWalkExchange_translate a).mul (isWalkExchange_rename π)) τ =
      translateTurn a (renameTurn π τ) :=
  turn_ext rfl (by rw [turnMap_target, target_translateTurn, target_renameTurn, Equiv.Perm.mul_apply])

/-- **On the turns as a kind of thing, a fact is a quantity with one value on every turn**: the exchanges
of the walk are exchanges of the kind and carry every turn to every other. -/
theorem isFact_turns_iff {α : Type*} (f : RestEnergy.Turn → α) :
    turns.IsFact f ↔ ∀ e e' : RestEnergy.Turn, f e = f e' := by
  constructor
  · intro hf e e'
    obtain ⟨π, a, he'⟩ := exists_rename_translate e e'
    have h1 := hf (turnExchange (translate a * rename π)
      ((isWalkExchange_translate a).mul (isWalkExchange_rename π))) e
    have h2 : (turnExchange (translate a * rename π)
        ((isWalkExchange_translate a).mul (isWalkExchange_rename π))).onThings e = e' :=
      (turnMap_translate_rename a π e).trans he'
    rw [h2] at h1
    exact h1.symm
  · intro hf ex x
    exact hf _ _

/-- **The counts are facts**: every exchange of the turns as a kind of thing keeps them. -/
theorem isFact_counts :
    turns.IsFact (fun e => (Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.1 ∉ reference e).card) ∧
    turns.IsFact (fun e => ((Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.1 ∉ reference e).filter
      fun τ => τ.1.2 = e.1.2).card) ∧
    turns.IsFact (fun e => ∀ s : Fin 5, s ≠ e.1.2 →
      ((Finset.univ.filter fun τ : RestEnergy.Turn => τ.1.1 ∉ reference e).filter
        fun τ => τ.1.2 = s).card = 59) ∧
    turns.IsFact (fun e => ∑ τ : RestEnergy.Turn, (if τ.1.1 ∈ reference e then 0 else
      (reference e).card + (if τ.1.2 = e.1.2 then 1 else 0))) := by
  refine ⟨(isFact_turns_iff _).2 fun e e' => ?_, (isFact_turns_iff _).2 fun e e' => ?_,
    (isFact_turns_iff _).2 fun e e' => ?_, (isFact_turns_iff _).2 fun e e' => ?_⟩
  · exact (counts_outside e).1.trans (counts_outside e').1.symm
  · exact (counts_outside e).2.1.trans (counts_outside e').2.1.symm
  · exact propext ⟨fun _ => (counts_outside e').2.2, fun _ => (counts_outside e).2.2⟩
  · exact (sum_reference e).trans (sum_reference e').symm

/-! ## The exchanges of the arrivals as a kind of thing are all the permutations -/

theorem step_step (S : Vtx) (t : Fin 5) : step (step S t) t = S := by
  apply Subtype.ext
  show symmDiff (symmDiff S.1 (g t)) (g t) = S.1
  rw [symmDiff_symmDiff_cancel_right]

/-- The context of an arrival `a` with the line `u` before it and the line `s` after it: the arrival along
`u` at the point from which `a` comes, and the arrival along `s` after `a`. -/
def context (a : Flag) (u s : Fin 5) : Flag × Flag := ((step a.1 a.2, u), (step a.1 s, s))

/-- The contexts indexed by an arrival and two lines. -/
def contextOf (q : Flag × Fin 5 × Fin 5) : Flag × Flag := context q.1 q.2.1 q.2.2

theorem eq_of_step_step : ∀ (A : Vtx) (t t' : Fin 5),
    A.1 = symmDiff (symmDiff A.1 (g t)) (g t') → t = t' := by
  decide +kernel

theorem context_injective : Function.Injective contextOf := by
  rintro ⟨a, u, s⟩ ⟨a', u', s'⟩ h
  simp only [contextOf, context, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have ha1 : a.1 = a'.1 := by
    calc a.1 = step (step a.1 s) s := (step_step _ _).symm
      _ = step (step a'.1 s') s := by rw [h3]
      _ = step (step a'.1 s') s' := by rw [h4]
      _ = a'.1 := step_step _ _
  have ha2 : a.2 = a'.2 := by
    have e1 : symmDiff a.1.1 (g a.2) = symmDiff a'.1.1 (g a'.2) := congrArg Subtype.val h1
    rw [ha1] at e1
    exact g_inj _ _ (symmDiff_right_inj.1 e1)
  rw [Prod.ext ha1 ha2, h2, h4]

/-- In the context of the arrival `a` with the lines `u`, `s`, the arrival `b` gives the result one exactly
when it is `a` and the two lines differ from the line of `a`. -/
theorem arrivals_prob_context (a : Flag) (u s : Fin 5) (b : Flag) :
    arrivals.prob (context a u s) b = if b = a ∧ u ≠ a.2 ∧ s ≠ a.2 then 1 else 0 := by
  show (B b (step a.1 a.2, u) : ℝ) * (B (step a.1 s, s) b : ℝ) = _
  split_ifs with hb
  · obtain ⟨hba, hu, hs⟩ := hb
    rw [hba]
    have h1 : B a (step a.1 a.2, u) = 1 := by
      rw [B_eq_one_iff]
      refine ⟨fun h => hu h.symm, ?_⟩
      show a.1.1 = symmDiff (symmDiff a.1.1 (g a.2)) (g a.2)
      rw [symmDiff_symmDiff_cancel_right]
    have h2 : B (step a.1 s, s) a = 1 := (B_eq_one_iff _ _).2 ⟨hs, rfl⟩
    rw [h1, h2]
    norm_num
  · rcases B_eq_zero_or_one b (step a.1 a.2, u) with h1 | h1
    · rw [h1]
      norm_num
    rcases B_eq_zero_or_one (step a.1 s, s) b with h2 | h2
    · rw [h2]
      norm_num
    exfalso
    obtain ⟨hu, hb1⟩ := (B_eq_one_iff _ _).1 h1
    obtain ⟨hs, hb2⟩ := (B_eq_one_iff _ _).1 h2
    have hu' : b.2 ≠ u := hu
    have hb1' : b.1.1 = symmDiff (symmDiff a.1.1 (g a.2)) (g b.2) := hb1
    have hs' : s ≠ b.2 := hs
    have hb2' : symmDiff a.1.1 (g s) = symmDiff b.1.1 (g s) := hb2
    have e1 : a.1.1 = b.1.1 := symmDiff_left_inj.1 hb2'
    have e2 : a.2 = b.2 := eq_of_step_step a.1 a.2 b.2 (e1.trans hb1')
    exact hb ⟨Prod.ext (Subtype.ext e1.symm) e2.symm, fun h => hu' (e2.symm.trans h.symm),
      fun h => hs' (h.trans e2)⟩

/-- A context in which some arrival gives a result other than zero is one of the contexts of that
arrival. -/
theorem mem_range_contextOf (c : Flag × Flag) (b : Flag) (hc : arrivals.prob c b ≠ 0) :
    c ∈ Set.range contextOf := by
  have hc' : (B b c.1 : ℝ) * (B c.2 b : ℝ) ≠ 0 := hc
  have h1 : B b c.1 = 1 := by
    rcases B_eq_zero_or_one b c.1 with h | h
    · rw [h] at hc'
      simp at hc'
    · exact h
  have h2 : B c.2 b = 1 := by
    rcases B_eq_zero_or_one c.2 b with h | h
    · rw [h] at hc'
      simp at hc'
    · exact h
  obtain ⟨-, hb1⟩ := (B_eq_one_iff _ _).1 h1
  obtain ⟨-, hb2⟩ := (B_eq_one_iff _ _).1 h2
  refine ⟨(b, c.1.2, c.2.2), ?_⟩
  show ((step b.1 b.2, c.1.2), (step b.1 c.2.2, c.2.2)) = c
  have e1 : step b.1 b.2 = c.1.1 := by
    apply Subtype.ext
    show symmDiff b.1.1 (g b.2) = c.1.1.1
    rw [hb1, symmDiff_symmDiff_cancel_right]
  have e2 : step b.1 c.2.2 = c.2.1 := Subtype.ext hb2.symm
  rw [e1, e2]

/-- The renaming of the indices of the contexts that goes with a renaming `θ` of the arrivals. -/
def contextRenaming (θ : Equiv.Perm Flag) : Equiv.Perm (Flag × Fin 5 × Fin 5) :=
  Equiv.prodShear θ fun a => Equiv.prodCongr (Equiv.swap a.2 (θ a).2) (Equiv.swap a.2 (θ a).2)

open Classical in
/-- The renaming of the contexts that goes with a renaming `θ` of the arrivals: the contexts of each arrival
are carried to the contexts of its image, every other context stays. -/
noncomputable def contextPerm (θ : Equiv.Perm Flag) : Equiv.Perm (Flag × Flag) :=
  (contextRenaming θ).extendDomain (Equiv.ofInjective contextOf context_injective)

open Classical in
theorem contextPerm_contextOf (θ : Equiv.Perm Flag) (q : Flag × Fin 5 × Fin 5) :
    contextPerm θ (contextOf q) = contextOf (contextRenaming θ q) :=
  Equiv.Perm.extendDomain_apply_image (contextRenaming θ)
    (Equiv.ofInjective contextOf context_injective) q

open Classical in
theorem contextPerm_of_not_mem (θ : Equiv.Perm Flag) (c : Flag × Flag)
    (hc : c ∉ Set.range contextOf) : contextPerm θ c = c :=
  Equiv.Perm.extendDomain_apply_not_subtype (contextRenaming θ)
    (Equiv.ofInjective contextOf context_injective) hc

/-- With the contexts renamed by `contextPerm θ`, the renaming `θ` keeps every result of the arrivals as a
kind of thing. -/
theorem arrivals_prob_contextPerm (θ : Equiv.Perm Flag) (c : Flag × Flag) (b : Flag) :
    arrivals.prob (contextPerm θ c) (θ b) = arrivals.prob c b := by
  by_cases hc : c ∈ Set.range contextOf
  · obtain ⟨⟨a, u, s⟩, rfl⟩ := hc
    rw [contextPerm_contextOf]
    show arrivals.prob (context (θ a) (Equiv.swap a.2 (θ a).2 u) (Equiv.swap a.2 (θ a).2 s)) (θ b) =
      arrivals.prob (context a u s) b
    rw [arrivals_prob_context, arrivals_prob_context]
    have hσ : ∀ v, Equiv.swap a.2 (θ a).2 v ≠ (θ a).2 ↔ v ≠ a.2 := fun v => by
      have h := not_congr (Equiv.apply_eq_iff_eq (Equiv.swap a.2 (θ a).2) (x := v) (y := a.2))
      rwa [Equiv.swap_apply_left] at h
    have key : (θ b = θ a ∧ Equiv.swap a.2 (θ a).2 u ≠ (θ a).2 ∧
        Equiv.swap a.2 (θ a).2 s ≠ (θ a).2) ↔ (b = a ∧ u ≠ a.2 ∧ s ≠ a.2) := by
      rw [hσ, hσ, Equiv.apply_eq_iff_eq]
    simp only [key]
  · have h0 : ∀ b', arrivals.prob c b' = 0 := fun b' => by
      by_contra h
      exact hc (mem_range_contextOf c b' h)
    rw [contextPerm_of_not_mem θ c hc, h0, h0]

/-- The exchange of the arrivals as a kind of thing built on a permutation `θ` of the arrivals: the contexts
of each arrival are carried to the contexts of its image, the other contexts stay. -/
noncomputable def arrivalsExchange (θ : Equiv.Perm Flag) : arrivals.Exchange where
  onThings := θ
  onContexts := contextPerm θ
  keeps c b := arrivals_prob_contextPerm θ c b

/-- **Every permutation of the eighty arrivals is an exchange of the arrivals as a kind of thing.** -/
theorem exists_arrivals_exchange (θ : Equiv.Perm Flag) :
    ∃ ex : arrivals.Exchange, ex.onThings = θ :=
  ⟨arrivalsExchange θ, rfl⟩

/-- **An exchange of the arrivals as a kind of thing that is not an exchange of the walk**: the
transposition of the two arrivals at the origin along the first two lines. -/
theorem exists_arrivals_exchange_not_walk :
    ∃ ex : arrivals.Exchange, ¬ IsWalkExchange ex.onThings := by
  refine ⟨arrivalsExchange (Equiv.swap (vEmpty, 0) (vEmpty, 1)), fun h => ?_⟩
  have h1 : B (Equiv.swap ((vEmpty, 0) : Flag) (vEmpty, 1) (step vEmpty 1, 1))
      (Equiv.swap ((vEmpty, 0) : Flag) (vEmpty, 1) (vEmpty, 0)) = B (step vEmpty 1, 1) (vEmpty, 0) :=
    h (step vEmpty 1, 1) (vEmpty, 0)
  revert h1
  decide +kernel

end ClosedDescription.Reference
