import Mathlib

/-!
# The marks of a turn

A turn arrives by one line, its line in `k`, and leaves by another, its line out `h`; the three lines that it
does not use are `others h k`. A renaming of the five lines keeps the record of the turn when it fixes the line
out and the line in (`Keeps`). A support, a set of lines, is a mark of the turn when every such renaming carries
it onto itself (`IsMark`): a quantity on the supports that told a support from its image would tell apart lines
that the record of the turn does not tell apart.

* **The unknown**: the supports that are marks of a turn.
* **The equation**: `D.image π = D` for every renaming `π` that keeps the record of the turn.
* **The solution**: the supports that hold none or all of the three other lines (`isMark_iff`), eight of them
  (`card_marks`). Of no line, of two lines and of three lines there is exactly one mark, `∅`, `{h, k}` and
  `others h k`; of one line there are two, `{h}` and `{k}`, and the one that holds the line out is `{h}`
  (`mark_of_card`, `mark_with_line_out`). The eight are the symmetric differences of the three marks `{h}`,
  `{h, k}`, `others h k` (`marks_generated`). In general, a support is kept by every renaming that moves no line
  outside a set `C` exactly when it holds none or all of `C` (`kept_iff`).

The control: with the renamings that fix the line out only, the kept supports are those that hold none or all
of the four other lines, four of them, and `{h, k}` is not one of them (`marks_of_line_out_only`,
`card_marks_of_line_out_only`): the mark of two lines needs the line in as well as the line out.

Thing: a turn, its line out `h` and its line in `k ≠ h` among the five lines `Fin 5`, and the renamings of the five lines.
Unknown: the supports that every renaming keeping the record of the turn carries onto themselves.
Uses: Mathlib (`Finset`, `Equiv.Perm`, `Equiv.swap`).
Gives: `others`, `mem_others`, `card_others`, `Keeps`, `IsMark`, `kept_iff`, `isMark_iff`, `card_marks`, `mark_of_card`, `mark_with_line_out`, `marks_generated`, `marks_of_line_out_only`, `card_marks_of_line_out_only`.
-/

namespace ClosedDescription.TurnMarks

/-! ## The turn and the renamings that keep it -/

/-- The three lines that the turn from the line in `k` to the line out `h` does not use. -/
def others (h k : Fin 5) : Finset (Fin 5) := (Finset.univ.erase h).erase k

/-- A line is one of the others exactly when it is neither the line out nor the line in. -/
theorem mem_others {h k x : Fin 5} : x ∈ others h k ↔ x ≠ h ∧ x ≠ k := by
  have key : ∀ h k x : Fin 5, x ∈ others h k ↔ x ≠ h ∧ x ≠ k := by decide +kernel
  exact key h k x

/-- **A turn leaves three lines unused.** -/
theorem card_others {h k : Fin 5} (hhk : h ≠ k) : (others h k).card = 3 := by
  have key : ∀ h k : Fin 5, h ≠ k → (others h k).card = 3 := by decide +kernel
  exact key h k hhk

/-- A renaming of the lines keeps the record of the turn when it fixes its line out and its line in. -/
def Keeps (h k : Fin 5) (π : Equiv.Perm (Fin 5)) : Prop := π h = h ∧ π k = k

/-- A mark of the turn: a support that every renaming keeping the record of the turn carries onto itself. -/
def IsMark (h k : Fin 5) (D : Finset (Fin 5)) : Prop :=
  ∀ π : Equiv.Perm (Fin 5), Keeps h k π → D.image π = D

/-! ## The supports kept by the renamings that move no line outside a set -/

/-- A renaming that moves no line outside `C` carries every line of `C` into `C`. -/
theorem mem_of_fixes_outside {C : Finset (Fin 5)} {π : Equiv.Perm (Fin 5)}
    (hπ : ∀ x, x ∉ C → π x = x) {x : Fin 5} (hx : x ∈ C) : π x ∈ C := by
  by_contra hc
  have h1 : π (π x) = π x := hπ (π x) hc
  have h2 : π x = x := π.injective h1
  rw [h2] at hc
  exact hc hx

/-- **The kept supports.** Of the renamings that move no line outside a set `C` of lines, every one carries a
support onto itself exactly when the support holds none or all of `C`. -/
theorem kept_iff (C D : Finset (Fin 5)) :
    (∀ π : Equiv.Perm (Fin 5), (∀ x, x ∉ C → π x = x) → D.image π = D) ↔ Disjoint D C ∨ C ⊆ D := by
  constructor
  · intro hD
    by_cases hex : ∃ c ∈ C, c ∈ D
    · right
      obtain ⟨c, hcC, hcD⟩ := hex
      intro c' hc'
      have hfix : ∀ x, x ∉ C → Equiv.swap c c' x = x := fun x hx =>
        Equiv.swap_apply_of_ne_of_ne (fun e => hx (by rw [e]; exact hcC))
          (fun e => hx (by rw [e]; exact hc'))
      rw [← hD (Equiv.swap c c') hfix, Finset.mem_image]
      exact ⟨c, hcD, Equiv.swap_apply_left c c'⟩
    · left
      rw [Finset.disjoint_left]
      exact fun c hcD hcC => hex ⟨c, hcC, hcD⟩
  · intro hD π hπ
    have hmem : ∀ x, π x ∈ D ↔ x ∈ D := by
      intro x
      by_cases hx : x ∈ C
      · have hπx : π x ∈ C := mem_of_fixes_outside hπ hx
        rcases hD with hd | hd
        · exact ⟨fun h => absurd hπx (Finset.disjoint_left.1 hd h),
            fun h => absurd hx (Finset.disjoint_left.1 hd h)⟩
        · exact ⟨fun _ => hd hx, fun _ => hd hπx⟩
      · rw [hπ x hx]
    ext y
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hmem x).2 hx
    · intro hy
      refine ⟨π.symm y, (hmem (π.symm y)).1 ?_, π.apply_symm_apply y⟩
      rw [π.apply_symm_apply]
      exact hy

/-! ## The marks of a turn -/

/-- A renaming keeps the record of the turn exactly when it moves no line outside the three other lines. -/
theorem keeps_iff (h k : Fin 5) (π : Equiv.Perm (Fin 5)) :
    Keeps h k π ↔ ∀ x, x ∉ others h k → π x = x := by
  constructor
  · rintro ⟨hh, hk⟩ x hx
    rw [mem_others] at hx
    by_cases hxh : x = h
    · rw [hxh, hh]
    · have hxk : x = k := by
        by_contra hxk
        exact hx ⟨hxh, hxk⟩
      rw [hxk, hk]
  · intro hπ
    exact ⟨hπ h fun hx => (mem_others.1 hx).1 rfl, hπ k fun hx => (mem_others.1 hx).2 rfl⟩

/-- **The marks of a turn** are the supports that hold none or all of the three other lines. (The equivalence
holds for `h = k` as well; the hypothesis `h ≠ k` is the turn.) -/
theorem isMark_iff {h k : Fin 5} (_hhk : h ≠ k) {D : Finset (Fin 5)} :
    IsMark h k D ↔ Disjoint D (others h k) ∨ others h k ⊆ D := by
  unfold IsMark
  rw [← kept_iff (others h k) D]
  constructor
  · intro hD π hπ
    exact hD π ((keeps_iff h k π).2 hπ)
  · intro hD π hπ
    exact hD π ((keeps_iff h k π).1 hπ)

/-- **Eight marks.** The supports that hold none or all of the three other lines of a turn are eight. -/
theorem card_marks {h k : Fin 5} (hhk : h ≠ k) :
    (Finset.univ.filter fun D : Finset (Fin 5) => Disjoint D (others h k) ∨ others h k ⊆ D).card = 8 := by
  have key : ∀ h k : Fin 5, h ≠ k →
      (Finset.univ.filter fun D : Finset (Fin 5) =>
        Disjoint D (others h k) ∨ others h k ⊆ D).card = 8 := by
    decide +kernel
  exact key h k hhk

/-- **A mark is fixed by its number of lines**, except for one line: the mark of no line is `∅`, of two lines
`{h, k}`, of three lines the three other lines, and of one line `{h}` or `{k}`. -/
theorem mark_of_card {h k : Fin 5} (hhk : h ≠ k) {D : Finset (Fin 5)} (hD : IsMark h k D) :
    (D.card = 0 ↔ D = ∅) ∧ (D.card = 2 ↔ D = {h, k}) ∧ (D.card = 3 ↔ D = others h k) ∧
      (D.card = 1 ↔ D = {h} ∨ D = {k}) := by
  have key : ∀ h k : Fin 5, h ≠ k → ∀ D : Finset (Fin 5),
      (Disjoint D (others h k) ∨ others h k ⊆ D) →
      (D.card = 0 ↔ D = ∅) ∧ (D.card = 2 ↔ D = {h, k}) ∧ (D.card = 3 ↔ D = others h k) ∧
        (D.card = 1 ↔ D = {h} ∨ D = {k}) := by
    decide +kernel
  exact key h k hhk D ((isMark_iff hhk).1 hD)

/-- **The mark of one line that holds the line out is `{h}`.** -/
theorem mark_with_line_out {h k : Fin 5} (hhk : h ≠ k) {D : Finset (Fin 5)} (hD : IsMark h k D)
    (h1 : D.card = 1) (hh : h ∈ D) : D = {h} := by
  rcases (mark_of_card hhk hD).2.2.2.1 h1 with e | e
  · exact e
  · rw [e, Finset.mem_singleton] at hh
    exact absurd hh hhk

/-- **The eight marks are generated by the three that are not empty**: every mark is a symmetric difference of
some of `{h}`, `{h, k}` and the three other lines, and every such symmetric difference is a mark. -/
theorem marks_generated {h k : Fin 5} (hhk : h ≠ k) {D : Finset (Fin 5)} :
    IsMark h k D ↔ ∃ a b c : Bool, D = symmDiff (symmDiff (if a then {h} else ∅)
      (if b then {h, k} else ∅)) (if c then others h k else ∅) := by
  rw [isMark_iff hhk]
  have key : ∀ h k : Fin 5, h ≠ k → ∀ D : Finset (Fin 5),
      ((Disjoint D (others h k) ∨ others h k ⊆ D) ↔
        ∃ a b c : Bool, D = symmDiff (symmDiff (if a then {h} else ∅)
          (if b then {h, k} else ∅)) (if c then others h k else ∅)) := by
    decide +kernel
  exact key h k hhk D

/-! ## The control: the renamings that fix the line out only -/

/-- A renaming fixes the line `h` exactly when it moves no line outside the four other lines. -/
theorem fixes_iff (h : Fin 5) (π : Equiv.Perm (Fin 5)) :
    π h = h ↔ ∀ x, x ∉ Finset.univ.erase h → π x = x := by
  constructor
  · intro hπ x hx
    have hxh : x = h := by
      by_contra hxh
      exact hx (Finset.mem_erase.2 ⟨hxh, Finset.mem_univ x⟩)
    rw [hxh, hπ]
  · intro hπ
    exact hπ h fun hh => (Finset.mem_erase.1 hh).1 rfl

/-- **The control.** For the renamings that fix the line out `h` only, the kept supports are those that hold
none or all of the four other lines, and the support `{h, k}` is not one of them. -/
theorem marks_of_line_out_only {h k : Fin 5} (hhk : h ≠ k) :
    (∀ D : Finset (Fin 5), (∀ π : Equiv.Perm (Fin 5), π h = h → D.image π = D) ↔
        Disjoint D (Finset.univ.erase h) ∨ Finset.univ.erase h ⊆ D) ∧
      ¬ ∀ π : Equiv.Perm (Fin 5), π h = h → ({h, k} : Finset (Fin 5)).image π = {h, k} := by
  refine ⟨fun D => ?_, fun hall => ?_⟩
  · rw [← kept_iff (Finset.univ.erase h) D]
    constructor
    · intro hD π hπ
      exact hD π ((fixes_iff h π).2 hπ)
    · intro hD π hπ
      exact hD π ((fixes_iff h π).1 hπ)
  · obtain ⟨c, hc⟩ : (others h k).Nonempty := by
      rw [← Finset.card_pos, card_others hhk]
      norm_num
    have hch : c ≠ h := (mem_others.1 hc).1
    have hck : c ≠ k := (mem_others.1 hc).2
    have hfix : Equiv.swap k c h = h := Equiv.swap_apply_of_ne_of_ne hhk (Ne.symm hch)
    have h1 := hall (Equiv.swap k c) hfix
    rw [Finset.image_insert, Finset.image_singleton, hfix, Equiv.swap_apply_left] at h1
    have hk : k ∈ ({h, c} : Finset (Fin 5)) := by
      rw [h1]
      exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 rfl))
    rcases Finset.mem_insert.1 hk with e | e
    · exact hhk e.symm
    · exact hck (Finset.mem_singleton.1 e).symm

/-- With the renamings that fix the line out only, there are four kept supports. -/
theorem card_marks_of_line_out_only (h : Fin 5) :
    (Finset.univ.filter fun D : Finset (Fin 5) =>
      Disjoint D (Finset.univ.erase h) ∨ Finset.univ.erase h ⊆ D).card = 4 := by
  have key : ∀ h : Fin 5, (Finset.univ.filter fun D : Finset (Fin 5) =>
      Disjoint D (Finset.univ.erase h) ∨ Finset.univ.erase h ⊆ D).card = 4 := by
    decide +kernel
  exact key h

end ClosedDescription.TurnMarks
