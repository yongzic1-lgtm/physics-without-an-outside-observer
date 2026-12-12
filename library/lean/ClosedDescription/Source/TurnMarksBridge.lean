import ClosedDescription.Source.TurnMarks
import ClosedDescription.Ends.Markings

/-!
# The marks of a turn and the four markings written in `Markings`

The four markings of a turn written in `Markings`, `Markings.turnMarking h k = ![∅, {h}, {h, k}, C]` with `C`
the complementary lines, are marks of the turn in the sense of `TurnMarks`, each with its number of lines
(`turnMarking_isMark`), and they are the solution: a mark with `d` lines, holding the line out when `d = 1`, is
the written marking of rank `d` (`turnMarking_unique`). The three other lines of `TurnMarks` are the
complementary lines of `Markings` (`others_eq`). A statement proved for the one holds for the other.

Thing: the marks of a turn (`TurnMarks`) and the four markings of a turn written in `Markings`.
Unknown: whether the written markings are marks, and the only ones.
Uses: `TurnMarks.others`, `TurnMarks.IsMark`, `TurnMarks.isMark_iff`, `TurnMarks.mark_of_card`, `TurnMarks.mark_with_line_out`; `Markings.complLines`, `Markings.turnMarking`, `Markings.turnMarking_card`.
Gives: `TurnMarksBridge.others_eq`, `TurnMarksBridge.turnMarking_isMark`, `TurnMarksBridge.turnMarking_unique`.
-/

namespace ClosedDescription.TurnMarksBridge

/-- The three other lines of a turn are the complementary lines of `Markings`. -/
theorem others_eq (h k : Fin 5) : TurnMarks.others h k = Markings.complLines h k := rfl

/-- **The written markings are marks**, the marking of rank `d` with `d` lines. -/
theorem turnMarking_isMark {h k : Fin 5} (hhk : h ≠ k) (d : Fin 4) :
    TurnMarks.IsMark h k (Markings.turnMarking h k d) ∧ (Markings.turnMarking h k d).card = d := by
  refine ⟨(TurnMarks.isMark_iff hhk).2 ?_, Markings.turnMarking_card h k hhk d⟩
  have key : ∀ h k : Fin 5, h ≠ k → ∀ d : Fin 4,
      Disjoint (Markings.turnMarking h k d) (TurnMarks.others h k) ∨
        TurnMarks.others h k ⊆ Markings.turnMarking h k d := by
    decide +kernel
  exact key h k hhk d

/-- **The written markings are the solution**: a mark of the turn with `d` lines, holding the line out when
`d = 1`, is the written marking of rank `d`. -/
theorem turnMarking_unique {h k : Fin 5} (hhk : h ≠ k) (d : Fin 4) {D : Finset (Fin 5)}
    (hD : TurnMarks.IsMark h k D) (hcard : D.card = d) (hline : d = 1 → h ∈ D) :
    D = Markings.turnMarking h k d := by
  obtain ⟨h0, h2, h3, -⟩ := TurnMarks.mark_of_card hhk hD
  have hd : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide +kernel
  rcases hd d with rfl | rfl | rfl | rfl
  · exact h0.1 hcard
  · exact TurnMarks.mark_with_line_out hhk hD hcard (hline rfl)
  · exact h2.1 hcard
  · exact (h3.1 hcard).trans (others_eq h k)

end ClosedDescription.TurnMarksBridge
