import ClosedDescription.Turns.TurnWalk
import ClosedDescription.Return.RestEnergy

/-!
# The matrix of the turns and its form in `RestEnergy`

The turns and the matrix of the turns of `TurnWalk` are the objects of the same names in `RestEnergy`: the
same type of turns (`turn_eq`), the same arrival to which a turn leads (`target_eq`), and the same matrix
(`turnWalk_eq`): the entry one over the number of the other lines is the entry `1/4` written there. The
complex form `TurnWalk.turnWalkC` is that matrix read in the complex numbers (`turnWalkC_eq`). A statement
proved for the one holds for the other.

Thing: the turns and the matrix of the turns of `TurnWalk`, and the turns and the matrix of the turns of `RestEnergy`.
Unknown: whether they are the same objects.
Uses: `TurnWalk.Turn`, `TurnWalk.Turn.target`, `TurnWalk.turnWalk`, `TurnWalk.turnWalk_apply`, `TurnWalk.turnWalkC`; `RestEnergy.Turn`, `RestEnergy.Turn.target`, `RestEnergy.turnWalk`.
Gives: `TurnWalkBridge.turn_eq`, `TurnWalkBridge.target_eq`, `TurnWalkBridge.turnWalk_eq`, `TurnWalkBridge.turnWalkC_eq`.
-/

namespace ClosedDescription.TurnWalkBridge

/-- The two types of turns are one type. -/
theorem turn_eq : TurnWalk.Turn = RestEnergy.Turn := rfl

/-- A turn leads to the same arrival in both. -/
theorem target_eq (τ : TurnWalk.Turn) : TurnWalk.Turn.target τ = RestEnergy.Turn.target τ := rfl

/-- **The two matrices of the turns are one matrix.** -/
theorem turnWalk_eq : TurnWalk.turnWalk = RestEnergy.turnWalk := by
  ext τ' τ
  rw [TurnWalk.turnWalk_apply]
  rfl

/-- The complex form of the matrix of the turns is the matrix of `RestEnergy` read in the complex
numbers. -/
theorem turnWalkC_eq : TurnWalk.turnWalkC = RestEnergy.turnWalk.map (Rat.cast : ℚ → ℂ) := by
  rw [← turnWalk_eq]
  rfl

end ClosedDescription.TurnWalkBridge
