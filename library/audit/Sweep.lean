import ClosedDescription

open Lean

/-! For every constant of the environment whose name lies under `ClosedDescription` (the declarations of
the twenty modules, the instances whose names are generated, and all auxiliary constants), the axioms it
depends on, by the function behind `#print axioms`. Printed: every constant that is not on the three
standard axioms `propext`, `Classical.choice`, `Quot.sound` (or a part of them); every instance; the counts. -/

/-- Whether a constant belongs to `ClosedDescription` (also behind a private prefix). -/
def inCD (c : Name) : Bool :=
  (`ClosedDescription).isPrefixOf c || (`_private.ClosedDescription).isPrefixOf c

/-- The three standard axioms. -/
def stdAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

#eval show CoreM Unit from do
  let env ← getEnv
  let all := env.constants.fold (fun (acc : Array Name) n _ => if inCD n then acc.push n else acc) #[]
  let all := all.qsort (fun a b => a.toString < b.toString)
  IO.println s!"SWEEP_CONSTANTS {all.size}"
  let mut nStd := 0
  let mut nPart := 0
  let mut nOff := 0
  for n in all do
    let axs ← collectAxioms n
    let off := axs.filter (fun a => !stdAxioms.contains a)
    if off.isEmpty then
      if axs.size == 3 then nStd := nStd + 1 else nPart := nPart + 1
    else
      nOff := nOff + 1
      IO.println s!"SWEEP_OFF {n} : {axs.toList}"
    let isInst : Bool := match n with
      | .str _ s => s.startsWith "inst"
      | _ => false
    if isInst then
      IO.println s!"SWEEP_INST {n} : {axs.toList}"
  IO.println s!"SWEEP_SUMMARY constants={all.size} std={nStd} part_of_std={nPart} off_std={nOff}"
