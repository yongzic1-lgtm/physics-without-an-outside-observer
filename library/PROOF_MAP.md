# The map of the proof

What is used for what, and where each part stands. States as in `STATUS.md`. The line has four parts: a scope in
four clauses, the two rules A1 and A2, the unknowns that are solved from them, and three equations for one finite
matrix; everything after that is one of the three equations on a matrix of the library (`FRAME.md`, its first
section, row by row). The name in brackets in a box is the folder of `lean/ClosedDescription` that holds
its chapters. An arrow reads 'is used for'. Nothing in the map is an order in time: the outcomes, the
arrivals and the turns are there at once.

```mermaid
flowchart TD
  SC["THE SCOPE, four clauses:<br/>the pair and its test; the meeting;<br/>what two ends read back; the charged whole"]:::scope
  A1["A1: the domain, a quotient<br/>(Assumptions)"]:::asm
  A2["A2: one fact has one probability,<br/>an equation for every change of names<br/>(Assumptions)"]:::asm
  SC --> U
  A1 --> U
  A2 --> U
  U["THE UNIT, solved (Unit):<br/>four amplitudes; the pairing squares to -1;<br/>five shared observables; sixteen joint outcomes"]:::thm
  U --> J["THE JUNCTION, solved (Turns):<br/>the reflection, 2/m to each line;<br/>the matrix of the turns, 1/4 to each other line"]:::thm
  A2 --> J
  U --> MK["THE MARKING, solved (Ends, Source):<br/>the phase is i or -i; the marks of a turn"]:::thm
  A2 --> MK
  J --> T["ONE MATRIX of transfers with a count (Turns):<br/>16 outcomes, 80 arrivals, 320 turns"]:::thm
  T --> K["K: THE KERNEL (Equations), one less the count times the matrix:<br/>the loops that return to themselves;<br/>the response to a source"]:::thm
  T --> E["E: ELIMINATION (Equations):<br/>one less the first returns to the kept part"]:::thm
  T --> D["D: ONE DENOMINATOR (Equations):<br/>the residue of the inverse and<br/>the motion of a simple root"]:::thm
  K --> FS["(Field) the field of a source at the points;<br/>the unit of flux; propagation,<br/>the pole in frequency and wave vector"]:::thm
  E --> FS
  E --> KT["(Ends) the 296 turns that a source keeps of the 320;<br/>sixty along the marked line"]:::thm
  MK --> EN["what two ends register (Ends, Weights):<br/>the labels of an end; equal labels, the other answer,<br/>the one label; 9/250 and 1/72"]:::thm
  A2 --> EN
  SC --> EN
  K --> HS["a source and its own history (History):<br/>the loops as one inverse;<br/>the weight of one recurrence, a ratio of two motions of one root"]:::thm
  E --> HS
  KT --> G4["THE FOUR STRENGTHS, enclosed (History, Weights):<br/>the four values of one weight equation;<br/>1/g2 = 137.035999177079..."]:::thm
  EN --> G4
  HS --> G4
  D --> SM["(Strength) the strength is the motion of the root<br/>and the coefficient of the response<br/>to a marked step"]:::thm
  G4 --> SM
  D --> RE["THE REST ENERGY of the complete return (Return):<br/>the ratio of two motions of one root;<br/>R = 1836.152673412..."]:::thm
  E --> RE
  SC --> RE
  FS --> FF["(Field) the static field of the unit flux:<br/>1/(4 pi r) far away"]:::thm
  SM --> LW["(Strength) on the turns of the two sheets at a wave vector:<br/>the coefficient of the pole between two ends<br/>is the strength"]:::thm
  FS --> LW
  FF --> LW
  U --> MV["(Laws) motion: the Lorentz factor, the form of<br/>Dirac's equation; the same R as rest energy,<br/>inertia and strength as a source"]:::thm
  RE --> MV
  MV --> FE["(Laws) the equations of the fields:<br/>at one wave vector, and for operators"]:::thm
  FE --> FP["the same as equations of<br/>fields of the position"]:::open
  RE --> MT["not yet taken up:<br/>the table of all kinds of matter"]:::scope

  classDef asm fill:#ffffff,stroke:#444,stroke-width:1px;
  classDef scope fill:#ffffff,stroke:#444,stroke-dasharray: 4 3;
  classDef thm fill:#E1F5EE,stroke:#0F6E56;
  classDef open fill:#F1EFE8,stroke:#5F5E5A;
```

Green: theorem. Grey: open. Dashed box: scope. White: a rule of the logic under a physical name.

Every green box is in one tree: `lake build ClosedDescription` compiles the finite part and the one hundred and eight modules,
and no declaration rests on an axiom beyond the three standard ones. From the pair to the numbers the line is
one statement (`FromAxiomsToFacts.from_axioms_to_facts`).

The three equations are theorems for any finite matrix (`Kernel`, `OneDenominator`). The four strengths are
theorems: they are the four values of one weight equation whose factors are each defined on the figure
(`FourWeights.weight_eq_strength`), each is the value of one form at pieces that are derived
(`Recurrence.strengths_one_form`), and each is the weight that the two ends of a return register in its
marking (`RegisteredStrengths.strengths_registered`). The rest energy is the sum of three quantities defined
on the figure (`RestRatio.restRatio_values`) and the mean reading over the first returns to the reference turn
(`Reading.mean_readY`), and the slope of the root of the series of returns is that mean over the mean length,
with nothing assumed (`Reading.root_slope_walk`).

## What the formal library is for

1. One chain that anyone can check: from the three standard axioms of the logic to the numbers, every step a
   theorem, rebuilt by one command. A reader need not trust an author.
2. Matter: each kind of matter is a complete return with its records. The general theorems are proved once (the
   count is the phase; on the returns the slope is the mean reading; the level equation is an eigenvalue
   condition; every turn occurs once on average between two occurrences of a given turn). The kinds are then
   taken together: first the table of all the complete returns that the law admits, with the proof that there
   are no others; then each property as one statement evaluated on the whole table. Where it does not close,
   Lean names the statement that is missing.
3. What a proof does not use: a hypothesis that Lean shows unused says that a result holds in a wider scope, or
   that a derivation is shorter than it was written. These are collected.

The library holds what these three need, and nothing for completeness alone.
