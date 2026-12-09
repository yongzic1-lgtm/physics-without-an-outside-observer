# The map of the proof

What follows from what, and where each part stands. States as in `STATUS.md`: an assumption; a scope (the thing
studied: chosen, not derived); a theorem; open (derived on paper, not yet stated in Lean).

```mermaid
flowchart TD
  A1["A1: existence"]:::asm --> D["a closed description;<br/>sameness and what follows;<br/>equivalent descriptions"]:::thm
  A2["A2: physical facts"]:::asm --> D
  D --> S["SCOPE: the smallest unit<br/>(a pair of systems with the<br/>smallest shared measurement)"]:::scope
  S --> F["four amplitudes;<br/>the pairing squares to -1"]:::thm
  F --> O["five shared observables,<br/>anticommuting; product +1 or -1"]:::thm
  O --> W["two descriptions are equivalent:<br/>words, signed paths, matrices"]:::thm
  O --> G["sixteen joint outcomes,<br/>five lines at each"]:::thm
  G --> L["a step and the walk:<br/>u = 1/4, det(1 - uB) = 0,<br/>first returns"]:::thm
  L --> C["the count is the phase;<br/>one common phase"]:::thm
  L --> R["repeated returns: the last line<br/>differs from the first"]:::thm
  L --> P["the field of a source:<br/>the source equation, two readings"]:::thm
  L --> M["markings: the phase is i or -i, derived;<br/>the sign of each law; 3, 1, 8"]:::thm
  G --> TR["transport on every line: the formula<br/>on the forty squares and its sign"]:::thm
  L --> EW["what the two ends of a return register:<br/>9/250, 1/13, 1/72; both junction phases pi"]:::thm
  L --> Q["position and propagation;<br/>the pole between two sources"]:::thm
  R --> G4["the four strengths in one form, enclosed;<br/>1/g2 = 137.035999177079..."]:::thm
  L --> RC["the recurrence of a detection:<br/>each piece of the four derived"]:::thm
  RC --> G4
  M -.-> G4
  EW --> G4
  C --> E["the rest energy of the complete return,<br/>the mean reading over its first returns:<br/>R = 1836.152673412..."]:::thm
  R --> E
  P --> E
  O --> V["motion: Lorentz factor, the form of<br/>Dirac's equation; the same R as rest energy,<br/>inertia and strength as a source"]:::thm
  E --> V
  Q --> LW["the far field 1/(4 pi r) as a limit;<br/>the long-wavelength field equations"]:::open
  TR --> LW
  V --> LW
  E --> MT["SCOPE, not yet taken up:<br/>the table of all kinds of matter"]:::scope

  classDef asm fill:#ffffff,stroke:#444,stroke-width:1px;
  classDef scope fill:#ffffff,stroke:#444,stroke-dasharray: 4 3;
  classDef thm fill:#E1F5EE,stroke:#0F6E56;
  classDef open fill:#F1EFE8,stroke:#5F5E5A;
```

Green: theorem. Grey: open. Dashed box: a scope. White: an assumption.

Every green box is in one tree: `lake build ClosedDescription` compiles the finite part and the thirty-three modules,
and no declaration rests on an axiom beyond the three standard ones.

The four strengths are theorems: each is the value of one form at pieces that are derived on the walk and on the
pair (`Recurrence.strengths_one_form`), and each is the weight that the two ends of a return register in its
marking (`RegisteredStrengths.strengths_registered`). The dashed arrow is what is open: the statement that joins
the weight of a step in each marked frame (`Markings`) to the four in Lean. Of the rest energy, the value, the
count as the phase, the pieces of the complete return and the reading of a return as a function on the
first-return words of the walk are theorems: the rest energy is the mean reading over the first returns
(`Reading.mean_readY`), and the slope of the root of the series of returns is that mean over the mean length,
with nothing assumed (`Reading.root_slope_walk`).

## What the formal library is for

1. One chain that anyone can check: from the two assumptions to the numbers, every step a theorem, rebuilt by one
   command. A reader need not trust an author.
2. Matter: each kind of matter is a scope (a complete return with its records). The general theorems are proved
   once (the count is the phase; on the returns the slope is the mean reading; the level equation is an eigenvalue
   condition; every turn occurs once on average between two occurrences of a given turn). The kinds are then
   taken together: first the table of all the complete returns that the law admits, with the proof that there
   are no others; then each property as one statement evaluated on the whole table. Where it does not close,
   Lean names the statement that is missing.
3. What a proof does not use: a hypothesis that Lean shows unused says that a result holds in a wider scope, or
   that a derivation is shorter than it was written. These are collected.

The library holds what these three need, and nothing for completeness alone.
