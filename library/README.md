# A closed description of measurement: the library

This library holds the derivation that starts from two assumptions about measurement and ends in the
strengths of the four interactions and the rest energy of a complete return. Its mathematics is formalized
in Lean 4 with Mathlib.

The question of the library: once it is said what exists and what counts as the same physical fact,
which measurements and which interactions remain possible?

## The line

The derivation has one unknown: what stands for the detector. What detects is described as what responds, a
system in a state, so that the measurements are themselves among the elements of the description.

The line has four parts and no others.

1. **A scope**, in four clauses. It says of what the two assumptions are asked, and it is the only part that
   is chosen: a pair of systems in a pure state with a test of two outcomes; a meeting that keeps its line in
   and its line out; what two ends read back with one unit; a charged whole with one of its own turns as
   reference.
2. **The two assumptions.** A1 is the domain: two elements of a description are one exactly when no outcome
   probability tells them apart. A2 is the constraint on the domain: a change of the detector to another
   system of the same kind keeps every outcome probability.
3. **Three unknowns, each solved with no parameter left free.** The smallest unit: four amplitudes, a pairing
   that squares to minus one, five shared observables, sixteen joint outcomes. The junction: the amplitude
   with which a line follows a line is the reflection. The marking: the phase that both systems carry is the
   imaginary unit or its negative.
4. **Three equations for one finite matrix of transfers with a count.** The kernel, one less the count times
   the matrix: its null vectors are the loops that return to themselves, and it gives the response to a
   source. Elimination: what is left on a kept part of the set is one less the first returns to that part.
   One denominator: at a simple root the residue of the inverse and the motion of the root under a mark have
   the same denominator. They are theorems for any finite matrix (`Kernel`, `OneDenominator`).

Everything after that is one of the three equations on a matrix of the library: the 296 turns that a source
keeps of the 320, the loops through the outcome of equal answers, the field at the points, the cycle of a
source between two occurrences of its turn, the four strengths, the rest energy. Nothing in the line is
followed in time: the joint outcomes, the arrivals and the turns are there at once, and the matrix that joins
them is solved as a whole.

The two numbers at the end of the line: the strength of the law of two marked lines,
`137.035999177079 < 1/g₂ < 137.035999177080` (`Strengths.strengthTwo_enclosure`), and the rest energy
of the complete return in units of the energy of its reference turn,
`1836.152673412073 < R < 1836.152673412075` (`RestEnergy.restEnergyRatio_enclosure`). From the two assumptions
to these numbers the line is one statement (`FromTwoAssumptions.from_two_assumptions`).

## Where things are

One arrangement holds for the pages and for the files: the line.

- `FRAME.md`: read it first. Its first section is the line step by step: every step with what it follows
  from (an assumption with the change for which it is used, a clause of the scope, one of the three
  equations, the steps before it) and with its theorems. After it, the chapters folder by folder, one
  sentence each.
- `STATUS.md`: every statement with its state, folder by folder.
- `VARIABLES.md`: every variable of the line with the channel through which it enters (the domain, a name,
  a clause of the scope; or not yet in a channel), and every starting condition under its clause.
- `PROOF_MAP.md`: a picture of the line.
- `lean/ClosedDescription/`: the chapters, in folders that are the parts of the line. A chapter is one Lean
  file, and it begins with its card: what it studies, what it solves for, what it uses, what it gives.

| folder | the part of the line |
|---|---|
| `Assumptions` | the two assumptions and their domain |
| `Unit` | the pair and its unit |
| `Turns` | the junction and the matrix of the turns |
| `Equations` | the three equations for one finite matrix |
| `Field` | the field of a source, and propagation |
| `Ends` | what two ends register |
| `History` | a source and its own history |
| `Strength` | the strength as the motion of a root and as the coefficient of a response |
| `Laws` | the laws between two ends |
| `Return` | the complete return and the rest energy |
| `Beside` | chapters that no step of the line uses: other forms of a statement, controls, extensions |

- `lean/Problem/`: the finite part (the words, the graph of the sixteen joint outcomes, the walk, the
  returns), decided by the kernel of Lean.
- `audit/`: what Lean printed about the axioms of every declaration.

The name of a declaration does not carry its folder: `Kernel.schur` is `ClosedDescription.Kernel.schur`, in the
file `lean/ClosedDescription/Equations/Kernel.lean`.

## The states of a statement

Every row of `STATUS.md` has one of seven states:

- **assumption**: one of the two assumptions, A1 and A2;
- **scope**: a clause of the scope. It is chosen, not derived: it says of what the two assumptions are asked;
- **definition**: a notion or a quantity introduced by its definition, a name;
- **theorem**: proved in Lean from the statements before it;
- **stated**: stated in Lean, its proof in progress;
- **open**: derived on paper and not yet stated in Lean: work of the library;
- **missing**: derived nowhere: a number, a sign or a multiplicity that the description must fix and that
  no derivation fixes yet.

No row is missing, and every step of the line is a theorem. Two rows are open, both beyond the line: the
kernel of the static law is proved against radial test functions only; the equations of the fields are
proved at one wave vector and for operators, not yet as equations of fields of the position. The table of
all kinds of matter is not yet taken up.

## The two assumptions in Lean

Things are observed by things, and an observation has a result, a probability. The foundations use
nothing else; the amplitudes and matrices of quantum theory enter later, as one set of names for the things.

- **A1, the domain.** A description returns the probability of the outcome of a measurement on each of its
  elements. Two elements are identical exactly when every measurement gives them the same outcome
  probabilities (`Kind.Indistinguishable`, `Kind.A1`); what exists of a kind is a domain, and everything in it
  obeys A1 (`Kind.domain_A1`). The measurements are themselves elements of the domain when the exchange of
  the two roles, system and detector, keeps the table of the description (`Kind.closedTable_of_rolesChange`).
- **A2, the constraint on the domain.** A change of the detector to another system of the same kind (a second
  system in any state and frame, the system itself as it was earlier, the system in place of its detector)
  acts on the elements and on the measurements with their outcomes, and every outcome probability is kept
  (`Kind.Changes.A2`). Parts of one sort that are indistinguishable when each is taken alone can be exchanged
  everywhere (`Description.A2For`).
- **Two sorts of variable.** Every variable is of the domain, when some outcome probability depends on it, or
  of the description, a name that can be changed with every probability unchanged (`Kind.two_sorts`). The
  table of the variables with their sort is in `FRAME.md`.

## Reading the Lean

- **A closed description** (`Description`) holds participants, the settings that a participant can choose,
  the readings that a setting can give, and the probability of every recorded sequence of operations. Two
  descriptions are equivalent when each reproduces the other (`Description.Equivalent`).
- **A law is determined by constraints** when the constraints have a solution and every two solutions are
  equivalent descriptions; the library proves the two separately (for the pair:
  `exists_smallest_shared_measurement`, `PairState.description_equivalent`).
- **Two descriptions of the same things**: by words (letters with four relations, `Problem.words_main`) and
  by amplitudes (`PairState.four_amplitudes`, `Observables`); that they describe the same things is a theorem
  (`TwoDescriptions`, `Paths`).
- **A number is tied to what derives it.** Where a definition writes a number, a theorem proves the definition
  equal to itself with the constructed quantity in the place of the number (`WalkNumbers`, `MarkNumbers`,
  `ReadingNumbers`); a closed expression is proved equal to the sum that it stands for and then enclosed
  (`RepeatedReturns.weight_eq`, `RepeatedReturns.inverseStrength_enclosure`).
- **What a law of established physics is here**: it is proved exactly on the finite description; or it is
  the limit of a finite statement, and the statement names the quantity that tends to a limit and the
  equation that it reaches; or it is a name for the solved law written in another variable.

## Building

Lean 4 `v4.35.0` with Mathlib `v4.35.0` (`lean/lean-toolchain`, `lean/lakefile.toml`).

    cd lean
    lake exe cache get
    lake build ClosedDescription

One command builds the whole chain, from the two assumptions to the numbers: the finite part `Problem` and
the ninety-seven chapters of `ClosedDescription`. On a machine with twelve cores and fifty-two gigabytes of
memory the build takes about a quarter of an hour once the compiled Mathlib has been fetched. The chapter
`Field/Propagation` needs more than ten gigabytes while it compiles, and `Beside/Grades` more than eleven:
the whole tree needs a machine with more memory than that (fifty-two gigabytes are enough). If a run stops
with Lean's exit code 137, running the command again continues the build.

No proof uses `sorry` or `native_decide`, and no file declares an axiom. `#print axioms` of any of the 8003
named declarations of the ninety-seven chapters shows `propext`, `Classical.choice` and `Quot.sound`, or a part
of them, and nothing else; for example

    #print axioms ClosedDescription.PairState.four_amplitudes_of_assumptions
    #print axioms ClosedDescription.Strengths.strengthTwo_enclosure
    #print axioms ClosedDescription.RestEnergy.restEnergyRatio_enclosure

`audit/Audit.lean` asks for the axioms of every one of the 8003, and `audit/axioms.txt` is what Lean printed
for the tree as last built. `audit/Sweep.lean` puts the same question to the built environment itself, for
every constant whose name lies under `ClosedDescription` (11981 with the generated ones), and prints those
that are not on the three standard axioms: none (`audit/sweep.txt`). From `lean/`, after the build:

    lake env lean ../audit/Audit.lean
    lake env lean ../audit/Sweep.lean
