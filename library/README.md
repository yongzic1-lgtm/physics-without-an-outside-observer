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
keeps of the 320, the loops through the outcome of equal answers, the field at the points, the history of a
source between two of its detections, the four strengths, the rest energy. Nothing in the line is followed in
time: the joint outcomes, the arrivals and the turns are there at once, and the matrix that joins them is
solved as a whole.

The two numbers at the end of the line: the strength of the law of two marked lines,
`137.035999177079 < 1/g₂ < 137.035999177080` (`RepeatedReturns.inverseStrength_enclosure`), and the rest energy
of the complete return in units of the energy of its reference turn,
`1836.152673412073 < R < 1836.152673412075` (`RestEnergy.restEnergyRatio_enclosure`). From the two assumptions
to these numbers the line is one statement (`FromTwoAssumptions.from_two_assumptions`).

**Read `FRAME.md` first.** Its first section is this line step by step: every step with what it follows from
(an assumption with the change for which it is used, a clause of the scope, one of the three equations, the
steps before it) and with its theorems. The rest of `FRAME.md` holds a card for each chapter (what it studies,
what it solves for, what it uses, what it gives); the chapters are the lemmas of the line. `STATUS.md` lists
every statement with its state, `PROOF_MAP.md` is a picture of the chapters, and `audit/` holds what Lean
printed about the axioms of every declaration.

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

No row is missing. Three rows are open. On the line: that the coefficient of the law between two sources at
rest on space is the strength is the composition of four theorems (the response to the source that a marked
step makes; the total of a source under elimination; the pole between two ends at long wavelength; the far
field `1/(4πr)` of the unit flux) and is not yet one theorem about one matrix. Beyond the line: the kernel of
the static law is proved against radial test functions only; the equations of the fields are proved at one
wave vector and for operators, not yet as equations of fields of the position. The table of all kinds of
matter is not yet taken up.

## The two assumptions in Lean

Things are observed by things, and an observation has a result, a probability. The foundations use
nothing else; in particular they do not use the amplitudes and matrices of quantum theory, which enter
later as one set of names for the things.

- **Existence (A1): the domain.** A description returns the probability of the outcome of a measurement
  on each of its elements, such as a state, a relation or a history. Two elements are identical exactly
  when every measurement gives them the same outcome probabilities. This is one statement about
  everything in a description. In Lean: `Kind.Indistinguishable` for an arbitrary kind of thing;
  `Kind.A1` is the property of being a domain; what exists of a kind, `Kind.domain`, is a domain, and
  everything in it obeys A1. What lies outside the domain can be rearranged (`Kind.IsRearrangement`);
  the measurements are themselves elements of the domain when the table of the description is closed
  (`Kind.IsClosedTable`), and it is closed when the exchange of the two roles, system and detector,
  keeps it (`Kind.closedTable_of_rolesChange`).
- **Fact (A2): the constraint on the domain.** A change of the detector to another system of the same
  kind (a second system in any state and frame, the system itself as it was earlier, the system in place
  of its detector) acts on the elements and on the measurements with their outcomes, and every outcome
  probability is kept. A fact is what every such change keeps. In Lean: `Kind.Changes.A2`, one constraint
  for a family of changes; the exchange of two participants of a closed description is one change
  (`Description.A2`); in general, parts of one sort that are indistinguishable when each is taken alone
  can be exchanged everywhere (`Description.A2For`).
- **Two sorts of variable.** Every variable is of the domain, when some outcome probability depends on it, or
  of the description, a name that can be changed with every probability unchanged (`Kind.two_sorts`). The
  table of the variables with their sort is the second section of `FRAME.md`.
- **Completeness.** A description names the things. It is complete when two things have one name
  exactly when no observation tells them apart. Two complete descriptions differ by one bijection of
  their names, and a quantity has a value exactly when every such change of names keeps it
  (`Kind.Naming.exists_unique_change`, `Kind.Naming.Complete.factors_iff`). A statement proved in one
  complete description therefore holds in every other.

## A closed description

A closed description (`Description`) holds participants, the settings that a participant can choose,
the readings that a setting can give, and the probability of every recorded sequence of operations.
Nothing else enters: what observes is among the things, and the participants supply every record. Which
records can follow which is the table itself (`Description.CanFollow`).

Two descriptions are equivalent (`Description.Equivalent`) when each reproduces the other: a translation
of the operations, in both directions, that keeps what follows what and the probability of every record.
Equivalent descriptions have the same rank of their tables (`Description.rank_eq_of_equivalent`).

## What a law is here

A law is determined by constraints when two statements hold, and the library proves them separately:

1. the constraints have a solution;
2. every two solutions are equivalent descriptions: they differ by a change of names.

For the pair of systems: `exists_smallest_shared_measurement` and `PairState.description_equivalent`,
with `PairState.four_amplitudes` between them.

A law of established physics can stand to this derivation in three ways, and a statement says which:
it is proved exactly on the finite description; it is the limit of a finite statement, and then the
statement names the quantity that tends to a limit and the equation that it reaches; or it is a name for
the solved law written in another variable.

## Two descriptions of the same things

- **By words.** Letters for the distinctions of one system, with four relations; from them alone:
  exactly five letters, thirty-two words, sixteen points with five lines at each (`Problem.words_main`).
- **By amplitudes** (the names of quantum theory). A pair of systems in a pure state; the smallest
  shared measurement exists only for four amplitudes, and the pairing of the two systems then squares
  to minus one (`PairState.four_amplitudes`); five anticommuting observables
  (`ClosedDescription.Observables`).

That these are two descriptions of the same things and results is itself a statement of the library
(`ClosedDescription.TwoDescriptions`; `STATUS.md`, section 3): five anticommuting shared observables are
a set of names for the letters; the result of a word, a quarter of the trace of its matrix, is a
function of the word alone; two such sets of names differ by one unitary change of basis; and the table
of one system has the rank sixteen in both. The description by signed paths, with no matrix in it, is a
closed description of its own, and it is equivalent to the description by matrices: every operation of
the one is translated into one operation of the other, and every record keeps its probability
(`ClosedDescription.Paths`, `PairState.description_equivalent_paths`). Everything after it is written
on the things themselves: the sixteen points, their lines, the walk on the eighty arrivals.

## From a definition on paths to a number

`ClosedDescription.RepeatedReturns` is the pattern for every number of the library. A path of the walk
is defined by the transfer matrix; a first return traversed twice in succession is again a path exactly
when its last line differs from its first (`follows_twice_iff`); the closed expression for the weight of
the repeated returns is proved equal to the sum over these paths (`weight_eq`); the value is enclosed
(`inverseStrength_enclosure`). A closed expression that sums over anything but the paths of the walk
does not pass the theorem.

Where a definition writes a number, a theorem ties the number to the quantity that derives it: the
definition is proved equal to itself with the constructed quantity in the place of the number
(`WalkNumbers`, `MarkNumbers`, `ReadingNumbers`). With the tie, a wrong number in a definition is
refused.

## Building

Lean 4 `v4.35.0` with Mathlib `v4.35.0` (`lean/lean-toolchain`, `lean/lakefile.toml`).

    cd lean
    lake exe cache get
    lake build ClosedDescription

The library `Problem` in the same package is the finite part (the words, the graph, the walk, the
returns); `ClosedDescription` imports it. One command builds the whole chain, from the two assumptions to
the numbers: the finite part and the ninety-four modules of `ClosedDescription`. On a machine with twelve
cores and fifty-two gigabytes of memory the build takes about a quarter of an hour once the compiled
Mathlib has been fetched. The module `Propagation` needs more than ten gigabytes while it compiles: on a
machine with twelve, build it alone first (`lake build ClosedDescription.Propagation`) and then the
whole. If a run stops with Lean's exit code 137, running the command again continues the build. The
module `Grades` needs more than eleven gigabytes by itself: the whole tree needs a machine with more
memory than that (fifty-two gigabytes are enough).

No proof uses `sorry` or `native_decide`, and no file declares an axiom. `#print axioms` of any of the 7828
named declarations of the ninety-four modules shows `propext`, `Classical.choice` and `Quot.sound`, or a part of
them, and nothing else; for example

    #print axioms ClosedDescription.PairState.four_amplitudes_of_assumptions
    #print axioms ClosedDescription.RepeatedReturns.inverseStrength_enclosure
    #print axioms ClosedDescription.RestEnergy.restEnergyRatio_enclosure

`audit/Audit.lean` asks for the axioms of every one of the 7828, and `audit/axioms.txt` is what Lean printed
for the tree as last built. `audit/Sweep.lean` puts the same question to the built environment itself, for
every constant whose name lies under `ClosedDescription` (11768 with the generated ones), and prints those
that are not on the three standard axioms: none (`audit/sweep.txt`). From `lean/`, after the build:

    lake env lean ../audit/Audit.lean
    lake env lean ../audit/Sweep.lean
