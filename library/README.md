# A closed description of measurement: the library

This library holds the derivation that starts from two assumptions about measurement and ends in the
strengths of the four interactions and the rest energies of matter. Its mathematics is formalized in
Lean 4 with Mathlib.

The question of the library: once it is said what exists and what counts as the same physical fact,
which measurements and which interactions remain possible?

Start with `FRAME.md`: one form for every chapter, six layers, and a card for each chapter (what it
studies, what it solves for, what it uses, what it gives). `PROOF_MAP.md` is its picture, and `STATUS.md`
lists every statement.

Every row of `STATUS.md` has one of seven states. Three say what the derivation starts from, two what the
library has done, two what is left:

- **assumption**: one of the two assumptions, A1 and A2;
- **scope**: the thing that a part of the derivation studies (one system in its two roles; the smallest
  question that can be put to it; two systems; a change and the next; a system at rest; a source and its
  detections; a complete return). A scope is chosen, not derived: it says of what the two assumptions
  are asked. For each scope the library proves that such a thing exists and that it is determined up to
  names;
- **definition**: a notion or a quantity introduced by its definition, a name;
- **theorem**: proved in Lean from the statements before it;
- **stated**: stated in Lean, its proof in progress;
- **open**: derived on paper and not yet stated in Lean: work of the library;
- **missing**: derived nowhere: a number, a sign or a multiplicity that the description must fix and that
  no derivation fixes yet.

Only the rows that are missing are what the derivation lacks. A scope is not a gap, and an open row is
not one either.

The two assumptions have one form each (the module `TwoAssumptions`): A1 is the domain of the facts, A2 the
one constraint on it, for every change of the detector. The derivation repeats one pattern: an unknown in a
domain, the constraint for a named change, its solution. The first layer (the pair of systems) is proved
so, and so are the junction, the walk and the reference of a turn. In the other places a theorem still
states the application as a condition, or it is written into a definition: section 0 of `STATUS.md` lists
them, with the rules that the derivation states in words.

## The four notions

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
- **The smallest unit.** A response can be refined without end; a distinction cannot. A system is one
  distinction with no finer one beside it.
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

## The order of the derivation

1. Existence, fact, completeness; a closed description (`ClosedDescription.Assumptions`).
2. The smallest unit, in both descriptions: five lines, four amplitudes; the solution is unique up to
   names (`ClosedDescription.Uniqueness`); the two descriptions are equivalent
   (`ClosedDescription.TwoDescriptions`, `ClosedDescription.Paths`).
3. The sixteen joint outcomes and their graph (`Problem.Graph`, `Problem.Pair`).
4. A step and the walk: the scattering at a junction of equivalent lines; the stationary law, the
   determinant and the first returns (`Problem.Tables`, `Problem.Fixed`, `Problem.Det80`,
   `Problem.Returns`); repeated first returns (`ClosedDescription.RepeatedReturns`); the count is the
   phase (`ClosedDescription.CommonPhase`).
5. A source: the field of a source on any graph with equally many lines at each point, and what a second
   turn reads of it (`ClosedDescription.Source`); what the two ends of a return register
   (`ClosedDescription.EndpointWeights`); the markings, with the phase `±i` derived, the sign of each law
   and the multiplicities (`ClosedDescription.Markings`); position and propagation, with the pole between
   two sources (`ClosedDescription.Propagation`); a transport on every line and the formula on the forty
   squares (`ClosedDescription.Transport`). The far field `1/(4πr)` as a limit is open in Lean.
6. The four strengths in one form, each enclosed (`ClosedDescription.Strengths`); every piece of the form
   is derived on the walk and on the pair, and each strength is the form at the derived pieces
   (`ClosedDescription.Recurrence`). The weight that the two ends of a return register in each marking is
   the strength of its law, squared where the law holds an amplitude
   (`ClosedDescription.RegisteredStrengths`).
7. The rest energy of a complete return: the first mass (`ClosedDescription.RestEnergy`,
   `ClosedDescription.CompleteReturn`). The first returns to the reference turn are a probability space
   on the words of the walk; the rest energy is the mean of the reading on it, and the slope of the root
   of the series of returns is that mean, with nothing assumed (`ClosedDescription.Reading`).
8. Motion: the Lorentz factor from three joint probabilities, the form of Dirac's equation, one step with
   a displacement, and one number in three places: rest energy, inertia and strength as a source
   (`ClosedDescription.Motion`). The long-wavelength equations of the four responses are open in Lean.
9. Matter: first the table of all kinds, the complete returns that the law admits with the proof that
   there are no others; then each property as one statement, proved once and evaluated on the whole
   table. (Open.)

## Building

Lean 4 `v4.35.0` with Mathlib `v4.35.0` (`lean/lean-toolchain`, `lean/lakefile.toml`).

    cd lean
    lake exe cache get
    lake build ClosedDescription

The library `Problem` in the same package is the finite part (the words, the graph, the walk, the
returns); `ClosedDescription` imports it. One command builds the whole chain, from the two assumptions to
the numbers: the finite part and the thirty-nine modules of `ClosedDescription`. On a machine with twelve
cores and fifty-two gigabytes of memory the build takes about a quarter of an hour once the compiled
Mathlib has been fetched. The module `Propagation` needs more than ten gigabytes while it compiles: on a
machine with twelve, build it alone first (`lake build ClosedDescription.Propagation`) and then the
whole. If a run stops with Lean's exit code 137, running the command again continues the build. The
module `Grades` needs more than eleven gigabytes by itself: the whole tree needs a machine with more
memory than that (fifty-two gigabytes are enough).

No proof uses `sorry` or `native_decide`, and no file declares an axiom. `#print axioms` of any of the 4985
named declarations of the thirty-nine modules shows `propext`, `Classical.choice` and `Quot.sound`, or a part of
them, and nothing else; for example

    #print axioms ClosedDescription.PairState.four_amplitudes_of_assumptions
    #print axioms ClosedDescription.RepeatedReturns.inverseStrength_enclosure
    #print axioms ClosedDescription.RestEnergy.restEnergyRatio_enclosure

`audit/Audit.lean` asks for the axioms of every one of the 4985, and `audit/axioms.txt` is what Lean printed
for the tree as last built. `audit/Sweep.lean` puts the same question to the built environment itself, for
every constant whose name lies under `ClosedDescription` (7955 with the generated ones), and prints those
that are not on the three standard axioms: none (`audit/sweep.txt`). From `lean/`, after the build:

    lake env lean ../audit/Audit.lean
    lake env lean ../audit/Sweep.lean
