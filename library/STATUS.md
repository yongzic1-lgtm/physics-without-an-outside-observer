# Status of every statement of the derivation

States: **assumption** (A1, A2), **scope** (the thing that a part of the derivation studies: chosen, not
derived), **definition** (a name), **theorem** (proved in Lean), **stated** (stated in Lean, proof in
progress), **open** (derived on paper, not yet stated in Lean: work of the library), **missing**
(derived nowhere and stated nowhere). Lean names are relative to
`ClosedDescription` unless they begin with `Problem`.

The things studied, in the order of the derivation, each a scope: one system in its two roles; the
smallest question that can be put to it (the smallest unit); two systems; a change and the next, and all
changes together (the law); the system's own last steps (a frame); a system at rest; a source and its
detections; a source in its own history; two systems at rest; a complete return; a system in motion.

A statement is listed as a theorem when its module has been built with no error, no `sorry` and no axiom
beyond the three standard ones (`propext`, `Classical.choice`, `Quot.sound`). The whole library is built
so in ONE tree, by one command: the modules of `Problem` and the forty-three modules of `ClosedDescription`
(`Assumptions`, `TwoAssumptions`, `Pairing`, `SharedMeasurement`, `SmallestUnit`, `Observables`, `Uniqueness`, `TwoDescriptions`, `Paths`, `Step`, `SharedRecords`, `ExchangeOfParts`, `RestEnergy`, `CommonPhase`, `Source`, `Reference`, `ClosedDomain`, `EarlierRecord`, `Comparison`, `EndpointWeights`, `ReturnTables`, `RepeatedReturns`, `Strengths`, `Recurrence`, `Constraints`, `Histories`, `EndStates`, `PathReturns`, `RegisteredStrengths`, `JointSystem`, `CompleteReturn`, `Motion`, `Reading`, `Markings`, `MarkingsWalk`, `Frames`, `Transport`, `TransportTurns`, `Propagation`, `Invariants`, `Grades`, `PointResponse`, `ClosedShapes`). Each of the 5328 named declarations of the forty-three (4231 theorems, 1097 definitions and other
declarations) rests on the three
standard axioms or on a part of them, by `#print axioms` of every one; and so does every one of the 8433
constants of the built environment whose name lies under `ClosedDescription`, the generated ones included
(`audit/`). In the files of `Problem` no proof uses `sorry` or `native_decide` and no axiom is declared;
their finite facts are decided by the kernel.

**How the two assumptions enter.** They have one form each (`TwoAssumptions`). A1 is the DOMAIN: the
elements of a description are identical exactly when no outcome probability tells them apart (`Kind.A1`),
what exists of a kind is a domain, and everything in it obeys A1 (`Kind.domain_A1`). A2 is the CONSTRAINT
on that domain, one for every change of the detector: the change acts on the elements and on the
measurements, and every outcome probability is kept (`Kind.Changes.A2`); a fact is what every change
keeps. The derivation repeats one pattern: an unknown in a domain, the constraint for a named change, its
solution. In the first layer the constraint is used so (`PairState.reciprocal_of_A2`,
`PairState.four_amplitudes_of_assumptions`; the exchange of two participants is one change,
`Description.exchangeInvariant_iff_A2`, the change of frame of a pair another, `PairState.frameChanges_A2`).
The second assumption in general is one statement for every sort of part of a description (participants,
lines, labels): parts that are indistinguishable when each is taken alone can be exchanged everywhere
(`ExchangeOfParts`: `Description.A2For`; `Description.A2` is its case of the participants), and what lies
outside the domain can be rearranged (`Kind.IsRearrangement`). The measurements are themselves elements of
the domain when the exchange of the two roles, system and detector, keeps the table of the description
(`ClosedDomain`: `Kind.closedTable_of_rolesChange`; the first assumption alone does not give it); for
the pair that constraint is the reciprocity, and the first assumption on the answers of a system holds
exactly when the coefficients are invertible (`PairState.isClosedTable_iff`). Three applications are stated as the
constraint for a named change with exactly its solution (`Constraints`): the pair
(`PairState.swapChanges_A2_iff`), the junction (`renameChanges_A2_iff_freeXi`) and its phase
(`detectorChange_A2_iff_phases`). Three more are theorems of constructed descriptions: the junction
(`Step`), the walk (`SharedRecords`), the reference of a turn (`Reference`). The others still stand as a condition of a
theorem or inside a definition: the rows of section 0.

**The line.** The derivation has one unknown, what stands for the detector. The two assumptions give one
smallest unit, at the bottom: one outcome of a measurement against the rest. Nothing above it has a unit of
its own: a step is the difference of its two outcomes applied once, a history is steps in succession, a
frame is the same question asked of the states that one step reaches, a detection is it asked of a step
that follows a step by the two kinds of detector. At each stage the first assumption says which
accumulations are one element, the second assumption constrains the one new unknown of the stage, and the
solution leaves no parameter free. The table of the stages, with the Lean name of every entry, is the first
section of `FRAME.md`. The unit is the chapters `SmallestUnit` and `ClosedDomain`; the histories are
`Histories`, the frames `Frames`. Every piece of the detection is a theorem (sections 6 and 7 below); the
chapter that states it in the form of the others is in progress. A system of equations in intermediate
quantities that are chosen for a computation is a lemma, not a stage (`JointSystem`).

## The complete derivation, Note by Note

The derivation written out on paper is the Supplementary Information of a manuscript in preparation:
seventeen Notes, which are not part of this folder. The table lays the library beside them, Note by Note. No
theorem of the library depends on them.

| Note | what it derives | in the library | state |
|---|---|---|---|
| 1 | reciprocal pair, common marginal, conditional amplitude | `Pairing`, `SharedMeasurement`, `TwoAssumptions`, `Constraints`, `ClosedDomain` | theorem |
| 2 | indivisible shared outcomes and the dimension | `SharedMeasurement`, `SmallestUnit` | theorem |
| 3 | five independent directions for shared binary measurements | `Observables` | theorem |
| 4 | the sixteen joint outcomes and their transitions | `Problem.Pair`, `Problem.Graph`, `SharedRecords`, `Histories` | theorem |
| 5 | junction amplitudes and the stationary walk | `Problem.Unit`, `Problem.Tables`, `Problem.Fixed`, `Problem.Det80`, `Problem.Returns`, `Step`, `SharedRecords`, `PathReturns`, `Constraints`, `Histories` | theorem |
| 6 | the finite source equation and the readings at two distinct turns | `RestEnergy` (the response of a source), `Source` | theorem |
| 7 | distinguishable displacements and the propagation pole | `Propagation`, `Motion.one_step` | theorem; the far field as a limit open |
| 8 | return probabilities and the rank of a phase shift | `Markings`, `Problem.Charges`, `CommonPhase.common_phase`, `MarkingsWalk`, `Frames` | theorem |
| 9 | equating the endpoint and path probabilities | `EndpointWeights`, `RegisteredStrengths`, `Reference`, `Constraints`, `EndStates`, `JointSystem` | theorem; the equating itself open |
| 10 | recurrence, the four strengths and their source responses | `RepeatedReturns`, `Strengths`, `Recurrence`, `RegisteredStrengths`, `JointSystem` | theorem; the static laws on space open |
| 11 | first-return phase and the lowest energy of the charged source | `RestEnergy`, `CompleteReturn`, `CommonPhase`, `Reading`, `EarlierRecord`, `Comparison` | theorem |
| 12 | inertial and gravitational mass, charge and weak contact | `Motion`, `Reading` | theorem in part (the weak contact on the sixteen records and its sums over spins, the pole between two ends beyond rest: open) |
| 13 | finite transport, its variation and ordered colour rotations | `Transport`, `TransportTurns` | theorem; the long-wavelength limits open |
| 14 | complete descriptions and the signed-word calculation | `Assumptions`, `Uniqueness`, `TwoDescriptions`, `Paths` | theorem |
| 15 | independent endpoint and walk tests of the five-line solution | `Problem.Family`, `Problem.Main` | theorem in part |
| 16 | simultaneous numerical solution and direct path sampling | programs, not Lean | — |
| 17 | receiving clock, source contractions and local curvature equations | `Motion` (the three limits) | theorem in part; the rest open |

## 0. Where an application of an assumption stands as a hypothesis or a definition

Read off the library and the Notes, place by place. Each row is a conclusion that the derivation on paper draws
from A1 or A2, the form in which it stands in the library now, and the results that pass through it. A theorem
that closes a row needs a closed description of the thing at that step (the lines at a point, the arrivals of
the walk, the labels at the two ends of a return, the system with its own earlier record) whose probabilities
are those of the pair. The library constructs the two descriptions of the pair (by matrices and by signed paths) and the
description of what its two systems register in common (`SharedRecords`), of which the walk is a theorem;
the construction of the others is the work in progress.

| what the derivation concludes from the assumption | how it stands in the library now | results that pass through it | state |
|---|---|---|---|
| the two assumptions themselves: A1 the domain of the facts, A2 the one constraint on it for every change of the detector | `TwoAssumptions`: `Kind.A1`, `Kind.domain`, `Kind.domain_A1`; `Kind.Changes`, `Kind.Changes.A2`, `Changes.toDomain`; the exchange of two participants and the change of frame of a pair as instances; `ExchangeOfParts`: `Kind.IsRearrangement`, `Description.A2For` (the second assumption for every sort of part); `SmallestUnit`: `Kind.IsClosedTable` (the measurements as elements of the domain) | everything | theorem (the form); each row below is one use of the constraint and is to be stated as one |
| the records of the source: by A2 the five arrivals at the origin are alike and the reversal of the recorded line keeps it, so the source records six arrivals | the definitions `RestEnergy.sourceArrivals`, `Problem.FirstSteps.K`, `Recurrence.Retained` (proved to be one set: `RegisteredStrengths.retained_same`) | `296`, `60`, `1836`, the rest energy, the four strengths | theorem (`Reference`: the reference of a turn is the union of two orbits of the exchanges of the walk, `reference_eq`, `reference_originTurn`; for every turn `counts_outside`, `sum_reference`); the three definitions named here are that set (`K_eq_compl_reference`, `retained_iff`) |
| the lines at a point are alike: the scattering commutes with their permutations, and every change of line is equally likely | the hypothesis `Problem.Tables.CommutesPerm` of `Problem.Unit.theorem2_free_angle` and `Problem.Tables.P6a_reflection`; the equal weights written into the entries of `Problem.Graph.B`, of `RestEnergy.turnWalk` (`1/4`) and of `F` | the weight `1/4` of a step, `1836` as a mean, the rest energy, `g₀`, `g₁`, `g₂` | theorem (`Step.junction_commutesPerm` for the constructed junction; `SharedRecords.unchanged_sq`, `next_arrival`, `prob_ruleSteps_given_changes`: the weights `1/5` and `1/4`, the table `B/4` and the probability of a word are probabilities of records of one description of the pair) |
| the scattering is the reflection: `2/m` passes to each other line, `1 - 2/m` stays, the phase is `π` | the hypotheses `IsScalar (Ξ * Ξ)` and `¬ IsScalar Ξ` of `P6a_reflection`; the values `2/5`, `3/5`, `1/3`, `5/38` written into `RestEnergy.transmission`, `levelEquation`, `Recurrence.turnTransmission`, `Strengths.strengthTwo`, `strengthThree`, `EndpointWeights.weightTwo`, `weightThree` | `g₀`, `g₂`, `g₃`, the rest energy | theorem for the constructed junction (`Step.junction_eq`, `Step.nextLine_five`, `SharedRecords.both_apply`); that the values written into the definitions named here are those of this junction: open |
| the unresolved end among `n` labels that are alike is uniform | the definitions `EndpointWeights.uniformEnd`, `Recurrence.endState` | the four strengths | theorem (`EndStates`: at an end the label alone is read, so the domain of its states is the diagonal, `labels_indistinguishable_iff`; what lies outside can be rearranged, `signFlip_isRearrangement`; the renamings of the labels keep every probability, `labelChanges_A2`; the unresolved end is the one element of the domain that every renaming keeps, the uniform one, `unresolved_end`, `existsUnique_fixed`; at two lines it is the law of destinations of the walk, `uniformEnd_eq_destWeight`) |
| which test of the two recorded labels belongs to each marking (equal labels for two and for three lines, unequal labels for one, the sole label for none), and the numbers of labels | written into `EndpointWeights.weightOne` to `weightThree` and `Recurrence.derivedPieces` (`EndpointWeights.agree` proves where the pairing squares to one; no theorem selects the test from it) | the four strengths | open |
| a reading on a set of lines is unchanged exactly when its oriented volume is fixed, and the criterion on a generator as the derivative of that volume | the definition `EndpointWeights.FixesReading` | `60`, `g₂`, `g₃` | open |
| the count of the detections on a turn: the system's earlier record stands in the role of the detector, one for each of its six arrivals and the overlap with the line of departure | the definition `RestEnergy.detections` (`6`, and one more along the line of departure) | `1836`, the rest energy | theorem (`EarlierRecord`: the count is a sum of signed means of one-sided readings of the pair, `turnCount_nil`; the table `RestEnergy.detections` is this count outside the reference of `Reference`, `detections_eq_turnCount`; its sum over the turns outside the reference of every turn is `1836`, `sum_turnCount`; the share of the endpoint on the reference of every turn, `endpoint_share`); this sum of means is the mean on the pair of the one observable which the changes of frame of both systems and of the roles keep (`Comparison.keptByFrames_iff`, `Comparison.kept_by_frames_and_roles`, `Comparison.count_of_turn`) |
| one record weighs the same at the two ends and along the path (the matching) | the hypotheses `h5`, `h3` of `EndpointWeights.junction_phases` and of `joint_solution` | the phase of the junction | theorem (`Constraints`: the two equalities are the constraint for the change 'the second system, or the system itself as it was earlier', `detectorChange_A2_iff`; it holds exactly at the phase `π`, `detectorChange_A2_iff_phases`; the constructed step satisfies it, `step_detectorChange_five`, `step_detectorChange_three`); the numbers of labels and the end states on the side of the ends: definitions |
| the return amplitude of a scattering with one free phase | the definition `EndpointWeights.retAmp` (joined to the family of the unitary scatterings by `junction_diag`; not composed with `theorem2_free_angle`) | the phase of the junction | open |
| a closed path on the three other lines has no distinguished first step: the weight `1/m` of a path of `m` arrivals | written into `Reading.readX` and into the series of `CompleteReturn.transmissionLog_eq_closed_returns` | the rest energy | open |
| the source in its two roles, the detecting end and its own history | the definitions `Recurrence.historyMatrix`, `historyLength`, `roundTrip` | `g₂` | open |
| with no line set apart every turn can register | the entry `share 0 = 1` of `EndpointWeights.share` | `g₀` | open |

**Where a definition of the library stands for a step of the derivation.** Besides the rows above, the
following quantities enter the library by their definitions, each with the form that the derivation on
paper derives for it. That the definition is a probability, or a mean, of records of a constructed
description of the pair is in each case work of the library (state: open): the set of lines that the frame
of a turn distinguishes of a step, and the criterion for a set of lines to be left unchanged
(`EndpointWeights.turnSet`, `EndpointWeights.FixesReading`); the share with no line marked
(`EndpointWeights.share`); the pieces of the recurrence of a detection (`Recurrence`: the rate on a step,
the positions of the five steps along the history of a system at rest, the overlap of the two
orientations, the mean logarithm on the three other lines); the three records that the reading of a
recurrence adds (`Reading.readY`: the detections, the endpoint, the field at its level), of which the mean
is proved to be the rest energy (`Reading.mean_readY`). The count of a turn is a theorem: it is the mean
on the pair of the one observable that the changes of frame and of the roles keep (`EarlierRecord`,
`Comparison`).

In further places where the derivation on paper invokes an assumption, and which carry none of the numbers
above, a hypothesis or a definition stands for the application in the same way (among them the paired sign
of a step in `Markings.chi_sq`, the form of the directions in `Propagation.IsDirections`, the inverse
transport of a retraced segment in `Transport.Transport`). The three hypotheses of
`Markings.phase_of_marking` are no longer among them: they are the existence of the marking and the second
assumption for the change in which both systems carry it (`Frames.marking_exists_iff`,
`Frames.bothCarry_A2_iff`, `Frames.frame_solution`).

## 1. Existence, fact, completeness

These statements use only things, observations and their results. No amplitudes or matrices.

| statement | Lean | state |
|---|---|---|
| a kind of thing: its alternatives, the accessible contexts, the result of each | `Kind` | definition |
| A1: two alternatives are indistinguishable when every context gives them the same result; one relation for every kind | `Kind.Indistinguishable` | assumption |
| what exists of a kind; a physical distinction exists exactly when some result differs | `Kind.Physical`, `Kind.physical_ne_iff` | theorem |
| what gives no response does not exist | `Kind.NoResponse`, `Kind.NoResponse.indistinguishable` | theorem |
| a physical quantity is a function of what exists | `Kind.IsPhysical`, `Kind.IsPhysical.lift` | definition |
| a description by names; complete when one name exactly when indistinguishable | `Kind.Naming`, `Kind.Naming.Complete` | definition |
| two complete descriptions differ by exactly one bijection of their names | `Kind.Naming.exists_unique_change` | theorem |
| a quantity has a value in a complete description exactly when it is physical | `Kind.Naming.Complete.factors_iff` | theorem |
| the same for a table with its rows and its columns | `Problem.Names.theorem0_exists`, `theorem0_unique`, `theorem0_bijections` | theorem |
| an exchange keeps every result; a fact is what every exchange keeps | `Kind.Exchange`, `Kind.IsFact` | definition |
| a closed description: participants, their settings and readings, the probability of every recorded sequence; the readings of a setting exhaust | `Description` | definition |
| which records can follow which | `Description.CanFollow`, `CanFollow.prob_ne_zero` | theorem |
| its states, operations, settings, detectors and laws are kinds: five instances of A1 | `Description.states`, `operations`, `settings`, `detectors`, `laws` | definition |
| what exists of the states carries the operations; an operation without response is no operation | `Description.states_append`, `operations_states`, `noResponse_states` | theorem |
| recorded sequences as operations: told apart by what is recorded before and after them | `Description.segments` | definition |
| **sameness is compatible with what follows**: sequences that no record tells apart, each followed by one of two sequences that no record tells apart, give sequences that no record tells apart; so one representative can take the place of another in every derivation | `Description.segments_append`, `operations_iff_segments`, `segments_prob_eq`, `states_segments` | theorem |
| what exists of the operations composes (a monoid) and acts on what exists of the states; the probability is a function of the operation | `Description.Operation`, `Operation.comp`, `comp_assoc`, `id_comp`, `comp_id`, `Operation.prob`, `Operation.act`, `act_comp`, `act_id` | theorem |
| two laws that no record tells apart are one law | `Description.laws_indistinguishable_iff` | theorem |
| A2: participants indistinguishable as detectors can be exchanged with their settings and readings | `Description.exchange`, `Description.A2` | assumption |
| a translation of the operations of one description into those of another, operation by operation | `Description.translate`, `translate_append` | theorem |
| a translation that keeps every probability keeps what can follow what and which states are the same | `Description.canFollow_translate`, `states_of_translate` | theorem |
| it keeps which sequences of operations are the same: sameness can be decided in either description | `Description.segments_of_translate` | theorem |
| two descriptions are equivalent when each reproduces the other; an equivalence relation | `Description.Reproduces`, `Description.Equivalent`, `Equivalent.refl`, `symm`, `trans` | theorem |
| the rank of the table of a description is the same for equivalent descriptions | `Description.rank`, `Description.rank_eq_of_equivalent` | theorem |

## 2. The smallest unit, in two descriptions

| statement | Lean | state |
|---|---|---|
| **by words**: letters with four relations; exactly five letters, thirty-two words, sixteen points, five lines at each | `Problem.words_main` | theorem |
| without the fourth relation: 5, 9, 13, ... letters; without the third: 2, 3, 4, 5 | `Problem.Words.without_E4`, `without_E3` | theorem |
| **by amplitudes**: the description of a pure pair of systems; a setting is an instrument on one system | `Instrument`, `PairState.description` | theorem |
| A1 and A2 give reciprocity of the joint probabilities | `PairState.reciprocal_of_A2` | theorem |
| the exchange of the two systems as a change of the detector: with the smallest shared measurement its constraint holds exactly for the antisymmetric pairing; the four amplitudes with the constraint in the place of a hypothesis | `PairState.swapChanges_A2_of_transpose_eq_neg`, `swapChanges_A2_iff`, `four_amplitudes_of_swapChanges_A2` | theorem |
| what lies outside the domain can be rearranged: a rearrangement keeps every probability, is the identity on the domain, and in a domain there is none but the identity | `Kind.IsRearrangement.prob_eq`, `Kind.rearrangements_A2`, `Kind.isRearrangement_iff`, `Kind.isRearrangement_iff_eq_refl` | theorem |
| the second assumption in general: parts of one sort that are indistinguishable when each is taken alone can be exchanged everywhere; the first module's form is its case of the participants; it has content (a pair that A1 allows and A2 excludes); the constructed description of the shared records satisfies it for its five lines and its two systems | `Description.A2For`, `Description.A2For_participantParts_iff`, `Description.A2For_iff_partsChanges`, `PairState.exists_alone_not_A2For`, `sharedDescription_A2For_lineParts`, `sharedDescription_A2For_participantParts` | theorem |
| the measurements as elements of the domain: a table of elements registered by elements; its classes form a closed table when the table is symmetric, and in general exactly when 'indistinguishable as systems' and 'indistinguishable as detectors' are one relation (there are tables where they differ) | `Kind.IsClosedTable`, `Kind.closedTable_of_symm`, `Kind.isClosedTable_lift_iff`, `Kind.exists_table_not_closed` | theorem |
| the closure from the two assumptions: the exchange of the two roles as a change of the detector; its constraint is the symmetry of the table, and under it the domain is a closed table with the constraint on it; every kind of thing is one side of such a table, with its measurements as elements | `Kind.rolesChange_A2_iff`, `Kind.closedTable_of_rolesChange`, `Kind.table_symm`, `Kind.exists_closedTable_table` | theorem |
| for the pair: the constraint for the exchange of the roles is the reciprocity; the first assumption on the answers of a system holds exactly when the coefficients are invertible, in either role; the four amplitudes from the constraint and the selection of the smallest unit, with no other condition | `PairState.rolesChange_A2_iff_reciprocal`, `PairState.asSystem_A1_iff`, `PairState.isClosedTable_iff`, `PairState.four_amplitudes_of_A2_selection` | theorem |
| parts of one kind: 'indistinguishable alone' is an equivalence, and the second assumption for a sort of parts is one constraint for all renamings that keep the kinds | `Description.aloneSetoid`, `Description.A2For_iff_forall_perm`, `Description.sameKind`, `Description.A2For_iff_kindChanges` | theorem |
| the exchanges of the walk as changes of the detector, with the constraint; the reference of a turn is what the changes that keep its point, and those that keep its line, make of it | `Reference.walkChanges_A2`, `Reference.isWalkExchange_of_keeps`, `Reference.reference_eq_reach` | theorem |
| the two systems are indistinguishable as detectors iff their states alone agree | `PairState.detectors_indistinguishable_iff` | theorem |
| a reciprocal pair has a symmetric or an antisymmetric matrix of coefficients | `PairState.transpose_eq_or_neg` | theorem |
| shared answer; indivisible shared answer | `PairState.Shared`, `Indivisible` | definition |
| **the thing studied: the smallest unit.** A pair of systems in which every pure state has a binary shared test with both answers indivisible and one of them certain: the smallest question that can be put to a system. It is what is asked for; the unknowns are the pairing and the number of amplitudes that permit it | `PairState.SmallestSharedMeasurement`; as a selection in the domain, `PairState.SelectsSmallestUnit` (for every state the least shared answer that is certain on it exists, and the rest of its test is the least shared answer of another state, with the same weight); the two are equivalent for a reciprocal pair, `smallest_iff_selects` | scope (the equivalence: theorem) |
| a finer answer is a statement about records; an indivisible answer is a shared answer with none below it; in the solution the least shared answer of a state is the projector on it and its partner, of trace two; the four amplitudes from the selection | `PairState.below_iff_posSemidef`, `below_iff_mul_eq`, `indivisible_iff_below`, `isLeastShared_iff`, `trace_leastShared`, `four_amplitudes_of_selects` | theorem |
| the sign of the pairing from the second assumption alone: if the probability that the two systems are found in the same state does not depend on the state, the pairing is antisymmetric (two amplitudes or more) | `PairState.transpose_eq_neg_of_sameState` | theorem |
| **four amplitudes**: a reciprocal pair with the smallest shared measurement has `n = 4`, the uniform state of one system and antisymmetric coefficients | `PairState.four_amplitudes` | theorem |
| the same from A1 for the two as detectors and A2, both stated for a closed description | `PairState.four_amplitudes_of_assumptions` | theorem |
| the pairing squares to minus one; every state is orthogonal to its partner | `PairState.pairing_pairing`, `pairing_orthogonal` | theorem |
| shared answers are the projectors commuting with the pairing; indivisible ones are the planes of a state and its partner | `PairState.shared_iff`, `indivisible_iff` | theorem |
| the two conditions of the finite part (a constant self-overlap and two complementary planes) hold for the pairing, so every finite statement proved from them follows from reciprocity and the smallest shared measurement | `PairState.finite_part` | theorem |
| such a pair exists: the scope is not empty | `exists_smallest_shared_measurement` | theorem |
| every two solutions differ by one change of matched bases | `PairState.exists_change_of_basis` | theorem |
| a change of matched bases translates every operation and keeps every probability | `PairState.reproduces_of_change_of_basis` | theorem |
| every two solutions are equivalent descriptions: the pair is determined up to names | `PairState.isPairing_of_solution`, `PairState.description_equivalent` | theorem |
| from a constant self-overlap and two complementary planes: four amplitudes | `Problem.OneSpace.given_conditions` | theorem |
| every pairing is the standard one in suitable matched bases | `IsPairing.normal_form` | theorem |
| the square of a shared observable is a multiple of the identity; `X Y + Y X = ½ Tr(X Y)` | `IsSharedObservable.sq`, `IsSharedObservable.anticomm` | theorem |
| the shared observables form a real space of five dimensions; five anticommuting ones of square one exist and span it | `finrank_sharedObservables`, `exists_frame`, `frame_spans` | theorem |
| the shared observables of square one are the differences of the two answers of a smallest shared measurement | `answer_difference`, `exists_plane_of_sq_one` | theorem |
| the product of the five is `1` or `-1` | `frame_product` | theorem |

## 3. The two descriptions are descriptions of the same things

| statement | Lean | state |
|---|---|---|
| the five matrices of the explicit frame satisfy the four relations of the words; the map from the thirty-two words to matrices is an injective homomorphism | `Problem.Words.rep_E1` to `rep_E4`, `rep_lift_injective` | theorem |
| the points and lines of the words are the graph of the sixteen joint outcomes | `Problem.Words.FiveFacts.vtx`, `FiveFacts.graph` | theorem |
| sixteen joint outcomes of the pair, orthonormal and complete; even sign patterns only | `Problem.Pair.P4b_eigen`, `P4b_orthogonal`, `P4b_complete`, `P4b_odd_zero`, `P4b_even_line` | theorem |
| a step keeps its own sign and reverses the other four; the sign around a square is `-1` in both descriptions | `Problem.Pair.P4c_phases`, `P4c_square`, `Problem.Words.FiveFacts.square` | theorem |
| a frame of a pairing (five anticommuting shared observables of square one) satisfies the relations of the words with the sign `-1`; every signed word has a matrix; two words have the same matrix exactly when they are one word of one of the two quotients | `IsFrame`, `IsFrame.rel_words`, `IsFrame.words`, `IsFrame.exists_unique_quotient`, `IsFrame.words_eq_one_iff` | theorem |
| the result of a word is a function of the word alone: a quarter of the trace of its matrix is `1` for the word `1`, `-1` for the sign, `0` for every other word | `IsFrame.trace_words` | theorem |
| everything proved for five letters with the four relations holds for the matrices of a frame; for every solution of the pair there is such a frame | `IsFrame.fiveFacts`, `PairState.exists_words` | theorem |
| one system is one distinction, in the names of amplitudes: two commuting shared observables of square one are equal or opposite | `IsSharedObservable.eq_or_neg_of_commute` | theorem |
| the names are unique: two frames with the same product differ by one unitary change of basis that carries the one pairing to the other; reversing the five letters exchanges the two products | `IsFrame.exists_unitary`, `IsFrame.neg`, `IsFrame.omega_neg` | theorem |
| sixteen in both descriptions: the rank of the table of the results of the words, and of the table of one system alone | `IsFrame.rank_resultTable`, `Description.single`, `PairState.rank_single` | theorem |
| **the description by signed paths**: a path is a sequence of the five lines; its result is read off its signed word alone (`1`, `-1`, `0`); the result is a function of the word (a line twice at once is nothing, two lines exchanged change the sign, the five in a row are the sign of the quotient, backwards and rotated the same) | `Path`, `pathResult`, `pathResult_cancel`, `pathResult_swap`, `pathResult_five`, `pathResult_reverse`, `pathResult_rotate` | theorem |
| an operation is an amplitude on paths; a later operation of the first system continues every path, an operation of the second stands before every path, read backwards; the probability of a record is the result of going out and back; a closed description with no matrix in it | `PathAmp`, `PathInstrument`, `pathAfter`, `pathProb`, `pathDescription` | theorem |
| the rules of the translation in the names of a frame: `matrix (a b) = matrix b · matrix a`; backwards with the conjugate amplitude is the conjugate transpose; **the second system is the first read backwards**, `J (matrix a)ᵀ = matrix (a reversed) J`; the result is a quarter of the trace | `PathAmp.matrix`, `matrix_mul`, `matrix_adj`, `matrix_rev`, `result_eq_trace` | theorem |
| every matrix is the matrix of an amplitude on paths; an amplitude on paths has the matrix zero exactly when no continuation gives it a result; settings translate both ways | `PathAmp.exists_matrix_eq`, `matrix_eq_zero_iff`, `exists_pathInstrument`, `PathInstrument.sum_matrix`, `PairState.after_eq_matrix` | theorem |
| **the two descriptions are equivalent**: every operation of the one is translated into one operation of the other and every recorded sequence keeps its probability, for each of the two quotients of the words; the two quotients are equivalent; A2 holds in the names of paths | `PairState.description_equivalent_paths`, `pathDescription_equivalent`, `pathDescription_A2` | theorem |
| the first returns of the walk without reversal as sums over the paths of this description, with and without their results (the count of the law in the names of paths, and as a trace in the names of matrices) | `PathReturns.join`, `coeff_Phi_eq_sum_trace`, `prod_firstReturn`, `isPathFirstReturn_iff` | theorem |
| the graph: 16 vertices, 40 edges, five at each, no triangle, two common neighbours, spectrum `5, 1¹⁰, (-3)⁵` | `Problem.Graph.P5a` | theorem |
| one generation: the charges of the sixteen joint outcomes | `Problem.Charges.P14d_multiplets`, `P14d_charges` | theorem |

## 4. A step and the walk

| statement | Lean | state |
|---|---|---|
| a unitary scattering that commutes with the permutations of the lines: one free phase | `Problem.Unit.theorem2_free_angle` | theorem |
| it is the reflection `2J/k - 1` exactly when it is an involution | `Problem.Tables.P6a_reflection` | theorem |
| the phase of a junction is fixed by an endpoint record: the return probability at `m` lines alike is `(1 - 2/m)² + (4(m-1)/m²) cos²(δ/2)`; with the weight `9/250` among ten labels at five lines and `1/72` among eight at three, both phases are `π` | `EndpointWeights.retProb_formula`, `junction_phases` | theorem |
| the junction as the constraint for the renamings of the lines: for a unitary matrix on three or more lines the constraint is the commutation with the permutations, and its solutions are exactly the family with one free phase; on two lines it is weaker; the constructed junction satisfies it | `renameChanges_A2_iff_commutesPerm`, `renameChanges_A2_iff_freeXi`, `renameChanges_two_lines`, `junction_renameChanges_A2` | theorem |
| the phase as the constraint for the change 'the second system, or the system itself as it was earlier': the equality of the two probabilities; it holds exactly at the phase `π`; the constructed step satisfies it, and its weight of a repetition is the return probability at that phase | `detectorChange_A2_iff`, `detectorChange_A2_iff_phases`, `step_detectorChange_five`, `step_detectorChange_three`, `retProb_pi_eq_nextLine` | theorem |
| the walk of changes of line: rows and columns sum to four; every fixed vector is constant; `u = 1/4` | `Problem.Graph.P7a_row_column_sums`, `Problem.Fixed.P7d_fixed_vectors` | theorem |
| the determinant of order eighty and its zeros | `Problem.Det80.det80`, `det80_zeros` | theorem |
| the first returns `F` and `Φ` as power series of the walk; `F(1) = 1`, `F'(1) = 16`, `Φ(1) = -1/19` for the rational functions | `Problem.Returns.F_identity`, `Phi_identity`, `Problem.System.F_one`, `F_hasDerivAt_one`, `Phi_one` | theorem |
| the two motions `cos ω = cos μ cos κ` | `Problem.Clifford.P14b_rotation_quadratic`, `P14b_rotation_eigenvalues` | theorem |
| a path of the walk is a word with no line twice in succession | `RepeatedReturns.follows_arrivals_iff` | theorem |
| a first return traversed twice or more in succession is a path exactly when its last line differs from its first | `RepeatedReturns.follows_twice_iff`, `follows_traversed_iff` | theorem |
| the transfer matrix counts the first returns by their first and last line; the count depends only on whether the two are equal | `RepeatedReturns.retLines_eq_ncard`, `retLines_symm` | theorem |
| the first returns with equal and with different first and last lines, without and with the signs: four rational series, adding up to `F` and `Φ` | `RepeatedReturns.Feq_identity`, `Fne_identity`, `Phieq_identity`, `Phine_identity`, `Feq_add_Fne`, `Phieq_add_Phine` | theorem |
| the sum over all consecutive traversals that are paths of the walk, in closed form | `RepeatedReturns.weight`, `weight_eq` | theorem |
| a step exists by the first assumption: when one system applies a line, the state of neither system changes and no measurement of one system detects it, yet the shared test of every other line goes from certain agreement to certain disagreement | `Histories.step_unseen_alone`, `Histories.step_exists` | theorem |
| the domain of the histories: two histories are indistinguishable exactly when they end on the same joint outcome, whichever of the two systems is said to make them; the domain is the sixteen joint outcomes | `Histories.indistinguishable_iff_endpoint`, `Histories.applied_indistinguishable_iff`, `Histories.first_second_indistinguishable`, `Histories.domain_eq_outcomes`, `Histories.card_histories` | theorem |
| the histories are accumulated from the five steps, each a shared observable applied once: next to the empty history stand the five steps; the same line twice is the empty history; every other element is two different steps; the five are of one kind | `Histories.smallest_unit`, `Histories.two_lines_iff`, `Histories.steps_one_kind` | theorem |
| the new unknown of a history, the amplitude with which a step follows a step: the constraint for the renamings of the lines leaves one phase, the constraint for the detector as a second system or as the system as it was earlier fixes it, and the step that the pair itself makes is that solution | `Histories.level_solution` | theorem |

## 5. The field of a turn

| statement | Lean | state |
|---|---|---|
| the field of the source of a turn in closed form (it holds for a source at any two joint outcomes: `A² = 3 - 2A + 2J` on the graph) | `RestEnergy.resolvent_source` | theorem |
| the response of a turn to itself, `H_b(s) = (3/2)/(4-s) + (1/2)/(8-s)` | `RestEnergy.response_source`, `response_eq` | theorem |
| the passage balance on a graph with `d` lines at each point has exactly one solution; eliminating the directed passages gives the source equation `(L - s) φ = b`, `s = d - (d-1)/z - z`; the net passage along a line is the difference of the field; at `z = 1` the net passage out of a set is the source inside it | `Source.PassageBalance`, `passage_unique`, `passage_exists`, `source_equation`, `passage_flow`, `passage_gauss` | theorem |
| a second source reads the field of the first as the first reads the field of the second; on the sixteen every solution reads `(3/2)/(4-s) + (1/2)/(8-s)` at the emitting turn and `2/((4-s)(8-s))` at a turn on two of the three other lines (`7/16` and `1/16` at `s = 0`) | `Source.reading_reciprocal`, `reading_emitting_turn`, `reading_second_turn`, `readings_at_zero` | theorem |
| the count of a word (alternating along the word): it adds with the parity of what stands before, a line twice at once changes nothing, and the end of a word is read off its count modulo two | `Propagation.altCount`, `altCount_append`, `altCount_append_cons_cons`, `walkEnd_eq` | theorem |
| what the second system tells apart: with its answers two words to the same end overlap with `cos²[θ (n_j(w) - n_j(w'))]` at equal parity and not at all at opposite parity; if no answer tells two words apart their counts are equal | `Propagation.answer_eq`, `overlap_sq`, `quarter_trace_answer_odd`, `overlap_words`, `altCount_eq_of_answers` | theorem |
| position: a reading of position is additive in the count, four dimensions; with the lines alike the five displacements have `v_s · v_t = δ_st - 1/5`, forced by the relabelling and the rank; the position determines the count; the words of even and of odd length stand on two sheets that do not meet | `Propagation.Reading.eq_dot_count`, `finrank_readings`, `gram_alpha_beta`, `IsDirections`, `altCount_eq_of_position_eq`, `range_altCount`, `sheets_disjoint` | theorem |
| the field on the positions: summing over the positions with one outcome commutes with the step; for `s < 0` the series of the neighbour sums is the one bounded solution; a wave on the two sheets has the values `5 ∓ |Z|`, the lower within `ϑ²/3` of `ϑ/2` | `Propagation.fibreSum_nbrSum`, `neumann_solves`, `bounded_solution_unique`, `waveSymbol_eigen`, `band` | theorem |
| two sources at relative rest: across their common displacement the positions are the body-centred cubic lattice, with the cell `ε³/2` | `Propagation.axis`, `uvec_dot`, `bcc_iff`, `proj_sheet_iff`, `cell_volume` | theorem |
| propagation after a shared scattering: the amplitude after `n` scatterings is the Chebyshev polynomial of the neighbour sum over five; the pole `[(5/2)(z + 1/z) - A_⊥(p)]⁻¹`, exact for `0 < |z| < 1`; on the lower band `|ω² - ϑ/5| ≤ ϑ²/5`; with a rest phase `|ω_m² - (θ₀² + q²)| ≤ (θ₀² + q²)²` | `Propagation.dEmb_adj_Upow_dEmb`, `wavepole`, `Bjl_resolvent`, `dispersion`, `common_clock` | theorem |
| the energy of two sources for a symmetric kernel: `W = ½ Σ q φ`, fixed by `∂W/∂q = φ` and `W(0) = 0`; two opposite unit fluxes have the work `-(2/ε) K(x₁, x₂)`; the constants of the far field, `ε/(8π)` and `1/(4π)` | `Propagation.energy_unique`, `work_opposite`, `far_constant`, `green_constant` | theorem |
| the far field of a unit flux as a limit, `r φ → ε/(8π)`, hence `1/(4πr)` (the asymptotic of the sum over paths on the lattice); the convergence of the series for summable sources | — | open |

## 6. Frames, endpoint records, strengths

| statement | Lean | state |
|---|---|---|
| the phase of a marking is `i` or `-i` when its square is real and not one | `Problem.Charges.unitPhase`, `P9a_phase` | theorem |
| the six states odd under the exchange, and the overlap of the two marginals of a state among them: `r(ξ) = 1/2 - |Q(ξ)|²/4`, `Q(ξ) = Σ ξ_a²` | `Markings.finrank_antisymmSub`, `marginals_vecA`, `overlap_vecA` | theorem |
| **the phase of a marking is derived**: a phase `c` on a proper part of the six that changes some overlap at its first use, restores every overlap at its second, and whose second use is not a multiple of one, has a real part and `c² = -1`, `c = ±i` | `Markings.phase_of_marking`, `restoration_all`, `probe_readings` | theorem |
| telling the splits apart: the rank up to complement is `0, 1, 2, 3`; `d(6 - d)` pairs return with one half; the four markings of a turn, and their products on all eight supports | `Markings.rankMod_values`, `split_count`, `turnMarking`, `invariant_marking`, `marking_factorization` | theorem |
| the factor of a step in a marked frame: two participants with the same marking carry `(-1)^{[t ∈ D]} = (-1)^d g(S')/g(S)`, for every set of lines; around a closed path `(-1)^{dL}`; the common phase has `χ² = (-1)^d`, from a square and the five lines in a row; the weight of a step is `u_d = c^{-d}/4`, the root of least modulus | `Markings.pairSign_eq`, `pairSign_closed`, `chi_sq`, `character_marking`, `sector_weight`, `marked_zeros` | theorem |
| with the phase only on the steps along the marked lines every root is below `4` | `Markings.line_marking_below_four` | theorem |
| an internal reading of the phase: the signed cycles of the six and of the five read `det q_D = c^d` | `Markings.sixCycle_marking`, `fiveCycle_marking`, `cycle_return` | theorem |
| the marked form on real coefficients: for two lines four plus and two minus; on its null vectors the chart has the form `Σ_C dy² - dy_k²`; the generators that keep a marking are the rotations of each part; the rotation of the marked plane takes a null vector to a timelike one | `Markings.signature_hk`, `chart_tangent`, `finrank_kD`, `centre_so`, `form_L_neg` | theorem |
| the charge and the mixings of the lines: `Q`, `T₃`, `Y` are diagonal on the sixteen outcomes, `Y = j/2 - l/3`; the twelve mixings that keep the plane of `h` and `k` split orthogonally into three that move `ε_h`, the charge, and the eight mixings of the three other lines; the charge has the values `+1, -1, 0` on the three; the common rotations are ten | `Markings.charge_eigen`, `finrank_l`, `finrank_R`, `R1_eq`, `R2_eq`, `R3_eq`, `ZQ_eq`, `charge_commutator`, `finrank_R0` | theorem |
| that a relabelling of the lines leaves the common phase unchanged on the walk (a hypothesis of `character_is_det_power`); the marginal in the fifteen signs; the time orientation kept by the whole component of the identity | `MarkingsWalk.B_relabel`, `root_relabel`, `MarkingPhases.character_relabel`, `character_det_power` (for the relabellings of the five lines; over all permutations of six directions the hypothesis of `Markings.character_is_det_power` is more than the walk gives and fails for the natural extension, `extension_not_perm_invariant`); `marginal_expansion`, `sum_sq_means`; `time_orientation` | theorem |
| the counts `296`, `60`, `59` | `Problem.FirstSteps.P12a_counts` | theorem |
| the endpoint numbers `9/250`, `1/13`, `1/72`; the marks `19`, `-16`; the pairs `(5,10)`, `(3,8)` among twenty-five | `Problem.System.P12b_first`, `P12b_second`, `P13_o`, `P13_marks`, `P13_weights_two`, `P13_weights_three` | theorem |
| the test of five lines among the odd numbers of lines | `Problem.Family` | theorem |
| one event or two: the pairing in the frame marked by `d` lines squares to `-(-1)^{d(d-1)/2}`, which is `+1` exactly for two and for three lines, exactly where a marking leaves some transitions unchanged | `EndpointWeights.thetaD_sq`, `thetaSign_values`, `agree` | theorem |
| the two ends of a return each record a label: the effects for equal and for unequal labels are forced, `Π₊ = Σ_p |pp⟩⟨pp|`; for uniform ends `Tr[Π₊(T ⊗ T)] = a²/n` and `Tr[Π₋(T ⊗ T)] = a²(1 - 1/n)` | `EndpointWeights.LabelTest`, `LabelTest.plus_eq`, `trace_plus_uniform`, `trace_minus_uniform` | theorem |
| which transitions a marking leaves unchanged, by the criterion on its generators (given here by their definitions): all 296 retained ones for the three lines, the 60 along `h` for the two, none for one line or for none | `EndpointWeights.FixesReading`, `leaves_R3`, `leaves_R2`, `leaves_R1`, `leaves_R0`, `card_unchangedTurns` | theorem |
| the stationary shares: the transfer on the 296 retained turns has rows and columns that add up to one and only constant fixed vectors; a set of `M'` of them has the share `M'/296`; `s₃ = 1`, `s₂ = 60/296`, `s₁ = 1/296²`, `s₀ = 1` | `EndpointWeights.traced`, `traced_row_sum`, `traced_col_sum`, `traced_fixed_const`, `traced_pole_sum`, `share_counts` | theorem |
| the same two records along the path: each of the ten outcomes with two lines is reached with `3/50` (the sum of the squares is `9/250`); a first return that never passes directly between two of the ten has the probability `1/13`, as a sum over paths, and with the signs the returns that do pass cancel at every length; the mark per stop is `1/72` | `EndpointWeights.layer_arrival_prob`, `hasSum_crossingFree`, `cfCount_even`, `coeff_Phi_abs`, `marks_values`, `r3_formula` | theorem |
| the labels alike: `(5, 10)` is the only pair of positive integers for `9/250`; for `1/72` there are five, of which only `(3, 8)` has at most sixteen records; `n` records told apart with certainty need `n` dimensions; one common angle gives the reflection and both pairs together | `EndpointWeights.selection_first`, `reflectionWeight_second_iff`, `selection_second`, `records_le_dim`, `joint_solution` | theorem |
| the weight registered by the two ends in each marking, `π_d = s_d Tr[Π_d (T_d ⊗ T_d)] c_d`: equal labels where the pairing squares to `+1`, unequal labels at one line, the sole label at none | `EndpointWeights.registeredWeight`, `weightZero` to `weightThree` | definition |
| its values: `π₀ = a₀² c₀`, `π₁ = (1/296)² (9/10) c₁`, `π₂ = (60/296)(9/250) c₂`, `π₃ = c₃/72`; the strength of the three-line sector is the amplitude `1/√72` | `EndpointWeights.weightZero_eq` to `weightThree_eq`, `strengthThree_eq_k` | theorem |
| the weight of a detection on a step, the spans of the ten pairs of lines, their overlap | `RepeatedReturns.stepWeight`, `spans`, `overlap` | definition |
| the overlap and the weight of the repeated returns, enclosed | `RepeatedReturns.overlap_enclosure`, `repeatedReturns_enclosure` | theorem |
| the strength of the law between two sources at rest in terms of these | `RepeatedReturns.inverseStrength` | definition |
| its value: `137.035999177079 < 1/g₂ < 137.035999177080` | `RepeatedReturns.inverseStrength_enclosure` | theorem |
| one form for the four sectors: what is found on the transitions, what stays or passes at the meeting, the two among `n` alike, the source's own history, a fact or the amplitude of one | `Strengths.sectorStrength`, `strengthZero`, `strengthOne`, `strengthTwo`, `strengthThree` | definition |
| the four numbers: `5.906152493e-39 < g₀ < 5.906152494e-39`, `1.0268268587e-5 < g₁ < 1.0268268588e-5`, `137.035999177079 < 1/g₂ < 137.035999177080`, `0.117851130197 < g₃ < 0.117851130198` | `Strengths.strengthZero_enclosure`, `strengthOne_enclosure`, `strengthTwo_enclosure`, `strengthThree_enclosure` | theorem |
| the two strengths that stand with the square of the unit of energy, one over the other | `Strengths.ratio_enclosure` | theorem |
| **each of the four strengths is the one form at pieces derived on the walk and on the pair**: what is found on the transitions (`320/320`; `1/296` for each of two records; `60/296`; `296/296`), what stays or passes at the meeting (`e^ℓ`; `|1 - 2/m|` at one, five and three lines), the two among `n` alike (`Tr 1/1²`, `Tr Π₋/10²`, `Tr Π₊/10²`, `Tr Π₊/8²`), the source's own history (`1`; `W`; the first entry of the inverse of the matrix of its two roles; `1`) | `Recurrence.strengths_one_form`, `strengthZero_derived` to `strengthThree_derived`, `sectorStrength_eq_endpointTrace` | theorem |
| **what the two ends of a return register is the four strengths**: the tests of equal and of unequal labels, the unresolved end and the endpoint trace are the same things in both chapters, and every pair of effects that tests the labels is these two; the retained turns, the turns that start outside the recorded arrivals and the first steps are one set of `296`, the `60` marked turns are the transitions that the marking of two lines leaves unchanged; the four shares are what is found on the transitions, squared where two independent records are found; `π₀ = g₀` with `a₀ = e^ℓ`, `π₁ = g₁` with `c₁ = W`, `π₂ = g₂` with `c₂` the first entry of the inverse of the matrix of the two roles, `π₃ = g₃²`, `g₃ = k` | `RegisteredStrengths.equalLabels_eq_plusEffect`, `unequalLabels_eq_compl`, `labelTest_eq`, `endpointTrace_eq_trace`, `sectorStrength_eq_registeredWeight`, `retained_same`, `marked_same`, `share_eq_found`, `share_eq_records`, `weightZero_registered` to `weightThree_registered`, `strengths_registered`, `registered_derivedPieces`, `strengthThree_eq_sqrt`, `strengthThree_eq_kOct` | theorem |
| the first returns from uniform arrivals at the origin: a word of `n` lines has the probability `(4/5) 4^{-n}`; their series converges beyond the unit circle; the mean length is `16`, the second and third moments `412` and `15493`; the stationary weights of an arrival and of a turn are `1/80` and `1/320` | `Recurrence.wordProb_eq`, `hasSum_firstReturn`, `hasSum_steps_one`, `hasSum_moments_two_three`, `stationary_arcs`, `stationary_turns` | theorem |
| the rate of a detection: a mark carried once by every return moves the pole of the series of returns at the rate `1/16`, so `ν = (9/250)/16 = 9/4000`; the five marks `0, 1, 2, 3, x` with separations adding up to `5 · 16` have `x = 19` or `-16`, and their ten separations are the spans | `Recurrence.pole_shift`, `stepWeight_eq_rate`, `separations_sum`, `separations_eq_spans` | theorem |
| the overlap is a determinant: every one of the ten outcomes has the same cross weight, the overlap matrix of the three lines is that weight times one, and `H` is its determinant; `e^{-243/16000} ≤ H < 1` | `Recurrence.crossWeight_eq_amp`, `overlapMatrix_eq`, `overlap_eq_det`, `overlap_lt_one`, `overlap_ge` | theorem |
| the norm of one step: `16 W = √H F'(√H) = Σ n f_n H^{n/2}`, `0 < W < 1` | `Recurrence.hasSum_stepNorm`, `stepNorm_bounds'` | theorem |
| the source's own history: the interval to the next detecting turn holds `296` retained turns on average; eliminating the history from the matrix of the two roles gives `Σ δ^j = D/(D - νH)`, `δ = νH/(1 + 296 + 𝒩)`, `0 < δ < 10⁻⁵`; `1/g₂ = (3700/27)(1 - δ)`; `1.00000757363002 < 1/(1 - δ) < 1.00000757363003` | `Recurrence.mean_retained_return`, `historyMatrix_inv`, `recurrenceFactor_eq`, `recurrenceWeight_bounds`, `inverse_strengthTwo`, `recurrenceFactor_enclosure` | theorem |
| the repeated returns after `J` traversals: the rest is positive and below `(256/2805) 256^{-J}` | `Recurrence.repeatedReturns_tail` | theorem |
| the whole frame: between two returns to the origin every arrival is occupied `1/5` on average and every turn `1/20` (sixteen steps, three of them retained departures along `h`); `(59/296)/(64/320) = 295/296`; `e^ℓ = (2/5)^48 (295/296)^9` | `Recurrence.occupation_eq`, `occupation_exists`, `occupation_sums`, `upsilon`, `exp_meanLogTransmission` | theorem |
| propagation between two distinct records, the finite steps: the transfer on two sheets with a phase on each change of line; on vectors constant in the outcome the root obeys `λ² - |Z| λ + 4 = 0`, with `dλ/d|Z| = 4/3` at `|Z| = 5` and the coefficient `-2/3` of `ε²|p|²` | `Recurrence.twoSheetsP`, `twoSheet_eqs`, `twoSheet_branch`, `branch_root`, `pole_expansion` | theorem |
| the factors at the two ends: the displacement of `ε_h` under the twelve mixings has the spectrum `1/2, 1/2, 4/5` on three of them and vanishes on the others; the charge of a line state is `-q_t`; the contraction of the generators at a triplet and its conjugate is `(1/6) 1 - (3/2) P₁` (`-4/3` and `1/6`) | `Recurrence.displacement_spectrum`, `displacement_off_R1`, `charge_line_state`, `colourContraction_eq`, `colour_eigenvalues` | theorem |
| the contact at a momentum differs from its value at rest by at most `(15493/40) ε²|p|²`, given the bound on the displacement after `j` steps | `Recurrence.contact_bound`, `contact_constant` | theorem |
| the kernel `e^{-μr}/(4πr)`: `(rG)''/r = μ² G` away from the origin, and its flux tends to one | `Recurrence.kernel_radial`, `kernel_flux`, `kernel_flux_limit` | theorem |
| the static laws on space (the kernel as the inverse of `μ² - ∇²` with a point source; the potentials of two sources); the remainder of the propagation pole and the uniqueness of its branch | — | open |
| the domain of the frames: what is read of a frame is the overlap of the two marginals after it; two unitary frames are indistinguishable exactly when the modulus of the quadratic form after them agrees on every unit vector; the overall phase is a name, and so is a marking with the phase `-1` on a real part | `Frames.frames`, `Frames.indistinguishable_iff`, `Frames.phase_indistinguishable`, `Frames.phase_isRearrangement`, `Frames.unfound_indistinguishable` | theorem |
| one marking of a frame: 'one use changes some overlap' is 'the marking is not indistinguishable from no frame'; 'two uses restore every overlap' is the second assumption for the change in which both systems carry the marking; with these the phase is `±i` on a real part, and such a marking exists on every proper coordinate part | `Frames.marking_exists_iff`, `Frames.bothCarry_iff`, `Frames.bothCarry_A2_iff`, `Frames.frame_solution`, `Frames.frame_solution_exists` | theorem |
| what is a name in a frame: the sign of the phase; the complement of the marked part; so a frame is fixed by `d = min(k, 6 - k)`, the four markings of a turn have `d = 0, 1, 2, 3`, and the weight of a step in the frame `d` is `c^{-d}/4` | `Frames.sign_indistinguishable`, `Frames.marking_compl`, `Frames.compl_indistinguishable`, `Frames.frame_rank_iff`, `Frames.turnMarking_rank`, `Frames.frame_weight` | theorem |
| the equations in the intermediate quantities chosen for computing the strengths (sixty-eight unknowns, seventy-five equations, the coefficients objects of the library) have exactly one solution, with the four strengths of the library; seven of the equations follow from the others; each pair of a number of steps and a number of states is the only candidate that solves its equation | `JointSystem.Unknowns`, `JointSystem.Equations`, `JointSystem.exists_unique`, `JointSystem.solution`, `JointSystem.equations_iff_kept`, `JointSystem.unique_pairs` | theorem (a lemma on chosen quantities, not a stage of the line) |

## 7. The rest energy of a complete return

| statement | Lean | state |
|---|---|---|
| the count of detections on a turn; their sum `1836` | `RestEnergy.detections`, `sum_detections` | theorem |
| every turn occurs once on average between two occurrences of a given turn; the mean number of detections is `1836` | `RestEnergy.mean_visits_eq_one`, `mean_detections` | theorem |
| the transmission at the recorded endpoint: `2/5` with the weight `1/6`; `0.1527151219790 < (1/6) ln(5/2) < 0.1527151219791` | `RestEnergy.transmission_spectrum`, `transmissionLog_enclosure` | theorem |
| the equation of the lowest level has one negative root; `-4.17099052567125e-5 < s* < -4.17099052567124e-5` | `RestEnergy.level_unique`, `level_enclosure` | theorem |
| the rest energy of the complete return, `1836.152673412073 < R < 1836.152673412075` | `RestEnergy.restEnergyRatio_enclosure` | theorem |
| **the count is the phase**: a weight on the turns moves the root of the law by the sum of the weights over the eighty arrivals; with a phase for every record the phase of the root advances at the rate of the count over `320`: `1836/320` for the detections, `1/320` for the reference turn alone | `CommonPhase.weightedStep`, `hasDerivAt_root`, `root_slope`, `sum_detections_real`, `sum_indicator_turn` | theorem |
| every step carries one common phase: phases on the turns leave a root of full size only if they are one common phase up to a change of frame at each arrival | `CommonPhase.common_phase`, `common_phase_root` | theorem |
| on the returns to a turn the root of the series of returns moves by the mean reading over the mean length; against the reference turn the length cancels; nothing is assumed on the joint law of the length and the reading | `CommonPhase.root_slope_of_returns`, `root_slope_ratio` | theorem |
| the complete return: a first return to the reference turn with its three records (the detections; the closed returns at the recorded endpoint, with its share; the signed readings of the turn and its field at the level); its reading `Y` is their sum, and the rest energy in units of the energy of the turn is the mean of `Y` | `RestEnergy.restEnergyRatio`, `CompleteReturn.restEnergyRatio_eq_means`, `Reading.mean_readY` | scope |
| the first returns to the reference turn as words of excursions: a first return of `T` turns has the probability `4^{-T}`; the return is certain, so the first returns are a probability space; every one of the 320 turns occurs once on average in a first return; the mean number of turns is `320`, of detections `1836` | `Reading.IsReturnWord`, `wordSum_one`, `returnPMF`, `retFrom_eq_one`, `wordSum_count`, `mean_turns`, `mean_detections_return` | theorem |
| **the reading `Y = N_e + X/6 + Z₅ - H_b(s*) Z₃₃` as a function on the first-return words**, with the events of its three records (the detections of the turns; the first arrivals on the three other lines; five distinct arrival lines; two triples that permute the three); **its mean is the rest energy**, `E Y = R`; `|Y| ≤ 7T + 10⁵` on every first return | `Reading.detectionsOf`, `readX`, `readZ5`, `readZ33`, `readY`, `mean_readY`, `abs_readY_le` | theorem |
| the length of a first return: the first returns of `n + 2` lines grow at most like `(15/4)^n`; `E ρ^T ≤ 10000` for `ρ = 1 + 10⁻⁷`; `Pr(T > 80 m) ≤ (1 - 4^{-80})^m` | `Reading.retLines_div_le`, `wordSum_rho_le`, `integrable_rho_pow`, `tail_turns` | theorem |
| **the root of the series of returns on the walk**: `E[z^T e^{-ivY} e^{-iu}] = 1` has a root `z(v, u)` near `(0, 0)` with `z(0, 0) = 1`, differentiable there, with `320 ∂_v z = i R` and `320 ∂_u z = i`; so the hypotheses of `CommonPhase.root_slope_of_returns` hold on the walk, and the slope of the root is `i R/320` with nothing assumed | `Reading.exists_root_of_returns`, `root_slope_walk` | theorem |
| over many returns at a fixed total phase only the mean reading remains: `|(E e^{-ivY/j})^j - e^{-iv E Y}| ≤ v² Var(Y)/(2j)` | `CompleteReturn.charFun_pow_sub_le`, `tendsto_charFun_pow` | theorem |
| the walk that left the origin along `p` first returns along `q` with `21/121` (`q = p`) or `25/121`; with the signs, `-1/95` for every pair of lines | `CompleteReturn.returnProb_eq`, `signedReturn_eq` | theorem |
| successive returns: a prescribed sequence of `m` arrival labels has the signed weight `(-1/95)^m`; `m` arrivals on the three complementary lines | `CompleteReturn.departure_mul_signedKernel`, `sum_returnKernel_complement`, `sum_departure_returnKernel_complement`, `prefix_count` | theorem |
| the endpoint: the closed returns on the three complementary lines sum to `-ln det(1 - B_C) = ln(5/2)`; four of the twenty-four turns from the source arrivals lead into them | `CompleteReturn.det_one_sub_complementKernel`, `hasSum_closed_returns`, `card_turns_within_source`, `transmissionLog_eq_closed_returns` | theorem |
| the alternating product of distinct labels is their product; distinct labels lead back to the origin only if they are all five, to the other endpoint only if they are the three complementary ones | `CompleteReturn.alternating_product`, `reached_eq_empty_iff`, `reached_eq_pair_iff` | theorem |
| a label weighs `-a`, `a = 5/38`, in units of the transmission per line; the direct return `(-a)^5`, the passage to the other endpoint `(-a)^3`: the coefficients of the level equation | `CompleteReturn.label_weight`, `direct_return_weight`, `field_passage_weight`, `levelEquation_eq` | theorem |
| the level equation is the eigenvalue condition of the turn coupled to its field | `CompleteReturn.coupled_eigen_iff` | theorem |
| the observable by which a system is compared with its detector is what the names leave: the observables of the pair that every change of frame of both systems keeps are the combinations of `1`, the sum `S1` of the five shared tests and the sum `S2` over the ten pairs of lines, a space of dimension three; the exchange of the two roles keeps `1` and `S1` and reverses `S2`; the count of a turn, `6 + [s = h]`, is the mean on the pair of `1 + S1` and of the product of the two readings | `Comparison.keptByFrames_iff`, `Comparison.finrank_keptSubspace`, `Comparison.roles_values`, `Comparison.kept_by_frames_and_roles`, `Comparison.comparison_values`, `Comparison.six_sign_observables`, `Comparison.count_of_turn` | theorem |

## 8. Motion and fields

| statement | Lean | state |
|---|---|---|
| a system in motion: the direction `N = α γ_h + Σ v_j γ_j` with `N N = 1` | `Motion.Frame`, `Motion.direction`, `direction_sq`, `direction_herm`, `direction_trace` | theorem |
| the joint probability of two moving systems on the plane of the turn, `(1 - v_A·v_B)/8`; the relative Lorentz factor from three probabilities, `p_AB/√(p_AA p_BB) = (1 - v_A·v_B)/(α_A α_B)` | `Motion.planeProb_states`, `lorentz_factor` | theorem |
| energy and momentum, `E = R/α`, `p = E v`, `E² - p² = R²`; `β⁰ = γ_h`, `β^j = γ_h γ_j` obey the relations of four dimensions; the form of Dirac's equation `(E β⁰ - Σ p_j β^j - R)(1 + N)/2 = 0` | `Motion.energy_momentum`, `beta_rel`, `dirac` | theorem |
| the current between two momenta is conserved; the contraction of two energy currents is `2χ² - 1` | `Motion.current_conservation`, `cyclic_contraction` | theorem |
| one step with a displacement: `e^{-iqγ_j/2} e^{-iθγ_h} e^{-iqγ_j/2} = cos ω - i sin ω N`, `cos ω = cos θ cos q`; at rest the frequency is `θ`, the curvature `cot θ` | `Motion.one_step`, `dispersion_rest`, `dispersion_curvature` (and `Problem.Clifford.P14b_rotation_quadratic`) | theorem |
| charge: the lines `h`, `k` and the three others carry `0`, `1`, `-1/3`; the transfers along a word add to the difference of its ends; a return transfers `-1` on its closing turn and `+1` on the rest | `Motion.charge`, `sum_charge`, `sum_transfers`, `closing_transfer` | theorem |
| the detections emitted at the sixteen joint outcomes over one return: `0`, `100`, and fourteen times `124` | `Motion.emission_eq`, `sum_emission` | theorem |
| the phase emitted at the sixteen joint outcomes over a first return: the detections of the turns that start there and, at the origin, the endpoint phase of the closing departure, `R - 1836`; `100` at the other end of `h`, `124` at the fourteen others, `R` in total; each is the mean of a reading of the first returns at that outcome, and these readings add up to `Y` on every first return | `Reading.emitted`, `emitted_origin`, `sum_emitted`, `mean_emittedRead`, `sum_emittedRead` | theorem |
| **the same number in three places**: with `θ(v) = -arg E e^{-ivY}` the phase of the complete return and `v` that of the reference turn, the ratio of the rest frequencies `θ(v)/v`, the inverse ratio of the curvatures `tan θ(v)/tan v`, and the residue of the pole between two ends over that of one end all tend to the mean reading `E Y` (rest energy, inertia, strength as a source) | `Motion.hasDerivAt_neg_arg_charFun`, `tendsto_rest_frequency_ratio`, `tendsto_curvature_ratio`, `tendsto_renewal_residue` | theorem |
| the residue of the pole between two ends on the two sheets of the walk: when both parities of the length occur, only the sum of the two sheets has a pole at `z = 1`, with the residue `E A · E B / E T` times its projector; on the first returns both parities occur | `Reading.tendsto_renewal_residue_matrix`, `abs_mean_parity_lt_one` | theorem |
| the weak contact, in any frame: the chirality `i β⁰ β^a β^b β^c` squares to one, commutes with every direction of space and is reversed by `γ_h` and `γ_k`; a common helicity has the weight `(1 - n·m)/8`; the contact `K` of the plane of the turn has `K² = 8K`, `Tr K = 16`, `K = 8(R₊ + R₋)` with two chiral projectors of trace one, and its left-chiral part is `16 R₋`; `K` is eight times the product of the three tests of the lines of space; the phases of the charges move each junction amplitude by the phase of the transferred charge and change no probability | `Reading.helicity`, `trace_helicity_weight`, `contactK_eq_add`, `contactA_eq_mul`, `contactK_sq`, `trace_contactK`, `contactK_eq_R`, `contactR_sq`, `trace_contactR`, `contactKL_eq`, `eight_lineTests`, `transfer_entry`, `norm_transfer_entry`, `pairing_ratios` | theorem |
| the weak contact on the sixteen records and its sums over spins; the pole between two ends beyond rest and the charged mode | — | open |
| the complete return in the place of the turn in one step with a displacement (its phase `θ(v)` in the place of `θ`), joined to the three limits above in one statement | — | open |
| the sign of a step is real, the same in both directions and opposite on the two ways across a square; 80 pairs of opposite corners, 40 squares | `Transport.sign`, `ph_eq_sign`, `sign_back`, `sign_two_paths`, `card_opposite_pairs`, `card_square` | theorem |
| with a transport on every line the table of the lines squared is `5 + E`, `E` joining opposite corners only, the two ways differing by what is carried around the square; `Tr(A E) = 0`; `det(c - A) det(c + A) = det(c² - 5 - E)`; a change of frame at every point changes no determinant | `Transport.Transport.table_mul_table`, `E_opposite`, `trace_table_mul_E`, `det_paired`, `det_table_change` | theorem |
| **the formula on the squares**: `Tr(E E) = 8 Σ Tr[1 - (W + W⁻¹)/2]` over the forty squares, for every transport with an inverse; for a unitary one it is `8 Σ Re Tr(1 - W) ≥ 0`, for a real positive factor `≤ 0`: the sign follows the kind of transport | `Transport.Transport.trace_E_mul_E_squares`, `Transport.UnitaryTransport.trace_E_mul_E_re`, `trace_E_mul_E_nonneg`, `Transport.RealTransport.trace_E_mul_E_nonpos` | theorem |
| the determinant with a transport: `det(1 - uB) = (1 - u²)^{24n} det[(1 + 4u²) - uA]` for every `u`; the weights `u` and `-u` together; the coefficient of the sum over the squares is `1/200` for no or two lines set apart and `1/98` for one or three | `Transport.Transport.bass`, `bass_paired`, `half_trace_X_sq`, `kappa_marking` | theorem |
| the current of a field with a transport reverses with the step, and its sum over the five lines at a point is `[φ_S, b_S]`: conserved where there is no source; the two variations of the sum over the turns cancel | `Transport.Transport.current_reverse`, `sum_current`, `cut_prop`, `cut_end`, `cut_sum` | theorem |
| a loop through third degree: `Re Tr(1 - U) = -½ Tr X² - Tr(X Y)` on the terms to the third degree; a single phase has no cubic term; two generators that do not commute give `½ λ³ |[Y₂, Y₁]|²` | `Transport.re_trace_third`, `phase_second_order`, `noncommuting_cubic`, `noncommuting_cubic_pos` | theorem |
| the signed response to mixings of the three lines: `C₃(U) = (|Tr U|² - 1)/576 = (9 P₁ - 1)/576`, at most `1/72`, negative exactly for `|Tr U| < 1` | `Transport.C3_eq`, `C3_eq_singlet`, `C3_le_C3_one`, `C3_neg_iff`, `C3_omega` | theorem |
| the sum over the two ends of every turn, `Σ_w B_w B_w† = 2(25 - A²)` and its response `ζ dim`; the rest of the sum over the squares beyond the second order; the derivatives at rest of the signed response | `UnitaryTransport.sum_turnB`, `turnSum_eq`; `plaquette_log`, `re_trace_loop_quartic`, `GeneratedTransport.sum_squares_third`; `hessian_C3`, `third_C3`, `hessian_singletProb` | theorem |
| the field as the variable (the Legendre transform of the response) | — | open |
| the long-wavelength equations of the four responses | — | open |

## 9. Matter

| statement | Lean | state |
|---|---|---|
| which joint records of the three unrecorded lines every mixing keeps; two and three doublets; the counts of occupations | `Invariants.kept_eq_bot`, `kept_one_one`, `kept_three_zero`, `kept_two_two`, `isKept_iff_mixing`, `doublet_types`, `occupation_totals` | theorem |
| a closed shape on the sixteen points, the walk on it and its stationary frequencies; the mean count of a first return, `1836` on the whole for every turn; the repeated departure, `1/4` on the whole and at least `1/4 + 1/117` on every other closed shape | `ClosedShapes.ClosedShape`, `mean_count`, `whole_mean_count`, `whole_reading_eq_detections`, `repeatMean_whole`, `repeatMean_ge`, `repeatMean_eq_iff` | theorem; the reading of a turn on a shape: specified |
| the response of a turn on the sixteen points; one closed word through every turn; the standing wave on it | `PointResponse.response_solves`, `response_unique`, `turn_occurs_once`, `polygon_closes`, `detections_between`, `wave_norm` | theorem; the response studied and the amplitudes of the wave: specified |
| the three grades of the sixteen outcomes, `1 + 10 + 5`; one signed first return on each; the two ratios | `Grades.three_grades`, `conj_blade`, `hasSum_negReturns`, `turnResponse_grades`, `ratioTen_enclosure`, `ratioFive_enclosure`, `ratios_determine` | theorem; that the two ratios are ratios of rest energies: specified |
| each further kind of matter is a further thing to study, in the form of section 7 | — | scope, not yet taken up |
