# The frame of the library

Start here. This page is the whole structure in one arrangement, the line: first the line itself (the scope,
the two rules, the three equations, and one table of the unknowns that are solved, each row with its
theorems); then the chapters, folder by folder, each folder a part of the line; then the two sorts of
variable, and the form of a chapter. `PROOF_MAP.md` is the picture of this page; `STATUS.md` lists every
statement, by the same folders.

## The line

The derivation has one unknown: what stands for the detector. A description returns the probability of an
outcome of a measurement on an element. What detects is described as what responds, a system in a state, so
that the measurements are themselves among the elements.

The line has four parts and no others: a scope, the two rules that carry the names A1 and A2, the unknowns
that are solved from them, and three equations for one finite matrix. No assumption about nature is
declared: the two rules are rules of the logic. Everything after the first unknowns is one of the three
equations on a matrix of the library. Nothing in the line is followed in time: the sixteen joint outcomes,
the eighty arrivals of a line at an outcome and the three hundred and twenty turns (a line in and a line out
at an outcome) are there at once (`Problem.Graph.P5a`, `TurnWalk.card_turn`), every turn with the same share
(`TurnWalk.stationary_turns`), and the matrix that joins them is solved as a whole. A sum over a number of
steps, where one appears, is a way of computing an inverse (`Kernel.series`).

### 1. The scope

The scope says what is described. It is chosen, not derived; it is the only part of the line that is chosen.

| | what is studied | where it stands |
|---|---|---|
| 1 | a pair of systems in a pure state whose exchange keeps what the two have in common; a test with two outcomes that has a definite common answer on every pure state, both answers possible, no answer divisible | `PairState.SmallestSharedMeasurement`, `PairState.SelectsSmallestUnit` |
| 2 | a meeting keeps its line in and its line out; a marking carries the shortest phase of which one use changes an overlap and two uses restore every overlap; lines that are not told apart are compared by the oriented return of the whole set; the detector is a second system, or the system across its own record | the hypotheses of `Markings.phase_of_marking`; `EndpointWeights.fixesReading_iff_fixesVolume`; `detectorChange_A2_iff` |
| 3 | what two ends read back with one unit: equal labels where a system can find itself again, the other answer of the same test where it cannot, the one label where there is one; the labels on one turn and the transfers across turns are kept separately; of a source that does not keep its line in, the sum over its lines in; with no marking, the transfer of the whole set of lines around a loop; of a registered return, one whole period of its phase and the next return to the same outcome; of a third meeting that leaves a rotation, its response to the two ends; against the weak current, spins not resolved and one leg without mass | `EndpointWeights.registeredWeight`, `EndpointWeights.agree`, `TwoDetectors.same_two_lines`, `SeparateLabels.ten_labels`, `Source.source_equation`, `DetectionRecords.frame_zero_records`, `SourceCycle.registered`, `MarkNumbers.markN_eq_frameRanks_meanSteps`, `ThirdMeeting.insertion`, `ContactSums.spinSum_massless_leg` |
| 4 | a charged whole with one of its own turns as reference, and three readings on that one loop: the signs of its two ends, the closed loops of the three other lines, the directed return | `RestRatio.restRatio`, `Reading.readY` |

### 2. The two rules

Neither is an assumption about nature: each is a rule of the logic under a physical name
(`OneProbability`).

A1 is the domain: two elements of a description are one exactly when no outcome probability tells them apart
(`Kind.A1`). What exists is the quotient by that relation (`Kind.Physical`, `Kind.toPhysical_eq_iff`,
`Kind.domain_A1`), and what it makes one can replace each other in every function of what exists
(`Kind.substitution`).

A2 says that one fact has one probability. A change of names carries a writing of a record to another
writing, and 'every change keeps the probability' holds exactly when the probability is a function of the
record without the names, in exactly one way (`OneProbability.invariant_iff_factors`; it rests on the
soundness of quotients alone). For a change of the detector to another system of the same kind, which acts
on the elements and on the measurements, this is the constraint `Kind.Changes.A2`
(`Kind.Changes.A2_iff_factors`); for the exchange of two participants it is A1 applied to the whole
description and its copy with the two names exchanged (`Description.exchangeInvariant_iff_same_law`). For a
candidate it is an equation: the candidate solves it, or it describes a case in which the names can be told
apart (`PairState.examplePair_not_factors`). What lies outside the domain is a name and can be changed
freely (`Kind.two_sorts`).

### 3. The three equations

They are equations for one matrix of transfers on a finite set, with a count. They are theorems for any finite
matrix.

| | the equation | theorems |
|---|---|---|
| K | THE KERNEL `K(z) = 1 - z T`. A vector that the kernel sends to zero is a whole loop that returns to itself; a vector that the kernel sends to a source is the response to that source. | `Kernel.sourced` (an invertible kernel: one response to every source), `Kernel.closed` (a loop that returns to itself exists exactly where the determinant vanishes), `Kernel.series` (the sum over the numbers of steps is the inverse, where it converges), `Kernel.det_kernel_trace` (the determinant is the exponential of minus the closed loops, a loop of `m` steps with the divisor `m`) |
| E | ELIMINATION. When a part of the set is eliminated, what is left on the kept part is one less the first returns to the kept part; the kept block of the inverse of the kernel is the inverse of that; the determinant factorizes. At the count one, unit sums of rows and of columns pass to the first returns, a source keeps its total, and a whole return counted on the kept part has the length of the whole set. | `Kernel.schur`, `Kernel.inv_kept`, `Kernel.det_kernel`, `Kernel.reduced_source`, `Kernel.reduced_row_sum`, `Kernel.reduced_col_sum`, `Kernel.reduced_source_total`, `Kernel.count_whole` |
| D | ONE DENOMINATOR. At a simple root of the kernel, with its right and its left vector, the residue of the inverse and the motion of the root under a mark have the same denominator, the derivative of the kernel in the count taken between the two vectors. The source that a marked step makes of the right vector is the first-order change of the closed branch under the mark; the response to that source, over the response to the right vector itself, tends to the mark taken between the two vectors, whatever reads it: the open response and the motion of the root are two readings of one family. Where the rows and the columns of the matrix add up to one the right vector is the uniform one, the unit source. | `OneDenominator.tendsto_residue`, `OneDenominator.root_of_family`, `OneDenominator.one_denominator`, `OneDenominator.marked_source`, `OneDenominator.sourced_ratio`, `OneDenominator.source_is_response`, `OneDenominator.phase_mark` |

### 4. The unknowns that are solved

Every row is an unknown, its equation and its solution, and every solution is a theorem. The equation is A1;
or A2 for a named change (the probability is a function of the record without the names that the change
exchanges); or a clause of the scope; or one of the three equations K, E, D on a matrix of the library. No
parameter is left free, and a row uses the solutions of the rows before it.

From row 8 on the quantities are defined on one figure, the 320 turns with one turn that keeps its own record.
No definition of `TurnWalk`, `TurnMarks`, `LabelSet`, `Shares`, `FourWeights` or `RestRatio` holds a number of
the result:
a number is the value in a theorem. These chapters prove their quantities equal to those of the chapters
written before them, which hold the computations that the rows cite (among them `History/Strengths` and
`Return/RestEnergy`, which write a result into a definition, and `WalkNumbers`, `MarkNumbers`, `EndNumbers`,
`ReadingNumbers`, which prove each written number equal to its quantity).

**The pair and the figure.**

| | unknown | equation | solution | theorems |
|---|---|---|---|---|
| 1 | which recorded sequences are one | A1 | a recorded sequence can be replaced by one that no record tells apart from it; two descriptions that reproduce each other have tables of the same rank | `Description.segments_append`, `Description.rank_eq_of_equivalent` |
| 2 | the unit: how a common test of two outcomes is realized on a pure pair, and the number of its amplitudes | A2 for the exchange of the two systems; scope 1 | the answers of the common test are projectors which the pairing carries into their conjugates, and the common marginal is `1/n`; four amplitudes, and the pairing squares to minus one; the answer of a state is the plane of the state and its partner, with the probability one half; five shared observables of square one that anticommute, and no sixth; sixteen joint outcomes with five lines at each, a line carrying an outcome to the outcome with the four other answers changed | `FromAxiomsToFacts.oneProbabilityForThePair_iff`, `PairState.swapChanges_A2_iff_factors`, `PairState.reciprocal_of_A2`, `PairState.four_amplitudes_of_A2_selection`, `PairState.indivisible_iff`, `exists_frame`, `finrank_sharedObservables`, `IsFrame.words`, `Problem.Graph.P5a` |
| 3 | what stands for the detector | A2 for the exchange of the roles of system and detector | the measurements are themselves elements: the exchange keeps the table of the description, for the pair it is the reciprocity, and the record left at the other end, by a second system or by the system itself as it was earlier, has the same effect | `Kind.closedTable_of_rolesChange`, `PairState.rolesChange_A2_iff_reciprocal`, `PairState.isClosedTable_iff`, `EarlierRecord.prob_readings` |
| 4 | the junction, the amplitude with which a line follows a line, and the matrix of the turns | A2 for the renamings of the lines | on `m ≥ 3` lines the reflection, `2/m` to each line less one on the line itself; given a change of line every other line has the same probability, the entry `1/4` of the matrix of the turns; its rows and columns add up to one and its fixed vectors are constant, every arrival `1/80` and every turn `1/320`; every turn occurs once in the mean between two occurrences of a given turn | `Step.unchangedOn_iff`, `Step.junction_eq`, `Histories.level_solution`, `TurnWalk.changeProb`, `TurnWalk.turnWalk_apply`, `TurnWalk.turnWalk_fixed_const`, `TurnWalk.stationary_turns`, `TurnWalk.mean_visits_eq_one`, `Problem.Fixed.P7d_fixed_vectors` |
| 5 | the field of a source at the points | E: the directed passages eliminated | `(L - s) φ = b` with `L = 5 - A` and `s = 5 - 4/z - z`; a second source reads the field of the first as the first reads the field of the second; for a source that keeps its line out the total does not depend on the direction, `(-s) Σ φ = Σ q`, the unit of flux | `Source.passage_unique`, `Source.source_equation`, `Source.reading_reciprocal`, `DirectedSource.point_equation`, `DirectedSource.total_emission` |
| 6 | how a change propagates, and the field far away | K; A2 for the renamings of the lines, for what a second system tells apart of two words to one end | five displacements with `v_i · v_j = δ_ij - 1/5`, on two sheets of positions; the coherent inverse `d†(1 - zU)⁻¹d = (1 - zD)(1 - 2zD + z²)⁻¹`; at long wavelength `ω² = ε² \|p\|²/5`; at zero frequency the field of a unit flux is `1/(4πr)` far away | `Propagation.overlap_sq`, `Propagation.uvec_dot`, `Propagation.sheets_disjoint`, `Propagation.wavepole`, `DirectedSource.two_readings`, `Propagation.dispersion`, `LongWavelength.long_wavelength`, `Source.passage_gauss`, `FarField.staticField_far`, `StaticKernel.static_kernel` |

**The turn that keeps its own record.**

| | unknown | equation | solution | theorems |
|---|---|---|---|---|
| 7 | the phase of a mark that both systems carry | A2 for the change in which both systems carry the mark; scope 2 | six states are odd under the exchange; the phase is the imaginary unit or its negative; phases on the turns leave a root of full size only if they are one common phase | `Markings.finrank_antisymmSub`, `Markings.phase_of_marking`, `Frames.bothCarry_A2_iff`, `Frames.frame_solution`, `CommonPhase.common_phase` |
| 8 | the marks of a turn: the sets of lines that its record can carry | A2 for the renamings of the five lines that fix its line out and its line in | the sets that hold none or all of the three other lines, eight of them, generated by three; of no line, of two and of three lines there is one, and of one line the one that holds the line out; in the frame of `d` marked lines the pairing squares to `-(-1)^{d(d-1)/2}`: equal labels for two and three lines, the other answer for one, the one label for none | `TurnMarks.isMark_iff`, `TurnMarks.mark_of_card`, `TurnMarks.mark_with_line_out`, `TurnMarks.marks_generated`, `TurnMarksBridge.turnMarking_unique`, `EndpointWeights.thetaD_sq`, `EndpointWeights.agree` |
| 9 | the reference of a source, and the turns that it keeps | A2 for the exchanges of the walk that keep the record of the source; E | the reference is two orbits of the exchanges, six arrivals; eliminating the 24 turns that start in it leaves the first returns on the 296 kept turns, with unit sums; counted on the kept turns a whole return has the length 320; sixty of the kept turns leave along the line out and fifty-nine along each other line | `Reference.walkChanges_A2`, `Reference.reference_eq`, `KeptTurns.traced_eq_firstReturn`, `KeptTurns.unit_sums_from_kernel`, `KeptTurns.count_whole_turns`, `FourWeights.kept_eq`, `FourWeights.M_eq`, `FourWeights.along_line_out`, `FourWeights.along_other` |
| 10 | the first returns to the outcome of equal answers | K, E on the five arrivals at that outcome | the loops through that outcome are entries of one inverse, and their sums are four rational functions; the mean length of a first return is sixteen | `ClosedLoops.loops_unsigned`, `ClosedLoops.loops_signed`, `ClosedLoops.loops_ne`, `ClosedLoops.wound`, `Problem.System.F_hasDerivAt_one`, `FourWeights.meanLength_eq`, `FourWeights.hasSum_meanLength` |

**The weights.**

| | unknown | equation | solution | theorems |
|---|---|---|---|---|
| 11 | what two ends read back when their common answer carries a phase | scope 3: the two ends give one answer of two, and an update uses the phase once | what is read back is `W†(1 - E + c_A c_B E) W`; its change from zero phase is `(c - 1) W_B† E W_A`; the update is fixed by its readings at zero phase and at the half turn | `CommonAnswer.readBack_two_ends`, `CommonAnswer.increment`, `CommonAnswer.half_turn`, `CommonAnswer.affine_unique` |
| 12 | the labels of an end | A2 for the renamings of the five lines; A2 for the change 'a second system, or the system itself as it was earlier': the reading on the walk is the reading at the endpoint | the ten joint outcomes with two lines, and no other set, with both readings `9/250`; labels registered separately at the two ends multiply; the phase of the junction at an end is the half turn; `(5, 10)` and `(3, 8)` are the only numbers of lines and labels, with `1/72` on three lines | `LabelSet.kept_iff_union`, `LabelSet.labels_unique`, `LabelSet.endReading_twoLine`, `SeparateLabels.two_records`, `DetectionRecords.detection_on_records`, `detectorChange_A2_iff_phases`, `EndpointWeights.junction_phases`, `EndpointWeights.joint_solution`, `SeparateLabels.matching_pairs` |
| 13 | the share of a mark: how much of a return on the kept turns carries its marked visits | scope 2: a reading on a set of lines that a frame does not tell apart is unchanged exactly when their oriented volume is fixed; K, D on the first returns of the kept turns: the leading pole of the closed walks with one visit of each marked type | a mark leaves unchanged all the kept turns for three lines, the sixty along the marked line for two, none for one line or for none; the pole has the order of the number of the types, and its leading coefficient is the product over the types of the number of the turns of the type over the number of the kept turns; the types are none with no line, the unchanged turns where there are any, and otherwise the turn of each of the two ends: the shares `1`, `1/M²`, `M_h/M`, `1` | `EndpointWeights.fixesReading_iff_fixesVolume`, `EndpointWeights.leaves_R3`, `EndpointWeights.leaves_R2`, `EndpointWeights.leaves_R1`, `EndpointWeights.leaves_R0`, `EndpointWeights.card_unchangedTurns`, `MarkingGenerators.marking_generators`, `RootMotions.simpleRoot_kept`, `Shares.tendsto_loopsOne`, `Shares.tendsto_loopsTwo`, `Shares.share_is_pole`, `Shares.share_values`, `Shares.whole_chain_share`, `FourWeights.share_values` |
| 14 | how often an accepted record recurs | D: a mark carried once by every return moves the root by one over the mean length; K, E: the source and its own history, `x = 1 + δ x`; scope 3: with no mark, the transfer of the three other lines around a loop | the rate `9/4000`; the placements `0, 1, 2, 3, 19` of the marks; the weight of one recurrence is a ratio of two motions of the unit root, `δ = ν H/(1 + 296 + 𝒩)`, the history being what the turn registers on one cycle of itself, and the factor of the recurrences is `(1 - δ)⁻¹`; with no mark, `Υ = 295/296` | `FourWeights.rate_eq_pole_shift`, `FourWeights.rate_eq`, `FourWeights.placements_eq`, `FourWeights.lastPlacement_iff`, `FourWeights.closed_equation`, `FourWeights.history_eq_registered`, `FourWeights.delta_eq`, `FourWeights.upsilon_eq`, `SourceCycle.motion_of_registered`, `SourceCycle.recurrence_is_ratio`, `Recurrence.overlap_eq_det` |
| 15 | the four weights | the one weight equation at the four marks: the share of the mark on the kept turns, the factor of the recurrences, the square of what stays or passes at the junction, the accepted pairs of labels; D: the weight is the motion of the unit root under the phase of the record and the coefficient of the response of any reading to the source that the marked record makes | four values, each enclosed, with `137.035999177079 < 1/π₂ < 137.035999177080` | `FourWeights.weight`, `FourWeights.weight_entries`, `FourWeights.weight_values`, `FourWeights.weight_enclosures`, `RootMotions.same_share`, `RegisteredStrengths.weightTwo_registered`, `OneDenominator.marked_source`, `OneDenominator.source_is_response`, `MarkedOpenResponse.marked_open_response`, `LawOnSpace.coefficient_is_strength` |

**The return.**

| | unknown | equation | solution | theorems |
|---|---|---|---|---|
| 16 | the phase of a whole return in units of the phase of its closing turn | scope 4; K on the returns to the reference turn; D | the root moves by the mean reading over the mean length, and against the phase of the reference turn the length cancels: the ratio of two motions of one root | `Reading.exists_root_of_returns`, `Reading.root_slope_walk`, `CommonPhase.root_slope_ratio` |
| 17 | what a return reads | A2 for the earlier record in the place of the detector; K, E on the three other lines; the junction of row 4 | the count of a kept turn is `6`, and `7` along the line out, `1836` over a return; the closed loops of the three other lines sum to `ln(5/2)`, with the share `1/6` of one label; a label weighs `5/38` of what passes; all five lines lead back, and the three other lines reach the far end | `EarlierRecord.detections_eq_turnCount`, `RestRatio.count_values`, `RestRatio.count_eq_pair`, `RestRatio.meanCount_eq`, `RestRatio.loops_eq`, `RestRatio.hasSum_loops`, `RestRatio.labelShare_eq`, `RestRatio.labelWeight_eq`, `RestRatio.direct_eq`, `RestRatio.toFarEnd_eq` |
| 18 | the level of the turn coupled to its own field, and the ratio of the rest energies | K with the equation of the field of row 5: the eigenvalue of the coupled pair | one negative root `s*`; `R = 1836 + (1/6) ln(5/2) + s*`, `1836.152673412073 < R < 1836.152673412075`, the mean reading of a first return | `RestRatio.response_eq`, `RestRatio.levelEq_coupled`, `RestRatio.levelEq_unique`, `RestRatio.restRatio_values`, `RestRatio.restRatio_enclosure`, `RestRatio.restRatio_mean`, `ThreeOperations.three_operations` |
| 19 | where the same number is read again | E, D | the detections emitted at the sixteen outcomes over a return total the rest energy; the same number is the rate of the phase, the inertia and the strength of the stress; the pole between two ends at a momentum has the residue of the two mean readings | `Motion.emission_eq`, `Reading.sum_emitted`, `RootMotions.emission_total`, `Motion.tendsto_rest_frequency_ratio`, `Motion.tendsto_curvature_ratio`, `Motion.tendsto_renewal_residue`, `PoleAtMomentum.residue_limit_readings`, `ChargedMode.charged_mode` |

**The laws between two ends.**

| | unknown | equation | solution | theorems |
|---|---|---|---|---|
| 20 | two systems in motion | the five shared observables of row 2; scope 3 for the weak contact | the common probability `(1 - v_A · v_B)/8` and the factor `χ`; two stresses contract to `2χ² - 1`; the sign `-Re(k_A k_B)`; the sums over spins of the weak contact | `Motion.planeProb_states`, `Motion.lorentz_factor`, `Motion.cyclic_contraction`, `ExchangeSign.exchange_sign`, `ContactSums.spinSum_contactK`, `ContactSums.spinSum_contactKL`, `ContactSums.spinSum_massless_leg` |
| 21 | what joins two ends at long wavelength | D, E at a wave vector | the product of the totals of the two ends times the pole; an elimination keeps the total of a source; the coefficient of the pole between a registered source and any reading is the weight | `ResponseBetweenEnds.response_between_ends`, `Kernel.reduced_source_total`, `RootMotions.turn_ends_total`, `LawOnSpace.turns_tendsto`, `LawOnSpace.kept_tendsto`, `LawOnSpace.coefficient_is_strength`, `LawOnSpace.coefficient_registered` |
| 22 | the field as the response of two ends written in the variables of the source | rows 20, 21 | at one wave vector the equations of the potential and of the perturbation of the metric; the response is linear in each source, and the two contractions are the only ones on superposed sources | `FieldVariable.completing_square`, `FieldVariable.stationary_iff_field_equation`, `OneWaveVector.field_equation`, `OneWaveVector.linearized_equation`, `SuperposedSources.current_contraction_unique`, `SuperposedSources.stress_contraction_unique` |
| 23 | three lines, and a third meeting | rows 12, 13; scope 3; E | `1/72` and its root; the response `C₃(U) = (\|Tr U\|² - 1)/576` to a rotation; a third meeting that rotates a label at one index changes the block of the inverse between the two ends by the two responses through that index | `Recurrence.colourContraction_eq`, `Transport.C3_eq`, `ThirdMeeting.insertion`, `ThirdMeeting.variation`, `ThirdMeeting.change_of_names`, `ThirdMeeting.third_source_response` |

That the unit, the junction and the mark hold one unit is seen in their solutions: the step, the solved
succession of two steps and the mark that both systems carry are each the difference of the two outcomes of
one test, an operation of square one, and the test of the two ends is such a pair of outcomes
(`OneUnit.one_unit`, `OneUnit.sharedObservable_sq_one_iff`, `OneUnit.step_is_unit`).

### 5. The line in one statement, and the controls

From the pair to the numbers the line is one statement, `FromAxiomsToFacts.from_axioms_to_facts`. Its two
hypotheses say what is described. The first is the equation of row 2: the probability of the description of a
pure pair, with any number of amplitudes, is a function of the record without the names of its two systems, in
exactly one way (`FromAxiomsToFacts.OneProbabilityForThePair`). The second is the first clause of the scope: the
pair admits the smallest shared test. Its conclusion: four amplitudes, a frame of five shared observables and a
direction that no renaming of the five lines changes; the entry of the matrix of the turns is what passes at
the junction over all that does not stay; the marks of a turn; the labels of an end; the four weights and the
ratio of the rest energies, enclosed. Every object of the conclusion is defined on the figure. The same line
with the earlier definitions is `FromTwoAssumptions.from_two_assumptions`.

**Controls.**

| | what is stated | theorems |
|---|---|---|
| a | which update of a phase is meant belongs to the scope: the update on the whole common answer and the update without the four turns through the reference line agree at zero phase and differ at the half turn (`60/296` against `56/296`); the reading of the closed loops used once and used twice agree at zero phase and return with `4/9` and with `1` | `CommonAnswer.updates_differ`, `CommonAnswer.shares`, `ReadingControl.readX_twoExcursions`, `ReadingControl.two_updates` |
| b | five is the only number of lines for which the two ends and the path agree; `(5, 10)` and `(3, 8)` are the only numbers of lines and labels | `Problem.Family.first_forces_five`, `Problem.Family.P11c_all_six_iff`, `EndpointWeights.selection_first`, `EndpointWeights.selection_second`, `EndpointWeights.joint_solution` |
| c | on two lines the junction has a second solution; a kept turn and a whole word kept with their late ends only do overlap; without the unit sums an elimination does not keep them | `Step.unchangedOn_two_lines`, `EarlyEnd.late_end_overlap`, `Kernel.reduced_row_sum_needs_unit` |
| d | with the count one on all the 320 turns, or on the 296 kept turns alone, in the place of what the source registers, the ratio is `νH/320` or `νH/296`, and neither is `δ`; with unit row sums alone a weight moves the root by its share in the stationary vector, and at a root that is not simple two root functions move at different rates | `SourceCycle.ratio_controls`, `SourceCycle.weighted_rate_needs` |

### 6. What is beyond the line

Every row above is a theorem. The line ends at a wave vector: the coefficient of the pole between a registered
source and any reading is the strength at every wave vector of long wavelength (row 21), and the kernel of
the unit flux on the positions has the far field `1/(4πr)` (row 6). Two rows of `STATUS.md` are open, both
beyond the line: the kernel of the static law against test functions that are not radial, and the equations
of the four responses as equations of fields of the position (they are theorems at one wave vector and for
operators). The table of all kinds of matter is not yet taken up.

The chapters follow, folder by folder; they are the lemmas of this line. A chapter that neither a row nor a chapter of the line uses lies
in the folder `Beside`: another form of a statement of the line, a control, or an extension. A system of
equations in intermediate quantities that are chosen for a computation (`JointSystem`: sixty-eight
unknowns, seventy-five equations, exactly one solution) is among them; it is not a part of the line.

## The chapters, folder by folder

A chapter is one Lean file of `lean/ClosedDescription`; the folders are the parts of the line. The last
column names the rows of the line (part 4 above; `a` to `d` are the controls of part 5) that cite a
statement of the chapter. A chapter with no row holds computations that the chapters of its folder use,
or, in `Beside`, stands beside the line.

### `Assumptions`: the domain, and one fact has one probability

| chapter | what it states | rows |
|---|---|---|
| `Assumptions` | What exists of a kind is its elements up to indistinguishability (A1); complete descriptions differ by exactly one change of names, and equivalent closed descriptions have tables of equal rank. | 1 |
| `TwoAssumptions` | A1 makes the elements of every kind up to indistinguishability a domain; A2 is one constraint on a family of changes of the detector, which then act on the domain. | — |
| `ExchangeOfParts` | What no outcome probability depends on can be rearranged; parts indistinguishable alone can be exchanged everywhere (the second assumption in general), which has content and holds for lines and systems. | — |
| `ClosedDomain` | The exchange of the roles of system and detector has the symmetry of the table as constraint; under it the measurements are elements, and for the pair it is reciprocity. | 2, 3, 9 |
| `TwoSorts` | Every quantity is either of the domain, unmoved by every rearrangement of indistinguishable elements, or of the description, moved by one, never both; names are independent of the domain. | — |
| `Constraints` | For the state of the pair, the junction and its phase, the second assumption for one named change is one constraint whose solution the constructed pair and step attain. | 12 |
| `OneProbability` | Every change of names keeps a probability exactly when the probability is a function of the record without the names, in exactly one way; the two rules A1 and A2 are the quotient and this equation, and a pair is given that does not solve it. | 2 |

### `Unit`: the pair and its unit

| chapter | what it states | rows |
|---|---|---|
| `Pairing` | A pure pair of systems with n amplitudes is a closed description; A1 and A2 make it reciprocal, so its matrix of coefficients is symmetric or antisymmetric. | 2 |
| `SharedMeasurement` | A reciprocal pair with the smallest shared measurement has four amplitudes, the uniform state 1/4 for each system and antisymmetric coefficients; its pairing squares to minus one. | 2 |
| `SmallestUnit` | A table of elements registered by elements closes when its two roles agree; the smallest unit is selected in the domain, and the selection gives the four amplitudes. | — |
| `Observables` | The shared observables of a pairing of four amplitudes form a real space of five dimensions, spanned by five anticommuting observables of square one whose product is ±1. | 2 |
| `Uniqueness` | Every two solutions of the pair, reciprocal with the smallest shared measurement, differ by one change of matched bases and have equivalent descriptions: the pair is determined up to names. | — |
| `TwoDescriptions` | Five anticommuting shared observables of square one satisfy the relations of the five letters, so the description by amplitudes is the description by words in other names, with rank sixteen. | 2 |
| `Paths` | The pair is described by signed paths of the five lines, with results read off their words and no matrix; this description is equivalent to the description by matrices. | — |
| `SharedRecords` | Described only by what its two systems register in common, the pair gives one table for every frame, satisfies A2, and its steps give the walk on sixteen joint outcomes. | — |
| `EarlierRecord` | With a system and its own past record as the pair, the count of a turn is a sum of signed means of records, 6 + [s = h]. | 3, 17 |
| `Comparison` | Beyond constants, the one observable of the pair kept by every change of frame and by the exchange of roles is the sum of the five shared tests. | — |
| `OneUnit` | A test's two outcomes differ by a self-adjoint operator of square one, and conversely; the step, the junction, the marking and the test of two ends have this form. | — |

### `Turns`: the junction and the matrix of the turns

| chapter | what it states | rows |
|---|---|---|
| `Step` | The step is both systems applying the observable that no renaming of three or five lines changes; its junction is the reflection (2/m) 𝐉 − 1 on the lines. | 4, c |
| `Histories` | Histories of applied lines are the sixteen joint outcomes, generated by five steps of one kind; the constraints solve the amplitude of step after step, with phase π. | 4 |
| `WalkNumbers` | Every definition containing a number of the walk (1/4, the junction moduli, 296, 16, 295/296, 48 and 9) equals its body with the constructed quantity in that number's place. | — |
| `TurnWalk` | The 320 turns and their matrix: given a change of line every other line has the same probability; unit sums, constant fixed vectors, every turn once in the mean between two occurrences of a turn, a simple unit root. | 4 |
| `TurnWalkBridge` | The turns and the matrix of the turns of `TurnWalk` are the turns and the matrix of the earlier chapters. | — |

### `Equations`: the three equations for one finite matrix

| chapter | what it states | rows |
|---|---|---|
| `Kernel` | The kernel 1 − zT of a finite matrix of transfers gives the closed and the sourced equation; eliminating part of the indices leaves one less the first returns. | 21, c |
| `OneDenominator` | At a simple root of det(1 − zT) the residue of the inverse of the kernel and the motion of the root under a mark have one denominator, and the source of a marked step is the first-order change of the closed branch. | 15 |

### `Field`: the field of a source, and propagation

| chapter | what it states | rows |
|---|---|---|
| `Source` | A change of line is a source: eliminating the directed passages leaves one equation on the points, `(L - s) φ = b`, read reciprocally by a second source. | 5, 6 |
| `DirectedSource` | For an emission given on the directed lines, with or without a transport, the field at the points solves one point equation, and its total equals what is emitted. | 5, 6 |
| `Propagation` | A word of lines as a second system reads it: the alternating count, positions on two sheets in four dimensions, a body-centred cubic transverse lattice, and the propagation pole. | 6 |
| `LongWavelength` | On a plane wave over the two sheets, the larger root of the walk's quadratic is its eigenvalue, and the pole tends to `1/(μ² + \|p\|²)` at long wavelength. | 6 |
| `StaticKernel` | Radially, the kernel `e^{-μr}/(4πr)` inverts `μ² - ∇²` with a point source, has the transform `1/(μ² + k²)`, and is the only bounded solution with unit flux. | 6 |
| `TransverseSymbol` | The symbol D of two transverse steps lies in `[0, 1]`, vanishes on each domain of the angles only at zero, and is `(4/5) \|θ\|²` there to fourth order. | — |
| `GaussianKernel` | The comparison kernel `e^{-κ\|θ\|²}/(κ\|θ\|²)` on three angles is integrable, its transform is an integral of Gaussians, and `\|y\|` times the transform tends to `2π²/κ`. | — |
| `FarFieldIntegral` | For any function D with the properties of the symbol, y_j times the difference between the integral of `cos(y·θ)/D` over the domain and the comparison transform tends to zero. | — |
| `StaticField` | The static field of a unit source on the transverse graph, the sum over the paths, is an integral of `cos(y·θ)/D` over the angles and solves the static equation. | — |
| `FarField` | Unconditionally, the static field of a unit source on the transverse graph has `\|y\| K → 1/(4π)` on both sheets and is the only decaying solution with that source. | 6 |

### `Ends`: what two ends register

| chapter | what it states | rows |
|---|---|---|
| `Markings` | A marking of the six odd states that changes an overlap once and restores it twice has the phase `±i`; in a marking of rank d a step weighs `c^{-d}/4`. | 7 |
| `Frames` | Two systems of one kind differ by a frame; read through the overlap of marginals, a marking exists, both systems carry it, and its phase is `±i`. | 7 |
| `CommonPhase` | A count is a phase: a weight moves the root by its sum over the arrivals, every step carries one common phase, and on returns the length cancels. | 7, 16 |
| `CommonAnswer` | Two ends giving one binary answer read back `Wᴴ(1-E+cE)W`; its change from zero phase is `(c-1)W_BᴴEW_A`, and an affine update is fixed at zero phase and the half turn. | 11, a |
| `EndpointWeights` | For each of the four markings of a turn, the two ends of a return register the weight `π_d=s_d·Tr[Π_d(T_d⊗T_d)]·c_d`, every piece derived from the walk of the sixteen outcomes. | 8 |
| `MarkingGenerators` | The generators of the four markings written on the two lines of a turn are the generators derived from the markings, read in the names of the lines. | 13 |
| `EndpointWeights/Chain` | The first-return chain on the 296 kept turns has unit row and column sums and constant fixed vectors, so a set of M′ kept turns has the share M′/296. | — |
| `EndpointWeights/Colour` | On the three lines the two ends carry unresolved octets; their contraction is `k=1/√72`, and the six marks against the stop give mark over stop `k²`. | — |
| `EndpointWeights/Frames` | By the criterion on the generators of the four markings, the transitions left unchanged are all 296 kept ones for three lines, the 60 along h for two, none otherwise. | 13 |
| `EndpointWeights/Junction` | A permutation-invariant unitary junction returns with `\|m-1+e^{iδ}\|²/m²`; matched to the walk both junction phases are π, and `(5,10)` and `(3,8)` are the only numbers of lines and labels. | 12, b |
| `EndpointWeights/Labels` | Each end records one of n alike labels; the effects of equal and unequal labels are forced, `Π₊=Σ_p\|pp⟩⟨pp\|`, with traces `a²/n` and `a²(1-1/n)` on uniform ends. | — |
| `EndpointWeights/Pairing` | In the frame of d marked lines the participant pairing squares to `-(-1)^{d(d-1)/2}`: a repeated ray is impossible for `d=0,1` and possible for `d=2,3`. | 8 |
| `EndpointWeights/Walk` | From the layer of two-line outcomes each arrival is reached with 1/50; crossing-free first returns have probability 1/13, crossed ones cancel in sign, and the mark per stop is 1/72. | — |
| `OrientedVolume` | A generator keeps the reading on a set of lines that a frame does not tell apart exactly when its exponential fixes the oriented volume of the set. | 13 |
| `Reference` | The reference of a turn is two orbits of the exchanges of the walk, six arrivals; 296 turns start outside it, 60 along its line, and the counts make 1836. | 9 |
| `Detection` | A share kept by the exchanges is 1/320 per transition; the walk has a simple pole with residue −J/320, and the motion of its zero is the share. | — |
| `DetectionRecords` | A weight on the records of a detection kept by the exchanges and by the renamings of each end is uniform, so each frame's event has the registered weight. | 12 |
| `SeparateLabels` | Labels obtained separately at the two ends by anticommuting tests have weights that multiply on every joint state, and two records of one walk match the ends at `a²=9/25`. | 12 |
| `TwoDetectors` | The detection of a transition by the other system or by its own record has one probability, whose solution gives the registered weights, the four strengths and the rest energy. | — |
| `EndStates` | At an end only the label is read; the state that every renaming of the labels keeps is the uniform end, at two lines the walk's law of destinations. | — |
| `RegisteredStrengths` | The weight that the two ends of a return register in each marking is the strength of the corresponding law: `π_d=g_d` for d ≤ 2 and `π₃=g₃²`. | 15 |
| `KeptTurns` | Eliminating the 24 reference turns from the 320 leaves the first return on the 296 kept turns; a kept turn has no cross term with a closed word. | 9 |

### `Source`: what a turn can mark

| chapter | what it states | rows |
|---|---|---|
| `TurnMarks` | A mark of a turn is a set of lines that every renaming fixing its line out and its line in carries onto itself: eight sets, generated by three, one each of no line, two and three lines, and at one line the line out. | 8 |
| `TurnMarksBridge` | The four markings written in `Markings` are marks of the turn, each the only one of its number of lines (at one line, the one that holds the line out). | 8 |

### `History`: a source and its own history

| chapter | what it states | rows |
|---|---|---|
| `ReturnTables` | With a fixed first line the walk lumps onto eleven classes by one matrix, whose class vectors obey a recurrence of order seven; two symmetries carry the signed words. | — |
| `RepeatedReturns` | A first return traversed again is a path exactly when its last line differs from its first; the traversals sum in closed form, and 1/g₂ is enclosed. | — |
| `Recurrence` | On the walk of the sixteen joint outcomes and on the pair, each piece of the four strengths is derived, and each strength is the one form at these pieces. | 14, 23 |
| `PathReturns` | The first returns of the walk are read off the results of signed paths; F and Φ are sums over paths of probabilities, with results, or quarter traces. | — |
| `TraversedWord` | A first return made j times has the j-th powers of its signed word and amplitude, and probability (4/5)(1/4)^(jl) as a path; the repeated returns are a sum of records. | — |
| `OneShift` | A cycle of the history with norm D that carries a mark with probability p moves its root at the rate p/D; three rates of the library are its cases. | — |
| `EarlyEnd` | A kept turn starts away from the outcome of equal answers and a whole closed word starts at it, so their cross term vanishes for every continuation vanishing at zero. | c |
| `ClosedLoops` | The closed loops through one pattern are one entry of the inverse of one less a matrix on 150 states, which gives four sums, the windings and the history length. | 10 |
| `SourceCycle` | The weight of one recurrence is the ratio of two motions of the unit root of the matrix of the 320 turns: under the mark of a detection, and under what the source registers on one cycle of its turn. | 14, d |
| `MarkNumbers` | Each definition that holds the marks, their spans, the divisor 4, the counts 10 and 3 or the 296 of the history equals itself with the deriving quantity there. | — |
| `Strengths` | Two sources at rest have four strengths of one form in what is found, what stays or passes, two alike and the history; the pieces are defined, the values enclosed. | — |

### `Weights`: the labels of an end and the one weight equation

| chapter | what it states | rows |
|---|---|---|
| `LabelSet` | The labels of an end are the one set of joint outcomes that every renaming of the lines keeps and on which the reading on the walk is the reading at the endpoint: the ten outcomes with two lines, both readings 9/250. | 12 |
| `Shares` | The share of a mark is the leading pole of the closed walks of the first returns on the kept turns with one visit of each marked type: the product over the types of the number of the turns of the type over the number of the kept turns. | 13 |
| `FourWeights` | The four weights are the values of one weight equation whose factors are each defined on the one figure, no definition holding a number of the result; they are the four strengths, enclosed. | 9, 10, 13, 14, 15 |

### `Strength`: the strength as the motion of a root and as the coefficient of a response

| chapter | what it states | rows |
|---|---|---|
| `RootMotions` | The unit root of the 320 turns and of the 296 kept turns is simple; a phase on a set moves it at the share of the set. | 13, 15, 19, 21 |
| `MarkedOpenResponse` | For a chain with unit sums and simple unit eigenvalue, one marked step between two resolvents gives a double pole whose coefficient is the fraction of marked states. | 15 |
| `RegisteredResponse` | On the records of a detection the marked response between two ends has a double pole whose coefficient is the registered weight at the share of the marked transitions. | — |
| `ResponseBetweenEnds` | At long wavelength the response between two ends on the two sheets tends to the product of their sums over 160 times the pole `1/(μ²+\|p\|²)`. | 21 |
| `LawOnSpace` | At a wave vector, with the reference of a source eliminated, the coefficient of the pole between a registered source and any reading on the turns is the strength. | 15, 21 |

### `Laws`: the laws between two ends

| chapter | what it states | rows |
|---|---|---|
| `Motion` | Systems in motion: the Lorentz factor from three probabilities, energy and momentum, the line charges, the emission, and one number as rest energy, inertia and source strength. | 19, 20 |
| `ExchangeSign` | Ends whose marked parts carry phases k_A and k_B multiply the pair amplitude by `k_A k_B`, so a bilinear coupling gives their mutual term the sign `-Re(k_A k_B)`. | 20 |
| `ContactSums` | Two systems in motion, before and after the contact of the turn plane, have the spin sums `(b_i b_f + a_i a_f)/2` and, for its left-chiral part, `b_i b_f`. | 20 |
| `EndNumbers` | Every number in the definitions of the ends of a return and of the pieces of the strengths equals, at every solution, the constructed quantity that derives it. | — |
| `Transport` | A transport along the five lines of the sixteen joint outcomes: its table, what it carries around the forty squares, frame-independent determinants, conserved currents and the colour response. | — |
| `Transport/Bass` | On the eighty arcs, with any transport, `det(1 - uB) = (1 - u²)^{24n} det[(1 + 4u²) - uA]`; the squares have the coefficient `1/200` or `1/98`. | — |
| `Transport/Colour` | For mixings U of the three colour lines the octet response is `(\|Tr U\|² - 1)/576`: at most `1/72`, negative exactly when `\|Tr U\| < 1`. | 23 |
| `Transport/Currents` | With the transport, the field of a source has step currents that reverse with the step and add to `[φ_S, b_S]`; the two variations of the turn sum cancel. | — |
| `Transport/Loops` | Through third degree the real trace around a square is `-½ Tr X² - Tr(X Y)`; noncommuting transports add a cubic term, a single phase none. | — |
| `Transport/Squares` | The steps on the sixteen joint outcomes: forty squares, eighty pairs of opposite corners, and a real sign of each step whose product around every square is `-1`. | — |
| `Transport/Table` | With a transport the table of the lines squares to `5 + E`, and `Tr(E E)` is one sum over the squares: nonnegative for unitary, nonpositive for real transports. | — |
| `FieldVariable` | With the field as variable, the form `φ·Kφ/(2g)` and the work of the source are transforms of each other; the form is stationary exactly at the field equation. | 22 |
| `OneWaveVector` | At one wave vector, a conserved current and a conserved stress whose work has the pole `1/k²` have a potential and a perturbation that obey the field and linearized equations. | 22 |
| `SuperposedSources` | The response between two sources is linear in each; four-velocities and their squares span vectors and symmetric tensors, so sources in uniform motion fix both contractions on all superpositions. | 22 |
| `ThirdMeeting` | A third meeting that rotates a label at one index, or a third source on the sixteen, changes the block of the inverse between two ends, solved by one elimination. | 23 |

### `Return`: the complete return and the rest energy

| chapter | what it states | rows |
|---|---|---|
| `RestEnergy` | The rest energy of a complete return is `1836+(1/6)ln(5/2)+s*`, `s*` the one negative root of the level equation, enclosed to twelve decimal places. | — |
| `CompleteReturn` | On a complete return three records advance one phase: first returns by lines give 21/121, 25/121 and −1/95, the endpoint ln(5/2), and a label weighs −5/38. | — |
| `Reading` | On first-return words of probability `4^{-T}` every turn occurs once on average, and the reading `Y=N_e+X/6+Z₅-H_b(s*)Z₃₃` has the rest energy as its mean. | 16, 19 |
| `ReadingNumbers` | The numbers in the definitions of the reading and the charges (1/6, ln(5/2), 5/38, normalizations, weights, kernels, charges) equal the constructed quantities that derive them. | — |
| `RecurrencePhase` | The amplitude of a recurrence at a phase, the detections' characteristic function times the transmission at the origin times the level's phase, has the rest energy as its rate. | — |
| `ThreeOperations` | A return's amplitude at the level is its detections' characteristic function times one endpoint amplitude: the coupled turn's evolution on the level, then the transmission at the origin. | 18 |
| `ChargedMode` | The transition from the origin with the other end of the line of departure to the far end of the turn carries one unit of charge and of shared phase. | 19 |
| `PoleAtMomentum` | At a momentum the determinant of the kernel has one root near one, where the response between two ends has a residue tending to the two means' product over 320. | 19 |
| `ReadingControl` | One first return of eight turns reads 121/125 closed loops; the phase updates using that reading once or twice agree at zero phase and return with 4/9 against 1. | a |
| `RestRatio` | The ratio of the rest energies defined on the one figure: the mean count of a return, the share of one label times the closed loops of the three other lines, and the one negative level; it is the earlier ratio, enclosed. | 17, 18 |
| `RestRatioLemmas` | The resolvent of the Laplacian of the sixteen joint outcomes, the determinant and the traces of a matrix with one entry, and the far end of a turn, as `RestRatio` uses them. | — |

### `Beside`: chapters that no row of the line uses

| chapter | what it states | rows |
|---|---|---|
| `JointSystem` | Seventy-five equations in sixty-eight unknowns of two systems at rest, with coefficients of the library, have exactly one solution, carrying the four strengths; seven equations follow from the others. | — |
| `MarkingsWalk` | A marking gives phases to the turns whose character is a power of the determinant; both orientations occur, the marginal expands in fifteen signs, and a step maps joint outcomes. | — |
| `HistoryRealization` | The entry at the detecting end of the source's two roles depends only on the couplings' product; the held weights and the overlap are limits of powers of a root. | — |
| `HistoryGram` | Another form of the weight of one recurrence: the matrix of the detecting end and its history is the Gram matrix of detector and history on flags, and their squared cosine is δ. | — |
| `TransportTurns` | For a unitary transport the turns sum to 2(25 − A²), squares beyond second degree have bounded remainders, and the signed colour response has second and third derivatives at rest. | — |
| `Invariants` | Of joint records of three unrecorded lines, every mixing keeps nothing unless p − q is a multiple of three, else δ, ε or δδ; doublets and occupations are counted. | — |
| `Grades` | Seen from one joint outcome the sixteen fall into three grades, 1 + 10 + 5; one signed first return acts on each, and two specified ratios are enclosed. | — |
| `PointResponse` | The response of a turn on the sixteen points is solved and located; one closed word of 320 lines holds every turn once, with 1836 detections between occurrences. | — |
| `ClosedShapes` | On every closed shape of the sixteen points the walk has stationary frequencies; the mean comparison count is 1836 on the whole, the only shape with repeated departure 1/4. | — |
| `ReturnInMotion` | The complete return in the place of a turn, stepped with a displacement, has phase slope R; its rest frequency and inertia against the turn tend to R. | — |
| `TwoSources` | A source of finite support has the far field of its total weight, a zero total gives none of order 1/r, and two point sources have cross energy Q₁Q₂/(4πr). | — |
| `PathsAndField` | Non-backtracking paths weighted 1/5 then z/4 give the field of the source equation; at z = 1 they sum to three times the static field, less 4/5 at the source. | — |
| `FinerRecord` | On the pair's joint vectors two modes span the plane of a turn; the states of its two senses carry helicities and give the chiral parts of the contact. | — |
| `Curvature` | For covariant derivatives as matrices the curvature [D_μ, D_ν] is antisymmetric, cyclic and covariant; the stationary action gives E = cJ, and the source is covariantly conserved. | — |
| `CarriedFrame` | With the line of the turn and three lines of space, four matrices obey the relations of four dimensions; ten generators, their brackets, traces and a carried probability follow. | — |

Beside the folders stand two files: `FromAxiomsToFacts`, the line in one statement, and `FromTwoAssumptions`,
the same line with the definitions of the earlier chapters.

## The two sorts

The two rules divide everything that a description contains into two sorts, and there is no third. What
belongs to the DOMAIN is what some outcome probability depends on: a quantity with one value on elements
that no outcome probability tells apart (`Kind.IsPhysical`), which is a function of what exists in exactly
one way (`Kind.isPhysical_iff_factors`). What belongs to the DESCRIPTION is a name: it can be changed with
every outcome probability unchanged, by a rearrangement of indistinguishable elements
(`Kind.IsRearrangement`). A quantity is of the domain exactly when no rearrangement moves it
(`Kind.isPhysical_iff_forall_isRearrangement`); every quantity is of the domain or is moved by one, never
both (`Kind.two_sorts`); a name takes each of its values on every element up to indistinguishability
(`Kind.IsName`, `Kind.isName_iff_forall_physical`); a quantity that mixes the two is a pair of variables, one
of each sort (`Kind.pullback_indistinguishable_iff_fst`). A variable enters the library through one of
these two channels, or it is chosen in the scope.

## The form of a chapter

A chapter is one Lean file. It begins with its card, in the form of a step of the derivation:

- **thing**: what is studied: a clause of the scope, or what the steps before it have constructed;
- **unknown**: what is solved for;
- **uses**: the two rules as they apply to the thing, and the statements of other chapters that it
  uses, by name;
- **gives**: the solution: that it exists, that it is determined up to names, its numbers.

A chapter in the form of a solution has three lines for every quantity: the unknown, the equation, the
solution. Its definitions are built on the figure, and a number appears only as the value in a theorem
(`TurnMarks`, `LabelSet`, `Shares`, `FourWeights`, `RestRatio`).

A new chapter is made for a row of the line, in the folder of its part. When a statement of the line gets a
better form, the row cites the new statement and the older form moves to `Beside`. The names of the
statements that the line cites do not change. Every statement has a row in `STATUS.md`, with one of six
states (scope, definition, theorem, stated, open, missing).
