# The frame of the library

Start here. This page is the whole structure in one arrangement, the line: first the line itself, step by
step, with the theorems of every step; then the chapters, folder by folder, each folder a part of the line;
then the sort of every variable, and the form of a chapter. `PROOF_MAP.md` is the picture of this page;
`STATUS.md` lists every statement, by the same folders.

## The line

The derivation has one unknown: what stands for the detector. A description returns the probability of an
outcome of a measurement on an element. What detects is described as what responds, a system in a state, so
that the measurements are themselves among the elements.

The line has four parts and no others: a scope, the two assumptions, three unknowns that are solved from them
(the smallest unit, the junction, the marking), and three equations for one finite matrix. Everything after
that is one of the three equations on a matrix of the library. Nothing in the line is followed in time: the
sixteen joint outcomes, the eighty arrivals of a line at an outcome and the three hundred and twenty turns (a
line in and a line out at an outcome) are there at once (`Problem.Graph.P5a`, `RestEnergy.card_turn`), every
turn with the same share (`Recurrence.stationary_turns`), and the matrix that joins them is solved as a whole.
A sum over a number of steps, where one appears, is a way of computing an inverse (`Kernel.series`).

### 1. The scope

The scope says of what the two assumptions are asked. It is chosen, not derived; it is the only part of the
line that is chosen.

| | what is studied | where it stands |
|---|---|---|
| 1 | a pair of systems in a pure state whose exchange keeps what the two have in common; a test with two outcomes that has a definite common answer on every pure state, both answers possible, no answer divisible | `PairState.SmallestSharedMeasurement`, `PairState.SelectsSmallestUnit` |
| 2 | a meeting keeps its line in and its line out; a marking carries the shortest phase of which one use changes an overlap and two uses restore every overlap; lines that are not told apart are compared by the oriented return of the whole set; the detector is a second system, or the system across its own record | the hypotheses of `Markings.phase_of_marking`; `EndpointWeights.fixesReading_iff_fixesVolume`; `detectorChange_A2_iff` |
| 3 | what two ends read back with one unit: equal labels where a system can find itself again, the other answer of the same test where it cannot, the one label where there is one; the labels on one turn and the transfers across turns are kept separately; of a source that does not keep its line in, the sum over its lines in; with no marking, the transfer of the whole set of lines around a loop; of a registered return, one whole period of its phase and the next return to the same outcome; of a third meeting that leaves a rotation, its response to the two ends; against the weak current, spins not resolved and one leg without mass | `EndpointWeights.registeredWeight`, `EndpointWeights.agree`, `TwoDetectors.same_two_lines`, `SeparateLabels.ten_labels`, `Source.source_equation`, `DetectionRecords.frame_zero_records`, `SourceCycle.registered`, `MarkNumbers.markN_eq_frameRanks_meanSteps`, `ThirdMeeting.insertion`, `ContactSums.spinSum_massless_leg` |
| 4 | a charged whole with one of its own turns as reference, and three readings on that one loop: the signs of its two ends, the closed loops of the three other lines, the directed return | `RestEnergy.restEnergyRatio`, `Reading.readY` |

### 2. The two assumptions

A1 is the domain: two elements of a description are one exactly when no outcome probability tells them apart
(`Kind.A1`, `Kind.domain_A1`). A2 is the constraint on the domain: a change of the detector to another system
of the same kind acts on the elements and on the measurements, and keeps every outcome probability
(`Kind.Changes.A2`). What lies outside the domain is a name and can be changed freely (`Kind.two_sorts`).

### 3. The three unknowns that are solved

Each is solved from the two assumptions; no parameter is left free.

| what is solved | the constraint | the solution |
|---|---|---|
| the unit: the least answer on which the two systems agree, and the number of amplitudes | the system in the place of its detector, which is the reciprocity (`PairState.rolesChange_A2_iff_reciprocal`) | four amplitudes, and the pairing squares to minus one (`PairState.four_amplitudes_of_A2_selection`); an answer is the projector on the plane of a state and its partner (`PairState.indivisible_iff`); five shared observables of square one that anticommute (`exists_frame`) |
| the junction: the amplitude with which a line follows a line, on three or more lines | no renaming of the lines changes the observable of the junction (`Step.unchangedOn_iff`; on two lines there is a second solution, `Step.unchangedOn_two_lines`) | the reflection: two over the number of lines to each line, less one on the line itself (`Step.junction_eq`); the same phase follows a second time from the equality of the two kinds of detector (`detectorChange_A2_iff_phases`) |
| the marking: the phase that both systems carry on the marked states | the marking is found, and used by both systems it is not told apart from no marking (`Frames.marking_exists_iff`, `Frames.bothCarry_A2_iff`) | the phase is the imaginary unit or its negative (`Frames.frame_solution`) |

That the three hold one unit is seen in their solutions: the step, the solved succession of two steps and the
marking that both systems carry are each the difference of the two outcomes of one test, an operation of square
one, and the test of the two ends is such a pair of outcomes (`OneUnit.one_unit`,
`OneUnit.sharedObservable_sq_one_iff`, `OneUnit.step_is_unit`).

### 4. The three equations

They are equations for one matrix of transfers on a finite set, with a count. They are theorems for any finite
matrix.

| | the equation | theorems |
|---|---|---|
| K | THE KERNEL `K(z) = 1 - z T`. A vector that the kernel sends to zero is a whole loop that returns to itself; a vector that the kernel sends to a source is the response to that source. | `Kernel.sourced` (an invertible kernel: one response to every source), `Kernel.closed` (a loop that returns to itself exists exactly where the determinant vanishes), `Kernel.series` (the sum over the numbers of steps is the inverse, where it converges), `Kernel.det_kernel_trace` (the determinant is the exponential of minus the closed loops, a loop of `m` steps with the divisor `m`) |
| E | ELIMINATION. When a part of the set is eliminated, what is left on the kept part is one less the first returns to the kept part; the kept block of the inverse of the kernel is the inverse of that; the determinant factorizes. At the count one, unit sums of rows and of columns pass to the first returns, a source keeps its total, and a whole return counted on the kept part has the length of the whole set. | `Kernel.schur`, `Kernel.inv_kept`, `Kernel.det_kernel`, `Kernel.reduced_source`, `Kernel.reduced_row_sum`, `Kernel.reduced_col_sum`, `Kernel.reduced_source_total`, `Kernel.count_whole` |
| D | ONE DENOMINATOR. At a simple root of the kernel, with its right and its left vector, the residue of the inverse and the motion of the root under a mark have the same denominator, the derivative of the kernel in the count taken between the two vectors. The response to the source that a marked step makes of the right vector, over the response to the right vector itself, tends to the mark taken between the two vectors, whatever reads it; where the rows and the columns of the matrix add up to one the right vector is the uniform one, the unit source. | `OneDenominator.tendsto_residue`, `OneDenominator.root_of_family`, `OneDenominator.one_denominator`, `OneDenominator.sourced_ratio`, `OneDenominator.phase_mark` |

### 5. The line, step by step

Every step is a theorem. The column 'from' names what the step follows from: an assumption with the change
for which it is used, a clause of the scope, one of the three equations, or the steps before it. Where a step
names K, E or D it is that equation on a matrix of the library. For the turns this is stated with the general
theorems (`KeptTurns`, `RootMotions`, `LawOnSpace`); the chapters written before the general theorems prove their case
directly.

**The pair and its unit.**

| | what is stated | from | theorems |
|---|---|---|---|
| 1 | records compose on what the first assumption identifies: a recorded sequence can be replaced by one that no record tells apart from it; two descriptions that reproduce each other have tables of the same rank | A1 | `Description.segments_append`, `Description.rank_eq_of_equivalent` |
| 2 | the answers of the common test are projectors which the pairing carries into their conjugates; the common marginal is `1/n` | A2 for the exchange of the two systems | `PairState.reciprocal_of_A2`, `PairState.transpose_eq_or_neg`, `PairState.shared_iff` |
| 3 | the pairing squares to minus one, `n = 4`; the answer of a state is the plane of the state and its partner, with the probability one half | scope 1; step 2 | `PairState.four_amplitudes`, `PairState.pairing_pairing`, `PairState.indivisible_iff`, `PairState.four_amplitudes_of_selects` |
| 4 | the record left at the other end, by a second system or by the system itself as it was earlier, has the same effect | A2 for the exchange of the roles | `Kind.closedTable_of_rolesChange`, `PairState.isClosedTable_iff`, `EarlierRecord.prob_readings` |
| 5 | the difference of the two answers squares to a multiple of one; there are five such observables that anticommute, and no sixth | step 3 | `answer_difference`, `IsSharedObservable.sq`, `IsSharedObservable.anticomm`, `finrank_sharedObservables`, `exists_frame` |
| 6 | sixteen joint outcomes, five lines at each; a line carries an outcome to the outcome with the four other answers changed, with a sign | step 5 | `Problem.Pair.P4b_eigen`, `Problem.Pair.P4c_phases`, `IsFrame.words`, `Problem.Graph.P5a` |

**The junction and the matrix of the turns.**

| | what is stated | from | theorems |
|---|---|---|---|
| 7 | on `m ≥ 3` lines the amplitude with which a line follows a line is the reflection: `2/m` to each line, less one on the line itself; `1/(m - 1)` to each other line of what does not stay | A2 for the renamings of the lines | `Step.unchangedOn_iff`, `Step.junction_eq`, `Histories.level_solution` |
| 8 | the matrix of the turns has the entry `1/4` to each of the four other lines; its rows and columns add up to one and its fixed vectors are constant: every arrival `1/80`, every turn `1/320` | steps 6, 7 | `WalkNumbers.turnWalk_eq_prob`, `Problem.Graph.P7a_row_column_sums`, `Problem.Fixed.P7d_fixed_vectors`, `Recurrence.stationary_arcs`, `Recurrence.stationary_turns` |

**The field of a source, and propagation.**

| | what is stated | from | theorems |
|---|---|---|---|
| 9 | eliminating the directed passages leaves the equation of the points, `(L - s) φ = b` with `L = 5 - A` and `s = 5 - 4/z - z`; a second source reads the field of the first as the first reads the field of the second | E | `Source.passage_unique`, `Source.source_equation`, `RestEnergy.resolvent_source`, `Source.reading_reciprocal` |
| 10 | for a source that keeps its outgoing direction the source at the points depends on the direction and its total does not: `(-s) Σ φ = Σ q`, the unit of flux; the same with a transport on every line | E | `DirectedSource.point_equation`, `DirectedSource.direction_matters`, `DirectedSource.total_emission`, `DirectedSource.transported_point_equation`, `DirectedSource.transported_unique` |
| 11 | what the second system tells apart of two words to one end; the five displacements have `v_i · v_j = δ_ij - 1/5`; two sheets of positions | A2 for the renamings of the lines | `Propagation.overlap_sq`, `Propagation.gram_alpha_beta`, `Propagation.sheets_disjoint`, `Propagation.uvec_dot` |
| 12 | the coherent inverse is a sum over the numbers of steps for `\|z\| < 1`: `d†(1 - zU)⁻¹d = (1 - zD)(1 - 2zD + z²)⁻¹`; the operator of the points in the count of the registered changes and in the coherent count is one operator, `4/z + z = (5/2)(ξ + 1/ξ)` | K; step 9 | `Propagation.wavepole_C`, `Propagation.wavepole`, `DirectedSource.two_readings` |
| 13 | at long wavelength `ω² = ε² \|p\|²/5` with its bound: the pole in the frequency and in the wave vector | step 12 | `Propagation.dispersion`, `Propagation.dispersion_transverse`, `LongWavelength.long_wavelength` |
| 14 | at zero frequency the field of a unit flux is `1/(4πr)` far away | steps 9, 10 | `Source.passage_gauss`, `FarField.staticField_far`, `StaticKernel.static_kernel` |

**What two ends register.**

| | what is stated | from | theorems |
|---|---|---|---|
| 15 | labels registered separately at the two ends multiply, and a share of the turns multiplies them | scope 3; step 8 | `SeparateLabels.two_records`, `SeparateLabels.ten_labels`, `DetectionRecords.detection_on_records` |
| 16 | the phase of a common answer: what is read back is `W†(1 - E + c_A c_B E) W`; its change from zero phase is `(c - 1) W_B† E W_A`; an update that uses the phase once is fixed by its readings at zero phase and at the half turn | scope 3 | `CommonAnswer.readBack_two_ends`, `CommonAnswer.increment`, `CommonAnswer.half_turn`, `CommonAnswer.affine_unique` |
| 17 | six states are odd under the exchange; the phase of a marking has `c² = -1` | scope 2; A2 for the change in which both systems carry the marking | `Markings.finrank_antisymmSub`, `Markings.overlap_vecA`, `Markings.phase_of_marking`, `Frames.frame_solution` |
| 18 | four markings; in the frame of `d` marked lines the pairing squares to `-(-1)^{d(d-1)/2}`: equal labels for two and three lines, the other answer for one, the one label for none; `1`, `90/100`, `10/100`, `8/64` | step 17; scope 3 | `Markings.turnMarking`, `EndpointWeights.thetaD_sq`, `EndpointWeights.agree`, `EndpointWeights.trace_plus_uniform`, `EndpointWeights.trace_minus_uniform`, `DetectionRecords.meeting_counts` |
| 19 | a reading on a set of lines is unchanged exactly when their oriented volume is fixed; which turns a marking leaves unchanged: all the kept ones for three lines, the sixty along the marked line for two, none for one line or for none; the generators of the four markings written on the two lines of a turn are the generators derived from the markings, read in the names of the lines | scope 2; step 17 | `EndpointWeights.fixesReading_iff_fixesVolume`, `EndpointWeights.leaves_R3`, `EndpointWeights.leaves_R2`, `EndpointWeights.leaves_R1`, `EndpointWeights.leaves_R0`, `EndpointWeights.card_unchangedTurns`, `MarkingGenerators.marking_generators` |
| 20 | phases on the turns leave a root of full size only if they are one common phase; the signature `(4, 2)` | K | `CommonPhase.common_phase`, `Markings.pairSign_closed`, `Markings.signature_hk` |
| 21 | a source has six arrivals of its reference; eliminating the 24 turns from them leaves the first returns on 296 turns, with unit sums; counted on the 296 a whole return has the length 320; of the 296, sixty leave along the marked line | A2 (the reference is two orbits of the exchanges); E | `Reference.reference_eq`, `KeptTurns.traced_eq_firstReturn`, `KeptTurns.unit_sums_from_kernel`, `KeptTurns.count_whole_turns`, `KeptTurns.card_along`, `EndpointWeights.share_counts` |
| 22 | the return probability of the junction over the labels, `9/250` and `1/72`; the phase of the junction is the half turn | A2 for the change 'a second system, or the system itself as it was earlier' | `detectorChange_A2_iff_phases`, `EndpointWeights.retProb_formula`, `EndpointWeights.junction_phases`, `SeparateLabels.matching_pairs` |

**A source and its own history.**

| | what is stated | from | theorems |
|---|---|---|---|
| 23 | the loops through the outcome of equal answers are entries of one inverse; their sums are four rational functions | K, E | `ClosedLoops.loops_unsigned`, `ClosedLoops.loops_signed`, `ClosedLoops.loops_ne`, `ClosedLoops.wound` |
| 24 | a mark carried once by every return moves the root at the rate one over the mean length, sixteen; the five marks `0, 1, 2, 3, 19`; the overlap is a determinant on three lines | D | `Problem.System.F_hasDerivAt_one`, `Recurrence.pole_shift`, `MarkNumbers.markN_eq_solution`, `Recurrence.overlap_eq_det`, `Recurrence.hasSum_stepNorm` |
| 25 | the weight of one recurrence is the ratio of two motions of the unit root of the matrix of the 320 turns: under the mark `νH` of a successful detection on one turn the root moves by `νH/320`; under what the source registers on one cycle of its turn it moves by `(1 + 296 + 𝒩)/320`: one on each of the 296 kept turns, each of which occurs once in the mean between two occurrences of the source turn, and `1 + 𝒩` on the source turn itself, which is not a kept turn: the loops that leave along its line of departure, with their windings; the 320 and every common factor of the two weights cancel, `δ = νH/(1 + 296 + 𝒩)`, and `x = π + δ x` has the one solution `π/(1 - δ)` | scope 3; D; steps 21, 23, 24 | `SourceCycle.weighted_rate`, `SourceCycle.motion_of_detection`, `SourceCycle.cycle_of_source`, `SourceCycle.isSourceTurn_not_retained`, `SourceCycle.hasSum_windingTermFrom`, `SourceCycle.motion_of_registered`, `SourceCycle.recurrence_is_ratio`, `SourceCycle.ratio_common_factor`, `SourceCycle.closed_equation` |
| 26 | with no marking, the transfer of the three lines around a loop; the ratio `295/296` of the shares of one line on the kept turns and on all the turns | scope 3; step 21 | `Recurrence.upsilon`, `Recurrence.exp_meanLogTransmission` |
| 27 | the four strengths, each enclosed; `137.035999177079 < 1/g₂ < 137.035999177080` | steps 15 to 26 | `Recurrence.strengths_one_form`, `Strengths.strengthZero_enclosure`, `Strengths.strengthOne_enclosure`, `Strengths.strengthTwo_enclosure`, `Strengths.strengthThree_enclosure` |

**The strength as the motion of a root and as the coefficient of a response.**

| | what is stated | from | theorems |
|---|---|---|---|
| 28 | the unit root of the matrix of the 320 turns and of the 296 kept turns is simple; a phase on the sixty moves it by `60/320` on the whole and by `60/296` on the kept turns, a phase on all the kept turns by `296/320` and by `1`; at the coefficient `(9/250) x` the motion of the sixty is the registered weight of two marked lines, which at the factor of the recurrences is the strength | D; steps 21, 22, 25 | `RootMotions.simpleRoot_whole`, `RootMotions.simpleRoot_kept`, `RootMotions.motion_whole_values`, `RootMotions.motion_kept_values`, `RootMotions.same_share`, `RootMotions.motion_registered`, `RegisteredStrengths.weightTwo_registered` |
| 29 | the response of any reading to the source that the marked step makes of the stationary state, over its response to the unit source, tends to the strength; between two ends on the records the coefficient of the pole is the registered weight | D | `RootMotions.sourced_kept`, `MarkedOpenResponse.marked_open_response`, `RegisteredResponse.registered_limit_two` |
| 30 | an elimination keeps the total of a source; a source of total zero, as the two ends of a turn, has a field of total zero | E | `Kernel.reduced_source_total`, `RootMotions.turn_source_total`, `RootMotions.turn_ends_total` |
| 31 | at long wavelength what joins two ends is the product of their totals times the pole, on the arrivals and on the turns of the two sheets of positions; with the turns of the reference of a source eliminated at the wave vector, the response of any reading to the source that a marked first return makes of the stationary state, over its response to the unit source, tends to the strength: the coefficient of the pole between a registered source and any reading is the strength | D, E; steps 13, 21, 29 | `ResponseBetweenEnds.response_between_ends`, `LawOnSpace.down_mul_up`, `LawOnSpace.inv_push`, `LawOnSpace.turns_tendsto`, `LawOnSpace.kept_response`, `LawOnSpace.kept_tendsto`, `LawOnSpace.coefficient_is_strength`, `LawOnSpace.coefficient_registered` |

**The laws between two ends.**

| | what is stated | from | theorems |
|---|---|---|---|
| 32 | two systems in motion: the common probability `(1 - v_A · v_B)/8` and the factor `χ`; two stresses contract to `2χ² - 1`; the sign `-Re(k_A k_B)` | step 5 | `Motion.planeProb_states`, `Motion.lorentz_factor`, `Motion.cyclic_contraction`, `ExchangeSign.exchange_sign` |
| 33 | the sums over spins of the weak contact; with one leg without mass the contact of the plane gives one half of the sum of its left part | step 5; scope 3 | `ContactSums.spinSum_contactK`, `ContactSums.spinSum_contactKL`, `ContactSums.spinSum_massless_leg` |
| 34 | three lines: `1/72` and its root, `1/6 - 3P/2`, the response `C₃(U) = (\|Tr U\|² - 1)/576` to a rotation | steps 18, 22 | `EndNumbers.kOct_eq_solution`, `Recurrence.colourContraction_eq`, `Transport.C3_eq` |
| 35 | the field is the response of two ends written in the variables of the source: at one wave vector the equations of the potential and of the perturbation of the metric; the response is linear in each source, the unit directions of sources in motion span the four dimensions and their squares the symmetric tensors, so the two contractions are the only ones on superposed sources | steps 31, 32 | `FieldVariable.completing_square`, `FieldVariable.stationary_iff_field_equation`, `OneWaveVector.field_equation`, `OneWaveVector.linearized_equation`, `SuperposedSources.current_contraction_unique`, `SuperposedSources.stress_contraction_unique`, `SuperposedSources.response_is_potential`, `SuperposedSources.response_is_perturbation` |
| 36 | a third meeting that rotates a label at one index changes the block of the inverse between the two ends by the two responses through that index; the change of the read-back; a third source between two meetings | scope 3; E | `ThirdMeeting.insertion`, `ThirdMeeting.variation`, `ThirdMeeting.change_of_names`, `ThirdMeeting.third_source_values`, `ThirdMeeting.third_source_response` |

**The rest energy.**

| | what is stated | from | theorems |
|---|---|---|---|
| 37 | on the returns to the reference turn the root moves by the mean reading over the mean length; against the phase of the reference turn the length cancels: the rest energy is the ratio of two motions of one root | scope 4; D | `Reading.exists_root_of_returns`, `Reading.root_slope_walk`, `CommonPhase.root_slope_ratio` |
| 38 | the count of a turn, `6` and one more along the line of departure, on every turn that starts outside the reference; over the first returns to the reference turn the mean count is `1836` | steps 4, 21 | `EarlierRecord.turnCount_nil`, `EarlierRecord.detections_eq_turnCount`, `RestEnergy.mean_detections`, `Reading.mean_detections_return` |
| 39 | the closed loops of the three other lines sum to `ln(5/2)`, with the share `1/6` of the reference; the divisor `m` of a loop of `m` steps counts its starting points | K, E | `CompleteReturn.transmissionLog_eq_closed_returns`, `ReadingNumbers.share_sets_eq`, `RecurrencePhase.transmissionLog_eq_atOrigin` |
| 40 | the directed return: a label weighs `-5/38` in units of what passes; the level is the one negative root of the equation of the turn coupled to its field | E | `CompleteReturn.label_weight`, `CompleteReturn.levelEquation_eq`, `CompleteReturn.coupled_eigen_iff`, `RestEnergy.level_unique` |
| 41 | the rest energy `R = 1836 + (1/6) ln(5/2) + s*`, enclosed: `1836.152673412073 < R < 1836.152673412075` | steps 37 to 40 | `Reading.mean_readY`, `ThreeOperations.three_operations`, `RestEnergy.restEnergyRatio_enclosure` |
| 42 | the detections emitted at the sixteen outcomes over a return are `0`, `100` and fourteen times `124`; with the phase of the closing turn at the origin the emission of a complete return totals the rest energy | step 30 | `Motion.emission_eq`, `Reading.sum_emitted`, `RootMotions.emission_total` |
| 43 | the same number as the rate of the phase, as the inertia and as the strength of the stress; the pole between two ends at a momentum has the residue of the two mean readings | D | `Motion.tendsto_rest_frequency_ratio`, `Motion.tendsto_curvature_ratio`, `Motion.tendsto_renewal_residue`, `PoleAtMomentum.residue_limit_readings`, `ChargedMode.charged_mode` |

**Controls.**

| | what is stated | theorems |
|---|---|---|
| a | which update of a phase is meant belongs to the scope: the update on the whole common answer and the update without the four turns through the reference line agree at zero phase and differ at the half turn (`60/296` against `56/296`); the reading of the closed loops used once and used twice agree at zero phase and return with `4/9` and with `1` | `CommonAnswer.updates_differ`, `CommonAnswer.shares`, `ReadingControl.readX_twoExcursions`, `ReadingControl.two_updates` |
| b | five is the only number of lines for which the two ends and the path agree; `(5, 10)` and `(3, 8)` are the only numbers of lines and labels | `Problem.Family.first_forces_five`, `Problem.Family.P11c_all_six_iff`, `EndpointWeights.selection_first`, `EndpointWeights.selection_second`, `EndpointWeights.joint_solution` |
| c | on two lines the junction has a second solution; a kept turn and a whole word kept with their late ends only do overlap; without the unit sums an elimination does not keep them | `Step.unchangedOn_two_lines`, `EarlyEnd.late_end_overlap`, `Kernel.reduced_row_sum_needs_unit` |
| d | with the count one on all the 320 turns, or on the 296 kept turns alone, in the place of what the source registers, the ratio is `νH/320` or `νH/296`, and neither is `δ`; with unit row sums alone a weight moves the root by its share in the stationary vector, and at a root that is not simple two root functions move at different rates | `SourceCycle.ratio_controls`, `SourceCycle.weighted_rate_needs` |

From the two assumptions to the two numbers the line is one statement
(`FromTwoAssumptions.from_two_assumptions`).

### 6. What is beyond the line

Every step above is a theorem. The line ends at a wave vector: the coefficient of the pole between a registered
source and any reading is the strength at every wave vector of long wavelength (step 31), and the kernel of
the unit flux on the positions has the far field `1/(4πr)` (step 14). Two rows of `STATUS.md` are open, both
beyond the line: the kernel of the static law against test functions that are not radial, and the equations
of the four responses as equations of fields of the position (they are theorems at one wave vector and for
operators). The table of all kinds of matter is not yet taken up.

The chapters follow, folder by folder; they are the lemmas of this line. A chapter that no step uses lies
in the folder `Beside`: another form of a statement of the line, a control, or an extension. A system of
equations in intermediate quantities that are chosen for a computation (`JointSystem`: sixty-eight
unknowns, seventy-five equations, exactly one solution) is among them; it is not a part of the line.

## The chapters, folder by folder

A chapter is one Lean file of `lean/ClosedDescription`; the folders are the parts of the line. The last
column names the steps of the line (part 5 above; `a` to `d` are the controls) that cite a statement of
the chapter. A chapter with no step supports the chapters of its folder, or, in `Beside`, stands beside
the line.

### `Assumptions`: the two assumptions and their domain

| chapter | what it states | steps |
|---|---|---|
| `Assumptions` | What exists of a kind is its elements up to indistinguishability (A1); complete descriptions differ by exactly one change of names, and equivalent closed descriptions have tables of equal rank. | 1 |
| `TwoAssumptions` | A1 makes the elements of every kind up to indistinguishability a domain; A2 is one constraint on a family of changes of the detector, which then act on the domain. | — |
| `ExchangeOfParts` | What no outcome probability depends on can be rearranged; parts indistinguishable alone can be exchanged everywhere (the second assumption in general), which has content and holds for lines and systems. | — |
| `ClosedDomain` | The exchange of the roles of system and detector has the symmetry of the table as constraint; under it the measurements are elements, and for the pair it is reciprocity. | 4 |
| `TwoSorts` | Every quantity is either of the domain, unmoved by every rearrangement of indistinguishable elements, or of the description, moved by one, never both; names are independent of the domain. | — |
| `Constraints` | For the state of the pair, the junction and its phase, the second assumption for one named change is one constraint whose solution the constructed pair and step attain. | 22 |

### `Unit`: the pair and its unit

| chapter | what it states | steps |
|---|---|---|
| `Pairing` | A pure pair of systems with n amplitudes is a closed description; A1 and A2 make it reciprocal, so its matrix of coefficients is symmetric or antisymmetric. | 2 |
| `SharedMeasurement` | A reciprocal pair with the smallest shared measurement has four amplitudes, the uniform state 1/4 for each system and antisymmetric coefficients; its pairing squares to minus one. | 2, 3 |
| `SmallestUnit` | A table of elements registered by elements closes when its two roles agree; the smallest unit is selected in the domain, and the selection gives the four amplitudes. | 3 |
| `Observables` | The shared observables of a pairing of four amplitudes form a real space of five dimensions, spanned by five anticommuting observables of square one whose product is ±1. | 5 |
| `Uniqueness` | Every two solutions of the pair, reciprocal with the smallest shared measurement, differ by one change of matched bases and have equivalent descriptions: the pair is determined up to names. | — |
| `TwoDescriptions` | Five anticommuting shared observables of square one satisfy the relations of the five letters, so the description by amplitudes is the description by words in other names, with rank sixteen. | 6 |
| `Paths` | The pair is described by signed paths of the five lines, with results read off their words and no matrix; this description is equivalent to the description by matrices. | — |
| `SharedRecords` | Described only by what its two systems register in common, the pair gives one table for every frame, satisfies A2, and its steps give the walk on sixteen joint outcomes. | — |
| `EarlierRecord` | With a system and its own past record as the pair, the count of a turn is a sum of signed means of records, 6 + [s = h]. | 4, 38 |
| `Comparison` | Beyond constants, the one observable of the pair kept by every change of frame and by the exchange of roles is the sum of the five shared tests. | — |
| `OneUnit` | A test's two outcomes differ by a self-adjoint operator of square one, and conversely; the step, the junction, the marking and the test of two ends have this form. | — |

### `Turns`: the junction and the matrix of the turns

| chapter | what it states | steps |
|---|---|---|
| `Step` | The step is both systems applying the observable that no renaming of three or five lines changes; its junction is the reflection (2/m) 𝐉 − 1 on the lines. | 7, c |
| `Histories` | Histories of applied lines are the sixteen joint outcomes, generated by five steps of one kind; the constraints solve the amplitude of step after step, with phase π. | 7 |
| `WalkNumbers` | Every definition containing a number of the walk (1/4, the junction moduli, 296, 16, 295/296, 48 and 9) equals its body with the constructed quantity in that number's place. | 8 |

### `Equations`: the three equations for one finite matrix

| chapter | what it states | steps |
|---|---|---|
| `Kernel` | The kernel 1 − zT of a finite matrix of transfers gives the closed and the sourced equation; eliminating part of the indices leaves one less the first returns. | 30, c |
| `OneDenominator` | At a simple root of det(1 − zT) the residue of the inverse of the kernel and the motion of the root under a mark have one denominator. | — |

### `Field`: the field of a source, and propagation

| chapter | what it states | steps |
|---|---|---|
| `Source` | A change of line is a source: eliminating the directed passages leaves one equation on the points, `(L - s) φ = b`, read reciprocally by a second source. | 9, 14 |
| `DirectedSource` | For an emission given on the directed lines, with or without a transport, the field at the points solves one point equation, and its total equals what is emitted. | 10, 12 |
| `Propagation` | A word of lines as a second system reads it: the alternating count, positions on two sheets in four dimensions, a body-centred cubic transverse lattice, and the propagation pole. | 11, 12, 13 |
| `LongWavelength` | On a plane wave over the two sheets, the larger root of the walk's quadratic is its eigenvalue, and the pole tends to `1/(μ² + \|p\|²)` at long wavelength. | 13 |
| `StaticKernel` | Radially, the kernel `e^{-μr}/(4πr)` inverts `μ² - ∇²` with a point source, has the transform `1/(μ² + k²)`, and is the only bounded solution with unit flux. | 14 |
| `TransverseSymbol` | The symbol D of two transverse steps lies in `[0, 1]`, vanishes on each domain of the angles only at zero, and is `(4/5) \|θ\|²` there to fourth order. | — |
| `GaussianKernel` | The comparison kernel `e^{-κ\|θ\|²}/(κ\|θ\|²)` on three angles is integrable, its transform is an integral of Gaussians, and `\|y\|` times the transform tends to `2π²/κ`. | — |
| `FarFieldIntegral` | For any function D with the properties of the symbol, y_j times the difference between the integral of `cos(y·θ)/D` over the domain and the comparison transform tends to zero. | — |
| `StaticField` | The static field of a unit source on the transverse graph, the sum over the paths, is an integral of `cos(y·θ)/D` over the angles and solves the static equation. | — |
| `FarField` | Unconditionally, the static field of a unit source on the transverse graph has `\|y\| K → 1/(4π)` on both sheets and is the only decaying solution with that source. | 14 |

### `Ends`: what two ends register

| chapter | what it states | steps |
|---|---|---|
| `Markings` | A marking of the six odd states that changes an overlap once and restores it twice has the phase `±i`; in a marking of rank d a step weighs `c^{-d}/4`. | 17, 18, 20 |
| `Frames` | Two systems of one kind differ by a frame; read through the overlap of marginals, a marking exists, both systems carry it, and its phase is `±i`. | 17 |
| `CommonPhase` | A count is a phase: a weight moves the root by its sum over the arrivals, every step carries one common phase, and on returns the length cancels. | 20, 37 |
| `CommonAnswer` | Two ends giving one binary answer read back `Wᴴ(1-E+cE)W`; its change from zero phase is `(c-1)W_BᴴEW_A`, and an affine update is fixed at zero phase and the half turn. | 16, a |
| `EndpointWeights` | For each of the four markings of a turn, the two ends of a return register the weight `π_d=s_d·Tr[Π_d(T_d⊗T_d)]·c_d`, every piece derived from the walk of the sixteen outcomes. | 18, 21 |
| `MarkingGenerators` | The generators of the four markings written on the two lines of a turn are the generators derived from the markings, read in the names of the lines. | 19 |
| `EndpointWeights/Chain` | The first-return chain on the 296 kept turns has unit row and column sums and constant fixed vectors, so a set of M′ kept turns has the share M′/296. | — |
| `EndpointWeights/Colour` | On the three lines the two ends carry unresolved octets; their contraction is `k=1/√72`, and the six marks against the stop give mark over stop `k²`. | — |
| `EndpointWeights/Frames` | By the criterion on the generators of the four markings, the transitions left unchanged are all 296 kept ones for three lines, the 60 along h for two, none otherwise. | 19 |
| `EndpointWeights/Junction` | A permutation-invariant unitary junction returns with `\|m-1+e^{iδ}\|²/m²`; matched to the walk both junction phases are π, and `(5,10)` and `(3,8)` are the only numbers of lines and labels. | 22, b |
| `EndpointWeights/Labels` | Each end records one of n alike labels; the effects of equal and unequal labels are forced, `Π₊=Σ_p\|pp⟩⟨pp\|`, with traces `a²/n` and `a²(1-1/n)` on uniform ends. | 18 |
| `EndpointWeights/Pairing` | In the frame of d marked lines the participant pairing squares to `-(-1)^{d(d-1)/2}`: a repeated ray is impossible for `d=0,1` and possible for `d=2,3`. | 18 |
| `EndpointWeights/Walk` | From the layer of two-line outcomes each arrival is reached with 1/50; crossing-free first returns have probability 1/13, crossed ones cancel in sign, and the mark per stop is 1/72. | — |
| `OrientedVolume` | A generator keeps the reading on a set of lines that a frame does not tell apart exactly when its exponential fixes the oriented volume of the set. | 19 |
| `Reference` | The reference of a turn is two orbits of the exchanges of the walk, six arrivals; 296 turns start outside it, 60 along its line, and the counts make 1836. | 21 |
| `Detection` | A share kept by the exchanges is 1/320 per transition; the walk has a simple pole with residue −J/320, and the motion of its zero is the share. | — |
| `DetectionRecords` | A weight on the records of a detection kept by the exchanges and by the renamings of each end is uniform, so each frame's event has the registered weight. | 15, 18 |
| `SeparateLabels` | Labels obtained separately at the two ends by anticommuting tests have weights that multiply on every joint state, and two records of one walk match the ends at `a²=9/25`. | 15, 22 |
| `TwoDetectors` | The detection of a transition by the other system or by its own record has one probability, whose solution gives the registered weights, the four strengths and the rest energy. | — |
| `EndStates` | At an end only the label is read; the state that every renaming of the labels keeps is the uniform end, at two lines the walk's law of destinations. | — |
| `RegisteredStrengths` | The weight that the two ends of a return register in each marking is the strength of the corresponding law: `π_d=g_d` for d ≤ 2 and `π₃=g₃²`. | 28 |
| `KeptTurns` | Eliminating the 24 reference turns from the 320 leaves the first return on the 296 kept turns; a kept turn has no cross term with a closed word. | 21 |

### `History`: a source and its own history

| chapter | what it states | steps |
|---|---|---|
| `ReturnTables` | With a fixed first line the walk lumps onto eleven classes by one matrix, whose class vectors obey a recurrence of order seven; two symmetries carry the signed words. | — |
| `RepeatedReturns` | A first return traversed again is a path exactly when its last line differs from its first; the traversals sum in closed form, and 1/g₂ is enclosed. | — |
| `Recurrence` | On the walk of the sixteen joint outcomes and on the pair, each piece of the four strengths is derived, and each strength is the one form at these pieces. | 8, 24, 26, 27, 34 |
| `PathReturns` | The first returns of the walk are read off the results of signed paths; F and Φ are sums over paths of probabilities, with results, or quarter traces. | — |
| `TraversedWord` | A first return made j times has the j-th powers of its signed word and amplitude, and probability (4/5)(1/4)^(jl) as a path; the repeated returns are a sum of records. | — |
| `OneShift` | A cycle of the history with norm D that carries a mark with probability p moves its root at the rate p/D; three rates of the library are its cases. | — |
| `EarlyEnd` | A kept turn starts away from the outcome of equal answers and a whole closed word starts at it, so their cross term vanishes for every continuation vanishing at zero. | c |
| `ClosedLoops` | The closed loops through one pattern are one entry of the inverse of one less a matrix on 150 states, which gives four sums, the windings and the history length. | 23 |
| `SourceCycle` | The weight of one recurrence is the ratio of two motions of the unit root of the matrix of the 320 turns: under the mark of a detection, and under what the source registers on one cycle of its turn. | 25, d |
| `MarkNumbers` | Each definition that holds the marks, their spans, the divisor 4, the counts 10 and 3 or the 296 of the history equals itself with the deriving quantity there. | 24 |
| `Strengths` | Two sources at rest have four strengths of one form in what is found, what stays or passes, two alike and the history; the pieces are defined, the values enclosed. | 27 |

### `Strength`: the strength as the motion of a root and as the coefficient of a response

| chapter | what it states | steps |
|---|---|---|
| `RootMotions` | The unit root of the 320 turns and of the 296 kept turns is simple; a phase on a set moves it at the share of the set. | 28, 29, 30, 42 |
| `MarkedOpenResponse` | For a chain with unit sums and simple unit eigenvalue, one marked step between two resolvents gives a double pole whose coefficient is the fraction of marked states. | 29 |
| `RegisteredResponse` | On the records of a detection the marked response between two ends has a double pole whose coefficient is the registered weight at the share of the marked transitions. | 29 |
| `ResponseBetweenEnds` | At long wavelength the response between two ends on the two sheets tends to the product of their sums over 160 times the pole `1/(μ²+\|p\|²)`. | 31 |
| `LawOnSpace` | At a wave vector, with the reference of a source eliminated, the coefficient of the pole between a registered source and any reading on the turns is the strength. | 31 |

### `Laws`: the laws between two ends

| chapter | what it states | steps |
|---|---|---|
| `Motion` | Systems in motion: the Lorentz factor from three probabilities, energy and momentum, the line charges, the emission, and one number as rest energy, inertia and source strength. | 32, 42, 43 |
| `ExchangeSign` | Ends whose marked parts carry phases k_A and k_B multiply the pair amplitude by `k_A k_B`, so a bilinear coupling gives their mutual term the sign `-Re(k_A k_B)`. | 32 |
| `ContactSums` | Two systems in motion, before and after the contact of the turn plane, have the spin sums `(b_i b_f + a_i a_f)/2` and, for its left-chiral part, `b_i b_f`. | 33 |
| `EndNumbers` | Every number in the definitions of the ends of a return and of the pieces of the strengths equals, at every solution, the constructed quantity that derives it. | 34 |
| `Transport` | A transport along the five lines of the sixteen joint outcomes: its table, what it carries around the forty squares, frame-independent determinants, conserved currents and the colour response. | — |
| `Transport/Bass` | On the eighty arcs, with any transport, `det(1 - uB) = (1 - u²)^{24n} det[(1 + 4u²) - uA]`; the squares have the coefficient `1/200` or `1/98`. | — |
| `Transport/Colour` | For mixings U of the three colour lines the octet response is `(\|Tr U\|² - 1)/576`: at most `1/72`, negative exactly when `\|Tr U\| < 1`. | 34 |
| `Transport/Currents` | With the transport, the field of a source has step currents that reverse with the step and add to `[φ_S, b_S]`; the two variations of the turn sum cancel. | — |
| `Transport/Loops` | Through third degree the real trace around a square is `-½ Tr X² - Tr(X Y)`; noncommuting transports add a cubic term, a single phase none. | — |
| `Transport/Squares` | The steps on the sixteen joint outcomes: forty squares, eighty pairs of opposite corners, and a real sign of each step whose product around every square is `-1`. | — |
| `Transport/Table` | With a transport the table of the lines squares to `5 + E`, and `Tr(E E)` is one sum over the squares: nonnegative for unitary, nonpositive for real transports. | — |
| `FieldVariable` | With the field as variable, the form `φ·Kφ/(2g)` and the work of the source are transforms of each other; the form is stationary exactly at the field equation. | 35 |
| `OneWaveVector` | At one wave vector, a conserved current and a conserved stress whose work has the pole `1/k²` have a potential and a perturbation that obey the field and linearized equations. | 35 |
| `SuperposedSources` | The response between two sources is linear in each; four-velocities and their squares span vectors and symmetric tensors, so sources in uniform motion fix both contractions on all superpositions. | 35 |
| `ThirdMeeting` | A third meeting that rotates a label at one index, or a third source on the sixteen, changes the block of the inverse between two ends, solved by one elimination. | 36 |

### `Return`: the complete return and the rest energy

| chapter | what it states | steps |
|---|---|---|
| `RestEnergy` | The rest energy of a complete return is `1836+(1/6)ln(5/2)+s*`, `s*` the one negative root of the level equation, enclosed to twelve decimal places. | 9, 38, 40, 41 |
| `CompleteReturn` | On a complete return three records advance one phase: first returns by lines give 21/121, 25/121 and −1/95, the endpoint ln(5/2), and a label weighs −5/38. | 39, 40 |
| `Reading` | On first-return words of probability `4^{-T}` every turn occurs once on average, and the reading `Y=N_e+X/6+Z₅-H_b(s*)Z₃₃` has the rest energy as its mean. | 37, 38, 41, 42 |
| `ReadingNumbers` | The numbers in the definitions of the reading and the charges (1/6, ln(5/2), 5/38, normalizations, weights, kernels, charges) equal the constructed quantities that derive them. | 39 |
| `RecurrencePhase` | The amplitude of a recurrence at a phase, the detections' characteristic function times the transmission at the origin times the level's phase, has the rest energy as its rate. | 39 |
| `ThreeOperations` | A return's amplitude at the level is its detections' characteristic function times one endpoint amplitude: the coupled turn's evolution on the level, then the transmission at the origin. | 41 |
| `ChargedMode` | The transition from the origin with the other end of the line of departure to the far end of the turn carries one unit of charge and of shared phase. | 43 |
| `PoleAtMomentum` | At a momentum the determinant of the kernel has one root near one, where the response between two ends has a residue tending to the two means' product over 320. | 43 |
| `ReadingControl` | One first return of eight turns reads 121/125 closed loops; the phase updates using that reading once or twice agree at zero phase and return with 4/9 against 1. | a |

### `Beside`: chapters that no step of the line uses

| chapter | what it states | steps |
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

Beside the folders stands one file, `FromTwoAssumptions`: the line in one statement, from the two
assumptions to the two numbers.

## The two sorts

The two assumptions divide everything that a description contains into two sorts, and there is no third.
What belongs to the DOMAIN is what some outcome probability depends on: a quantity with one value on elements
that no outcome probability tells apart (`Kind.IsPhysical`). What belongs to the DESCRIPTION is a name: it
can be changed with every outcome probability unchanged, by a rearrangement of indistinguishable elements
(`Kind.IsRearrangement`) or by an exchange of parts that are indistinguishable alone
(`Description.kindChanges`). A quantity is of the domain exactly when no rearrangement moves it
(`Kind.isPhysical_iff_forall_isRearrangement`); every quantity is of the domain or is moved by one, never
both (`Kind.two_sorts`); a name takes each of its values on every element up to indistinguishability
(`Kind.IsName`, `Kind.isName_iff_forall_physical`); a quantity that mixes the two is a pair of variables, one
of each sort (`Kind.pullback_indistinguishable_iff_fst`). The variables of the derivation, part by part:

| part | variable | sort | the theorem |
|---|---|---|---|
| the unit | the number of amplitudes of a system | domain | `PairState.four_amplitudes_of_A2_selection` |
| the unit | the square of the pairing | domain | `PairState.pairing_pairing` |
| the unit | which of the two systems is called the first | description | `PairState.swapChanges_A2_iff`, `sharedDescription_participants_two_sorts` |
| the unit | which of the two is the system and which its detector | description | `PairState.rolesChange_A2_iff_reciprocal` |
| the unit | the basis of the amplitudes, the frame of the pair | description | `PairState.frameChanges_A2`, `PairState.description_equivalent` |
| the unit | the number of shared observables | domain | `finrank_sharedObservables` |
| the unit | which five lines are taken, and their names | description | `sharedDescription_eq`, `prob_rename`, `sharedDescription_lines_two_sorts` |
| the unit | the number of joint outcomes | domain | `Problem.Graph.card_vertices` |
| the junction | which of the two systems makes a history | description | `Histories.first_second_indistinguishable` |
| the junction | the joint outcome on which a history ends | domain | `Histories.indistinguishable_iff_endpoint`, `Histories.domain_eq_outcomes` |
| the junction | the word of a history beyond its end | description | `Histories.indistinguishable_iff_endpoint` |
| the junction | the phase of the succession of two steps | domain | `detectorChange_A2_iff_phases` |
| the junction | the probability of each other line given a change | domain | `Step.nextLine_five`, `next_arrival`, `WalkNumbers.turnWalk_eq_prob` |
| the marking | the overall phase of a frame | description | `Frames.phase_isRearrangement` |
| the marking | a marking that is not found | description | `Frames.unfound_indistinguishable` |
| the marking | the square of the phase of a marking | domain | `Frames.frame_solution` |
| the marking | the sign of the phase | description | `Frames.sign_indistinguishable` |
| the marking | the marked part or its complement | description | `Frames.compl_indistinguishable` |
| the marking | the number `d` of a frame | domain | `Frames.frame_rank_iff`, `Frames.turnMarking_rank` |
| what is registered | the names of the states at an end | description | `EndStates.labelChanges_A2` |
| what is registered | the state of an end off its real diagonal; the sign of the state of a label | description | `EndStates.labels_indistinguishable_iff`, `EndStates.signFlip_isRearrangement` |
| what is registered | the state of an end that is not resolved | domain | `EndStates.existsUnique_fixed` |
| what is registered | the frame of both systems and the roles, when a system is compared with its detector | description | `Comparison.keptByFrames_iff`, `Comparison.kept_by_frames_and_roles` |
| what is registered | the count of a turn | domain | `Comparison.count_of_turn` |
| what is registered | which transition, among the 320 | description | `Detection.exists_exchange` |
| what is registered | the share of a set of transitions | domain | `Detection.kept_sum_share`, `TwoDetectors.found_in_records` |
| what is registered | which test of the two ends belongs to a frame | domain | `TwoDetectors.form_eq_zero_iff`, `TwoDetectors.weights_frameTest` |
| what is registered | the numbers of lines and of states at the two ends | domain | `EndpointWeights.joint_solution`, `TwoDetectors.weights_at_solution` |
| what is registered | the state of each of the two ends among its equivalent states, at each end by itself | description | `DetectionRecords.ends_const`, `DetectionRecords.ends_together_not_const` |
| what is registered | the probability of the event of a frame | domain | `DetectionRecords.frame_records`, `DetectionRecords.frame_one_records`, `DetectionRecords.frame_zero_records` |
| what is registered | the rate at which the root of the equation of a cycle moves under a weight on a mark | domain | `OneShift.shift_of_mark` |
| what is registered | which string of outcomes is the label of an end | description | `SeparateLabels.ends_const_met`, `SeparateLabels.n_labels_ends_const` |
| what is registered | the two couplings of the detecting end to its history, up to a rescaling of the history | description | `HistoryRealization.history_rescaling`, `HistoryRealization.symmetric_coordinate` |
| what is registered | the product of the two couplings | domain | `HistoryRealization.entry_of_product`, `HistoryRealization.entry_of_library` |
| what is registered | the weight of one recurrence: the ratio of the motions of one root under the mark of a detection and under what the source registers on one cycle of its turn; a common factor of the two weights does not enter | domain | `SourceCycle.recurrence_is_ratio`, `SourceCycle.ratio_common_factor` |
| what is registered | the phase that a completed turn gives to its operations | domain | `RecurrencePhase.hasDerivAt_amplitude`, `ThreeOperations.amplitude_eq_three_operations` |
| what is registered | the strength of each law; the rest energy | domain | `RegisteredStrengths.strengths_registered`, `Reading.mean_readY`, `FromTwoAssumptions.from_two_assumptions` |

## The form of a chapter

A chapter is one Lean file. It begins with its card, in the form of a step of the derivation:

- **thing**: what is studied: a clause of the scope, or what the steps before it have constructed;
- **unknown**: what is solved for;
- **uses**: the two assumptions as they apply to the thing, and the statements of other chapters that it
  uses, by name;
- **gives**: the solution: that it exists, that it is determined up to names, its numbers.

A new chapter is made for a step of the line, in the folder of its part. When a statement of the line gets a
better form, the step cites the new statement and the older form moves to `Beside` in the same change. The
names of the statements that the line cites do not change. Every statement has a row in `STATUS.md`, with
one of seven states (assumption, scope, definition, theorem, stated, open, missing).
