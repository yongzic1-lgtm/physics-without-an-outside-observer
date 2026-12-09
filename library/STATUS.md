# Status of every statement of the derivation

States: **assumption** (A1, A2), **scope** (the thing that a part of the derivation studies: chosen, not
derived), **definition** (a name), **theorem** (proved in Lean), **stated** (stated in Lean, proof in
progress), **open** (derived on paper, not yet stated in Lean: work of the library), **missing** (derived
nowhere). Only a missing row is something the derivation lacks. Lean names are relative to
`ClosedDescription` unless they begin with `Problem`.

The things studied, in the order of the derivation, each a scope: one system in its two roles; the
smallest question that can be put to it (the smallest unit); two systems; a change and the next, and all
changes together (the law); the system's own last steps (a frame); a system at rest; a source and its
detections; a source in its own history; two systems at rest; a complete return; a system in motion.

A statement is listed as a theorem when its module has been built with no error, no `sorry` and no axiom
beyond the three standard ones (`propext`, `Classical.choice`, `Quot.sound`). The whole library is built
so in ONE tree, in one piece: the modules of `Problem` and the fifteen modules of `ClosedDescription`
(`Assumptions`, `Pairing`, `SharedMeasurement`, `Observables`, `Uniqueness`, `TwoDescriptions`, `Paths`,
`RestEnergy`, `CommonPhase`, `Source`, `ReturnTables`, `RepeatedReturns`, `Strengths`, `CompleteReturn`,
`Motion`). Each of the 1159 declarations of the fifteen (912 theorems, 247 definitions and other
declarations) rests on the three standard axioms or on a part of them, by `#print axioms` of every one
(`audit/`). In the files of `Problem` no proof uses `sorry` or `native_decide` and no axiom is declared;
their finite facts are decided by the kernel.

## The complete derivation, Note by Note

The derivation written out on paper is the Supplementary Information of a manuscript in preparation:
seventeen Notes, which are not part of this folder. The table lays the library beside them, Note by Note. No
theorem of the library depends on them.

| Note | what it derives | in the library | state |
|---|---|---|---|
| 1 | reciprocal pair, common marginal, conditional amplitude | `Pairing`, `SharedMeasurement` | theorem |
| 2 | indivisible shared outcomes and the dimension | `SharedMeasurement` | theorem |
| 3 | five independent directions for shared binary measurements | `Observables` | theorem |
| 4 | the sixteen joint outcomes and their transitions | `Problem.Pair`, `Problem.Graph` | theorem |
| 5 | junction amplitudes and the stationary walk | `Problem.Unit`, `Problem.Tables`, `Problem.Fixed`, `Problem.Det80`, `Problem.Returns` | theorem |
| 6 | the finite source equation and the readings at two distinct turns | `RestEnergy` (the response of a source), `Source` | theorem |
| 7 | distinguishable displacements and the propagation pole | `Motion.one_step`, `Problem.Clifford` | theorem in part; the rest open |
| 8 | return probabilities and the rank of a phase shift | `Problem.Charges` (the phase of a marking), `CommonPhase.common_phase` | theorem in part; the rest open |
| 9 | equating the endpoint and path probabilities | — | open |
| 10 | recurrence, the four strengths and their source responses | `RepeatedReturns`, `Strengths` | theorem |
| 11 | first-return phase and the lowest energy of the charged source | `RestEnergy`, `CompleteReturn`, `CommonPhase` | theorem |
| 12 | inertial and gravitational mass, charge and weak contact | `Motion` | theorem in part (the emitted phase at the origin and the weak contact: open) |
| 13 | finite transport, its variation and ordered colour rotations | — | open |
| 14 | complete descriptions and the signed-word calculation | `Assumptions`, `Uniqueness`, `TwoDescriptions`, `Paths` | theorem |
| 15 | independent endpoint and walk tests of the five-line solution | `Problem.Family`, `Problem.Main` | theorem in part |
| 16 | simultaneous numerical solution and direct path sampling | programs, not Lean | — |
| 17 | receiving clock, source contractions and local curvature equations | `Motion` (the three limits) | theorem in part; the rest open |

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
| the two systems are indistinguishable as detectors iff their states alone agree | `PairState.detectors_indistinguishable_iff` | theorem |
| a reciprocal pair has a symmetric or an antisymmetric matrix of coefficients | `PairState.transpose_eq_or_neg` | theorem |
| shared answer; indivisible shared answer | `PairState.Shared`, `Indivisible` | definition |
| **the thing studied: the smallest unit.** A pair of systems in which every pure state has a binary shared test with both answers indivisible and one of them certain: the smallest question that can be put to a system. It is what is asked for; the unknowns are the pairing and the number of amplitudes that permit it | `PairState.SmallestSharedMeasurement` | scope |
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
| the first returns of the walk without reversal as sums over the paths of this description, with and without their results (the count of the law in the names of paths, and as a trace in the names of matrices) | — | open |
| the graph: 16 vertices, 40 edges, five at each, no triangle, two common neighbours, spectrum `5, 1¹⁰, (-3)⁵` | `Problem.Graph.P5a` | theorem |
| one generation: the charges of the sixteen joint outcomes | `Problem.Charges.P14d_multiplets`, `P14d_charges` | theorem |

## 4. A step and the walk

| statement | Lean | state |
|---|---|---|
| a unitary scattering that commutes with the permutations of the lines: one free phase | `Problem.Unit.theorem2_free_angle` | theorem |
| it is the reflection `2J/k - 1` exactly when it is an involution | `Problem.Tables.P6a_reflection` | theorem |
| the phase is fixed by two endpoint records | — | open |
| the walk of changes of line: rows and columns sum to four; every fixed vector is constant; `u = 1/4` | `Problem.Graph.P7a_row_column_sums`, `Problem.Fixed.P7d_fixed_vectors` | theorem |
| the determinant of order eighty and its zeros | `Problem.Det80.det80`, `det80_zeros` | theorem |
| the first returns `F` and `Φ` as power series of the walk; `F(1) = 1`, `F'(1) = 16`, `Φ(1) = -1/19` for the rational functions | `Problem.Returns.F_identity`, `Phi_identity`, `Problem.System.F_one`, `F_hasDerivAt_one`, `Phi_one` | theorem |
| the two motions `cos ω = cos μ cos κ` | `Problem.Clifford.P14b_rotation_quadratic`, `P14b_rotation_eigenvalues` | theorem |
| a path of the walk is a word with no line twice in succession | `RepeatedReturns.follows_arrivals_iff` | theorem |
| a first return traversed twice or more in succession is a path exactly when its last line differs from its first | `RepeatedReturns.follows_twice_iff`, `follows_traversed_iff` | theorem |
| the transfer matrix counts the first returns by their first and last line; the count depends only on whether the two are equal | `RepeatedReturns.retLines_eq_ncard`, `retLines_symm` | theorem |
| the first returns with equal and with different first and last lines, without and with the signs: four rational series, adding up to `F` and `Φ` | `RepeatedReturns.Feq_identity`, `Fne_identity`, `Phieq_identity`, `Phine_identity`, `Feq_add_Fne`, `Phieq_add_Phine` | theorem |
| the sum over all consecutive traversals that are paths of the walk, in closed form | `RepeatedReturns.weight`, `weight_eq` | theorem |

## 5. The field of a turn

| statement | Lean | state |
|---|---|---|
| the field of the source of a turn in closed form (it holds for a source at any two joint outcomes: `A² = 3 - 2A + 2J` on the graph) | `RestEnergy.resolvent_source` | theorem |
| the response of a turn to itself, `H_b(s) = (3/2)/(4-s) + (1/2)/(8-s)` | `RestEnergy.response_source`, `response_eq` | theorem |
| the passage balance on a graph with `d` lines at each point has exactly one solution; eliminating the directed passages gives the source equation `(L - s) φ = b`, `s = d - (d-1)/z - z`; the net passage along a line is the difference of the field; at `z = 1` the net passage out of a set is the source inside it | `Source.PassageBalance`, `passage_unique`, `passage_exists`, `source_equation`, `passage_flow`, `passage_gauss` | theorem |
| a second source reads the field of the first as the first reads the field of the second; on the sixteen every solution reads `(3/2)/(4-s) + (1/2)/(8-s)` at the emitting turn and `2/((4-s)(8-s))` at a turn on two of the three other lines (`7/16` and `1/16` at `s = 0`) | `Source.reading_reciprocal`, `reading_emitting_turn`, `reading_second_turn`, `readings_at_zero` | theorem |
| position from the counts of steps; the long-distance field `1/(4πr)` | — | open |

## 6. Frames, endpoint records, strengths

| statement | Lean | state |
|---|---|---|
| the phase of a marking is `i` or `-i` when its square is real and not one | `Problem.Charges.unitPhase`, `P9a_phase` | theorem |
| that the square of the phase of a marking is real, for any proper part set apart; the four markings | — | open |
| the factor of a step in a marked frame; the weights `u_d` | — | open |
| the counts `296`, `60`, `59` | `Problem.FirstSteps.P12a_counts` | theorem |
| the endpoint numbers `9/250`, `1/13`, `1/72`; the marks `19`, `-16`; the pairs `(5,10)`, `(3,8)` among twenty-five | `Problem.System.P12b_first`, `P12b_second`, `P13_o`, `P13_marks`, `P13_weights_two`, `P13_weights_three` | theorem |
| the test of five lines among the odd numbers of lines | `Problem.Family` | theorem |
| one event or two: the sign of the pairing in a marked frame | — | open |
| the matching of the endpoint records; the two scattering phases equal to `π` | — | open |
| the weight of a detection on a step, the spans of the ten pairs of lines, their overlap | `RepeatedReturns.stepWeight`, `spans`, `overlap` | definition |
| the overlap and the weight of the repeated returns, enclosed | `RepeatedReturns.overlap_enclosure`, `repeatedReturns_enclosure` | theorem |
| the strength of the law between two sources at rest in terms of these | `RepeatedReturns.inverseStrength` | definition |
| its value: `137.035999177079 < 1/g₂ < 137.035999177080` | `RepeatedReturns.inverseStrength_enclosure` | theorem |
| one form for the four sectors: what is found on the transitions, what stays or passes at the meeting, the two among `n` alike, the source's own history, a fact or the amplitude of one | `Strengths.sectorStrength`, `strengthZero`, `strengthOne`, `strengthTwo`, `strengthThree` | definition |
| the four numbers: `5.906152493e-39 < g₀ < 5.906152494e-39`, `1.0268268587e-5 < g₁ < 1.0268268588e-5`, `137.035999177079 < 1/g₂ < 137.035999177080`, `0.117851130197 < g₃ < 0.117851130198` | `Strengths.strengthZero_enclosure`, `strengthOne_enclosure`, `strengthTwo_enclosure`, `strengthThree_enclosure` | theorem |
| the two strengths that stand with the square of the unit of energy, one over the other | `Strengths.ratio_enclosure` | theorem |
| the derivation of the pieces of the four sectors from the two assumptions | — | open |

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
| the complete return: a first return to the reference turn with its three records (the detections; the closed returns at the recorded endpoint, with its share; the signed readings of the turn and its field at the level); its reading `Y` is their sum, and the rest energy in units of the energy of the turn is the mean of `Y` | `RestEnergy.restEnergyRatio`, `CompleteReturn.restEnergyRatio_eq_means` | scope |
| the reading `Y` as a function on the first-return words of the walk, with the events of its three records | — | open |
| over many returns at a fixed total phase only the mean reading remains: `|(E e^{-ivY/j})^j - e^{-iv E Y}| ≤ v² Var(Y)/(2j)` | `CompleteReturn.charFun_pow_sub_le`, `tendsto_charFun_pow` | theorem |
| the walk that left the origin along `p` first returns along `q` with `21/121` (`q = p`) or `25/121`; with the signs, `-1/95` for every pair of lines | `CompleteReturn.returnProb_eq`, `signedReturn_eq` | theorem |
| successive returns: a prescribed sequence of `m` arrival labels has the signed weight `(-1/95)^m`; `m` arrivals on the three complementary lines | `CompleteReturn.departure_mul_signedKernel`, `sum_returnKernel_complement`, `sum_departure_returnKernel_complement`, `prefix_count` | theorem |
| the endpoint: the closed returns on the three complementary lines sum to `-ln det(1 - B_C) = ln(5/2)`; four of the twenty-four turns from the source arrivals lead into them | `CompleteReturn.det_one_sub_complementKernel`, `hasSum_closed_returns`, `card_turns_within_source`, `transmissionLog_eq_closed_returns` | theorem |
| the alternating product of distinct labels is their product; distinct labels lead back to the origin only if they are all five, to the other endpoint only if they are the three complementary ones | `CompleteReturn.alternating_product`, `reached_eq_empty_iff`, `reached_eq_pair_iff` | theorem |
| a label weighs `-a`, `a = 5/38`, in units of the transmission per line; the direct return `(-a)^5`, the passage to the other endpoint `(-a)^3`: the coefficients of the level equation | `CompleteReturn.label_weight`, `direct_return_weight`, `field_passage_weight`, `levelEquation_eq` | theorem |
| the level equation is the eigenvalue condition of the turn coupled to its field | `CompleteReturn.coupled_eigen_iff` | theorem |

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
| **the same number in three places**: with `θ(v) = -arg E e^{-ivY}` the phase of the complete return and `v` that of the reference turn, the ratio of the rest frequencies `θ(v)/v`, the inverse ratio of the curvatures `tan θ(v)/tan v`, and the residue of the pole between two ends over that of one end all tend to the mean reading `E Y` (rest energy, inertia, strength as a source) | `Motion.hasDerivAt_neg_arg_charFun`, `tendsto_rest_frequency_ratio`, `tendsto_curvature_ratio`, `tendsto_renewal_residue` | theorem |
| the complete return in the place of the turn in one step with a displacement (its phase `θ(v)` in the place of `θ`), joined to the three limits above in one statement | — | open |
| transports, the forty squares and the coefficient of the closed sum | — | open |
| the field as the variable (the Legendre transform of the response) | — | open |
| the long-wavelength equations of the four responses | — | open |

## 9. Matter

| statement | Lean | state |
|---|---|---|
| each further kind of matter is a further thing to study, in the form of section 7 | — | scope, not yet taken up |
