# The frame of the library

Start here. This page is the whole structure: one form for every chapter, six layers, and for each chapter a card
that says what it studies, what it solves for, what it uses and what it gives. A new chapter needs its own card,
the cards of the chapters it uses, and the one Note of the derivation on paper that it formalizes; nothing else has
to be read. `PROOF_MAP.md` is the picture of this page; `STATUS.md` lists every statement.

## One form for every chapter

Every chapter has the form of a step of the derivation:

- **thing**: what is studied. It is chosen (a scope), not derived.
- **unknown**: what is solved for.
- **uses**: the two assumptions as they apply to the thing, and statements that earlier chapters give.
- **gives**: the solution: that it exists, that it is determined up to names, its numbers. The few statements
  listed here are what later chapters may use.

## Rules that keep the prerequisites small

1. (Names under *gives* are written without the namespace of their module where it is the module's own name.)
   A chapter uses statements of chapters of earlier layers (or of its own layer, above it) only. The statements
   listed under *gives* are the ones a new chapter is meant to use; what the present chapters use besides them
   is listed at the end of this page, read off the built tree. If a new chapter needs another statement of an
   earlier chapter, that statement is first added to this page.
2. The module of a chapter begins with its card (thing, unknown, uses, gives), in the same words as here.
3. The names under *gives* do not change. A statement can be proved another way; its name and its wording stay.
4. Every statement has a row in `STATUS.md` with one of seven states (assumption, scope, definition, theorem,
   stated, open, missing).
5. A new kind of matter is not a new framework: it is one more card of layer 6, in the form given there.

## The layers

Lean names are relative to `ClosedDescription` unless they begin with `Problem`. Paper: the number of the Note
that holds the same step written out on paper. The seventeen Notes are the Supplementary Information of a
manuscript in preparation and are not part of this folder; no theorem of the library depends on them.

### Layer 0. A closed description (no thing yet)

Thing: any closed description. Unknown: none. Uses: nothing before it.

| chapter | gives | paper | state |
|---|---|---|---|
| `Assumptions` | `Description` (participants, settings, readings, the probability of every record); `Kind.Indistinguishable` (A1, one relation for every kind of thing); `Description.A2`; `Description.segments_append` (a representative can be replaced); `Description.Equivalent` with `translate`, `Reproduces`; `Description.rank_eq_of_equivalent`; `Kind.Naming.exists_unique_change` | head of the supplement; Note 14 | theorem |

### Layer 1. The smallest unit

Thing: a pair of systems, each the other's detector, in which every pure state has a binary shared test with both
answers indivisible and one certain. Unknown: the number of amplitudes and the pairing.

| chapter | uses | gives | paper | state |
|---|---|---|---|---|
| `Pairing` | layer 0 | `PairState`, `Instrument`, `PairState.description`, `PairState.after`; `PairState.reciprocal_of_A2`; `PairState.transpose_eq_or_neg` | Note 1 | theorem |
| `SharedMeasurement` | `Pairing` | `PairState.four_amplitudes` (`n = 4`, `B Bᴴ = 1/4`, `Bᵀ = -B`); `pairing_pairing` (the pairing squares to `-1`); `shared_iff`, `indivisible_iff`; `exists_smallest_shared_measurement` | Note 2 | theorem |
| `Observables` | the pairing `J = 2B` | `IsPairing`, `IsSharedObservable`; `finrank_sharedObservables` (five); `exists_frame`, `frame_spans`, `frame_product` (`±1`) | Note 3 | theorem |
| `Uniqueness` | the three above | `PairState.isPairing_of_solution`; `PairState.description_equivalent` (determined up to names) | Note 14 | theorem |
| `Problem.Pair`, `Problem.Graph` | a frame | `Vtx` (sixteen joint outcomes), `step`, `vEmpty`; `Problem.Graph.P5a` (five lines at each, no triangle) | Note 4 | theorem |
| `TwoDescriptions`, `Paths` | a frame; `Problem.Words` | `IsFrame`, `IsFrame.words`, `IsFrame.trace_words` (the result of a word); `IsFrame.exists_unitary`; `pathResult`, `PathAmp.matrix_rev` (the second system is the first read backwards), `PairState.description_equivalent_paths` (compute in either description) | Note 14 | theorem |

### Layer 2. The law

Thing: a change of line and the next; all changes together. Unknown: the weight of a step and the pattern that
is itself again after every step.

| chapter | uses | gives | paper | state |
|---|---|---|---|---|
| `Problem.Unit`, `Problem.Tables` | lines alike at a point | `Problem.Tables.P6a_reflection` (`2/n` passes to each, `1 - 2/n` stays) | Note 5 | theorem |
| `Problem.Graph`, `Problem.Fixed`, `Problem.Det80` | `Vtx`, `step` | `Flag` (eighty arrivals), `B`, `row_sums`, `column_sums`; `Problem.Fixed.P7d_fixed_vectors` (`u = 1/4`, the constant pattern); `Problem.Det80.det80` | Note 5 | theorem |
| `Problem.Returns`, `Problem.System` | `B` | `F`, `Phi` (first returns without and with signs), `F_identity`, `Phi_identity`, `F_one`, `F_hasDerivAt_one` | Note 5 | theorem |
| `RepeatedReturns` | `B`, `F`, `Phi` | `follows_twice_iff` (the last line differs from the first); `weight_eq`; `inverseStrength_enclosure` | Note 10 | theorem |
| `CommonPhase` | `B`, `RestEnergy.Turn` | `hasDerivAt_root`, `root_slope` (the count is the response of the law); `common_phase`; `root_slope_of_returns`, `root_slope_ratio` | Notes 5, 11 | theorem |

### Layer 3. A source

Thing: a turn as a source, read by a second turn; the system's own last steps (a marking); the two ends of a
return. Unknown: the field of a source, the weight of a step in each marking, what the two ends register.

| chapter | uses | gives | paper | state |
|---|---|---|---|---|
| `Source` (with the field of a turn in `RestEnergy`) | `Problem.Graph.G`; `RestEnergy.laplacian`, `source`, `response` | `PassageBalance`, `source_equation` (`(L - s) φ = b`, `s = d - (d-1)/z - z`, on any graph with `d` lines at each point), `passage_flow`, `passage_gauss`, `reading_reciprocal`; `reading_emitting_turn`, `reading_second_turn`; `RestEnergy.resolvent_source`, `response_source`, `response` (`H_b`), `source_dotProduct`, `mulVec_source`, `adj_sq_sum`, `two_set_facts` | Note 6 | theorem |
| `Propagation` | a frame (`Motion.Frame`); `Problem.Graph`, `Problem.PairDefs` | `altCount` (the count of a word), `overlap_sq`, `altCount_eq_of_answers` (what the second system tells apart); `IsDirections`, `gram_alpha_beta`, `altCount_eq_of_position_eq` (the position determines the count), `sheets_disjoint`; `fibreSum_nbrSum`, `neumann_solves`; `band`; `bcc_iff`, `cell_volume`; `wavepole`, `dispersion`, `common_clock`; `energy_unique`, `work_opposite`, `far_constant`, `green_constant` | Note 7 | theorem; the far field `1/(4πr)` as a limit: open |
| `Markings` | the pairing and a frame (`Observables`, `TwoDescriptions`); `CommonPhase.common_phase`; `Problem.Det80` | `overlap_vecA` (the overlap of the two marginals); `phase_of_marking` (`c² = -1`, derived for every proper part); `turnMarking`, `marking_factorization`; `pairSign_eq`, `chi_sq` (`χ² = (-1)^d`: the sign of each law); `sector_weight` (`u_d = c^{-d}/4`); `finrank_R` (`3, 1, 8`), `finrank_l` (`12`), `finrank_R0` (`10`), `finrank_kD`; `charge_eigen`, `charge_commutator` | Note 8 | theorem |
| `Transport` | the sixteen joint outcomes and their lines with the signs (`Problem.Pair.P4c_phases`); `RestEnergy.laplacian` | `sign`, `sign_two_paths`; `Transport.table_mul_table` (`A² = 5 + E`), `Transport.trace_E_mul_E_squares` (the formula on the forty squares), `UnitaryTransport.trace_E_mul_E_nonneg`, `RealTransport.trace_E_mul_E_nonpos` (its sign by the kind of transport); `Transport.bass`, `Transport.bass_paired`, `Transport.kappa_marking` (`1/200`, `1/98`); `Transport.sum_current`; `re_trace_third`, `noncommuting_cubic`; `C3_eq`, `C3_neg_iff` | Note 13 | theorem; the sum over the two ends of every turn: open; the long-wavelength limits: not taken up |
| `EndpointWeights` | the four spaces of generators of the markings, by their definitions; `Problem.Graph.B`, `Problem.FirstSteps.P12a_counts`; `RestEnergy.turnWalk`, `RestEnergy.sourceArrivals`; `Phi` | `weightZero` to `weightThree` with `weightZero_eq` to `weightThree_eq` (`π₀ = a₀² c₀`, `π₁ = (1/296)² (9/10) c₁`, `π₂ = (60/296)(9/250) c₂`, `π₃ = c₃/72`); `share_counts`; `LabelTest.plus_eq`; `trace_plus_uniform`, `trace_minus_uniform`; `traced_fixed_const`, `resolvent_split`; `hasSum_crossingFree` (`1/13`); `junction_phases`; `selection_second`, `joint_solution`; `kOct_sq`, `strengthThree_eq_k` | Note 9 | theorem; that one record weighs the same at the two ends and along the path (the matching): open |

### Layer 4. The numbers

Things: two systems at rest; a complete return (a first return to a turn with its three records). Unknown: the
strength of each of the four laws; the rest energy of the complete return.

| chapter | uses | gives | paper | state |
|---|---|---|---|---|
| `Strengths` | `RepeatedReturns`; layer 3 | `sectorStrength` (one form); `strengthZero` to `strengthThree` with their enclosures | Note 10 | theorem |
| `Recurrence` | `Strengths`, `RepeatedReturns`; `RestEnergy.Turn`, `turnWalk`, `mean_visits_eq_one`; `F`, `Problem.System.P12b_first`, `P13_marks`; `Problem.Tables.P6a_reflection` | `strengths_one_form` (each of the four strengths is the one form at pieces derived on the walk and on the pair), `strengthZero_derived` to `strengthThree_derived`; `stepWeight_eq_rate` (`ν = 9/4000`), `separations_eq_spans`; `overlap_eq_det`, `overlap_lt_one`; `hasSum_stepNorm`; `mean_retained_return` (`296`), `recurrenceFactor_eq`, `inverse_strengthTwo`; `occupation_eq`, `exp_meanLogTransmission`; `hasSum_steps_one` (`16`); `displacement_spectrum` (`1/2, 1/2, 4/5`); `colourContraction_eq` | Note 10 | theorem; the static laws on space and the remainder of the propagation pole: open |
| `RegisteredStrengths` | `EndpointWeights` (`weightZero` to `weightThree` with their values, `registeredWeight`, `share_counts`, `LabelTest.plus_eq`, the turns that a marking leaves unchanged, `strengthThree_eq_k`); `Recurrence` (`strengths_one_form`, the derived pieces, the retained and the marked turns, `exp_meanLogTransmission`); `Strengths.sectorStrength` | `strengths_registered` (what the two ends of a return register is the four strengths: `π_d = g_d` for `d ≤ 2`, `π₃ = g₃²`), `weightZero_registered` to `weightThree_registered`, `registered_derivedPieces`; `strengthThree_eq_sqrt`, `strengthThree_eq_kOct`; `sectorStrength_eq_registeredWeight`, `registeredWeight_eq_endpointTrace`; `equalLabels_eq_plusEffect`, `unequalLabels_eq_compl`, `labelTest_eq`, `endpointTrace_eq_trace`; `retained_same`, `marked_same`, `share_eq_found`, `share_eq_records` | Notes 9, 10 | theorem |
| `RestEnergy` | `B`, `Vtx`; `response` | `Turn`, `detections`, `sum_detections` (`1836`), `mean_visits_eq_one`; `transmissionLog_enclosure`; `level_unique`, `level_enclosure`; `restEnergyRatio_enclosure` | Note 11 | theorem |
| `CompleteReturn` | `RepeatedReturns`, `RestEnergy`, `CommonPhase` | `returnProb_eq`, `signedReturn_eq` (`21/121`, `25/121`, `-1/95`); `coupled_eigen_iff`; `charFun_pow_sub_le`; `restEnergyRatio_eq_means` | Note 11 | theorem (the reading of a word as a function on the walk is the chapter `Reading` of layer 5) |

### Layer 5. Motion and fields

Things: a system in motion; two systems that compare their frames; long waves.

| chapter | uses | gives | paper | state |
|---|---|---|---|---|
| `Motion` | a frame; `RestEnergy.Turn` | `direction`, `lorentz_factor`, `dirac`, `current_conservation`; `one_step` (`cos ω = cos θ cos q`); `tendsto_rest_frequency_ratio`, `tendsto_curvature_ratio`, `tendsto_renewal_residue` (the same number as rest energy, inertia and strength as a source) | Note 12 | theorem |
| `Reading` | `RestEnergy` (the turns, the detections, the level and its equation, `restEnergyRatio`); `CommonPhase.root_slope_of_returns`; `CompleteReturn` (the return probabilities, the signed returns, the closed returns); `RepeatedReturns` (the first returns counted by words); `Motion` (a frame; `emission_eq`; `tendsto_renewal_residue`) | `returnPMF` (the first returns to the reference turn as a probability space), `wordSum_count` (every turn once on average), `mean_turns` (`320`), `mean_detections_return` (`1836`); `readY` with `mean_readY` (the mean reading is the rest energy) and `abs_readY_le`; `tail_turns`, `exists_root_of_returns`, `root_slope_walk` (on the walk the slope of the root is `i R/320`, with nothing assumed); `emitted`, `emitted_origin`, `sum_emitted`, `mean_emittedRead`; `tendsto_renewal_residue_matrix`; `helicity`, `trace_helicity_weight`, `contactK_sq`, `contactK_eq_R`, `contactKL_eq` | Notes 11, 12 | theorem; the weak contact on the sixteen records and its sums over spins: open |
| the field: ONE object for the four | the sixteen joint outcomes and their lines with the signs; the four markings of layer 3; the four strengths of layer 4 | the transport `U` that two systems carry along every line when they compare their frames; a change of frame at a point changes nothing, so only what is carried around closed histories responds; ONE formula on the forty squares, `Tr(E E) = 8 Σ Tr[1 - (W + W†)/2]` with `W` what is carried around a square; its sign by what the transport is (a phase or a unitary matrix: one sign; a real factor: the other); its coefficient `σ(u) = 2/[(1/u + 4u)² - 5]²` at the four places of the law (`1/200`, `1/98`); the four fields as its four restrictions (a phase; the three lines carried together, where the transports do not commute; the plane of the turn; the whole frame), each with its strength of layer 4 as the pole between two sources; the established field equations as its long-wavelength limits, with what tends to what | Notes 13, 17 | not taken up as a chapter: the long-wavelength equations are names for the solved law and fix no number, sign or multiplicity that the finite description leaves open; what does fix a sign or a multiplicity is finite and belongs to layer 3 (the markings; the formula on the squares with the kind of transport), and is written there (`Markings`, `Transport`) |

### Layer 6. Matter

Each kind of matter is one card of this form, and uses layers 2 and 4 and the chapter `Reading` only:

- **thing**: a complete return: the reference turn, and the records kept on a first return to it (which turns are
  detected and how often; what is read at the recorded endpoint; the reading of the turn and its field).
- **unknown**: its rest energy in units of the energy of the reference turn.
- **uses**: `mean_visits_eq_one` (every turn once on average between two occurrences of a turn);
  `root_slope_of_returns` (the slope is the mean reading); `coupled_eigen_iff` (the level as an eigenvalue
  condition); `response`; `Reading.returnPMF` (the first returns as a probability space), `Reading.mean_readY`,
  `Reading.root_slope_walk` (on the walk the slope is the mean reading, with nothing assumed).
- **gives**: the mean reading in closed form and its enclosure.

| kind | state |
|---|---|
| the complete return of layer 4 (`RestEnergy.restEnergyRatio_enclosure`, `1836.152673412...`) | theorem |
| further kinds | scope, not yet taken up |

The order of work in this layer. First the form of a card and the general theorems, on the first kind (done).
Then THE TABLE, before any further property: all the kinds at once, as the complete list of the complete returns
that the law admits (which reference turns, which records), with the proof that there are no others. Then THE
PROPERTIES, together: one statement for each property (rest energy, charge, and the rest), proved once for an
arbitrary card and evaluated on the whole table; not one derivation for each kind.

## Uses beyond the cards

Read off the built tree: for every declaration, the declarations of other chapters that its statement or its
proof names. Besides the names under *gives*, the present chapters use these theorems of earlier chapters. (The
definitions that a chapter uses are named in its card.)

| chapter | uses besides the cards |
|---|---|
| `SharedMeasurement` | of `Pairing`: the lemmas of `LinAlg`, `PairState.jointProb_rays`, `exists_eq_conjTranspose_mul_self`, `isEffect_of_proj`, `isEffect_vecMulVec`, `pair_trace` |
| `Uniqueness` | `Description.translate_cons`; `IsPairing.normal_form`; `transpose_conjTranspose_swap` |
| `TwoDescriptions` | of `Observables`: `IsSharedObservable.anticomm`, `map_star_mul`, `ofReal_smul_matrix` |
| `Paths` | `Description.Equivalent.symm`, `Description.Equivalent.trans`, `Description.translate_cons`; `PairState.after_append_first`, `PairState.after_append_second`, `transpose_conjTranspose_swap`; `IsPairing.exists_isFrame` |
| `RepeatedReturns` | the finite facts of `ReturnTables` (decided by the kernel) |
| `Strengths` | `RepeatedReturns.repeatedReturns_enclosure` |
| `CommonPhase` | `RestEnergy.sum_turn` |
| `Source` | `RestEnergy.mulVec_apply_eq` |
| `CompleteReturn` | none: definitions only |
| `Motion` | `RestEnergy.detections_eq` |
| `Markings` | `CommonPhase.mulVec_apply_sum`; `IsPairing.mul_conjTranspose`; `Problem.Charges.sixQ_eq`, `unitPhase`; `Problem.Det80.least_zero`, `quarter_root`, `roots_modulus`; `Problem.Graph.fifth_step` |
| `Recurrence` | `RepeatedReturns.FRset_one`, `FRset_zero`, `Iq_sq`, `PhineC_eq_ofReal`, `card_FRset`, `gTrav_one_eq`, `gTrav_two_eq`, `hasSum_gTrav`, `mem_FRset`, `overlap_enclosure`, `overlap_le_one`, `repeatedReturns_enclosure`, `retB_eq_sum_retLines`; `RestEnergy.card_turn`, `turnWalk_col_sum`, `turnWalk_fixed_const`; `Strengths.Fz_hasDerivAt`, `strengthTwo_eq`; `Problem.Charges.unitPhase`; `Problem.Fixed.B_succ`, `reach_all`; `Problem.Graph.card_flag`, `card_vertices`; `Problem.Returns.D_bv`, `D_ret0`, `coeff_F_mul`, `retB_succ`; `Problem.System.F_deriv_one`, `P12b_first`, `P13_marks` |
| `EndpointWeights` | `RestEnergy.card_turn`, `turnWalk_col_sum`, `turnWalk_fixed_const`, `turnWalk_row_sum`; `Problem.FirstSteps.P12a_counts`; `Problem.Pair.P3c_relations`; `Problem.Returns.coeff_mul_Q2`; `Problem.System.P12b_third`; `Problem.Words.P_cons`, `sq_list` |
| `Transport` | `Problem.Graph.adj_step`, `card_flag`, `card_vertices`, `g_inj`; `Problem.Pair.P4c_phases`, `P4c_square`; `Problem.System.P13_A` |
| `Propagation` | `Motion.Frame.anti`, `Frame.conj_ne`, `Frame.sq`, `Frame.trace_eq_zero`, `Frame.trace_mul`; `Problem.Graph.adj_iff_step`, `g_inj` |
| `RegisteredStrengths` | `EndpointWeights.LabelTest.minus_eq`, `card_retained`; `Recurrence.sectorStrength_eq_endpointTrace`, `retainedTurns_counts`, `card_retainedTurns`, `junction_values`, `labelFractions`; `Strengths.sectorStrength_false_one`, `sectorStrength_true_one`, `strengthOne_eq`, `strengthThree_eq`, `strengthThree_sq`; `RestEnergy.sourceArrivals_eq_compl`, `card_turn`; `Problem.FirstSteps.P12a_counts` |
| `Reading` | (read off its source; it also uses theorems of `Problem.Graph`, `Problem.Words` and `Problem.Returns` by their short names, not listed here) `RestEnergy.level_neg`, `level_root`; `CommonPhase.natCast_le_pow_div`; `RepeatedReturns.Lm_nonneg`, `Rd_nonneg`, `abs_sgnW`, `isFirstReturn_iff`, `killB_eq_pullK`, `mem_words`, `pullK_iter_delta`, `pullK_iter_sum`, `retLines_eq_Rd`, `retLines_eq_sum_words`, `retLines_nonneg`, `sretLines_eq_sum_words`, `step_eq_vEmpty_iff`, `step_vEmpty_ne`; `CompleteReturn.cast_iterate_killB`, `cast_killF`, `flagBound_contracts`, `hasSum_of_fixed_point`, `killR_add`, `killR_div`, `killR_mono`, `killR_smul`, `sum_returnProb`, `summable_returnProb`, `summable_signedReturn`; `Motion.sum_emission` |
