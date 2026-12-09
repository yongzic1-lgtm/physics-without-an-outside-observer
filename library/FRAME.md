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
| `TwoAssumptions` | `Kind.A1`, `Kind.domain`, `Kind.domain_A1`; `Kind.Changes`, `Kind.Changes.A2`, `Kind.Changes.toDomain`; `Kind.Changes.Fixed`, `Kind.Changes.Keeps`; `Description.swapChanges`, `Description.exchangeInvariant_iff_A2`; `PairState.frameChanges`, `PairState.frameChanges_A2` | the two assumptions | theorem |
| `ExchangeOfParts` | `Kind.IsRearrangement`, `Kind.IsRearrangement.prob_eq`, `Kind.rearrangements`, `Kind.rearrangements_A2`, `Kind.isRearrangement_iff`, `Kind.rearrangements_toDomain`, `Kind.isRearrangement_iff_eq_refl`, `Kind.domain_isRearrangement_iff`, `Kind.isRearrangement_of_noResponse`, `Kind.isRearrangement_of_moves_noResponse`; `Parts`, `Description.AloneIndistinguishable`, `Description.A2For`, `participantParts`, `participantParts_act_swap`, `Description.aloneIndistinguishable_participantParts_iff`, `Description.A2For_participantParts_iff`, `Description.partsChanges`, `Description.partsChanges_A2_iff`, `Description.A2For_iff_partsChanges`, `Description.partsChanges_participantParts`; `PairState.exists_alone_not_exchangeInvariant`, `PairState.exists_alone_not_A2For`; `lineParts`, `lineParts_aloneIndistinguishable`, `lineParts_alone_test`, `lineParts_alone_apply_test`, `sharedDescription_A2For_lineParts`, `sharedDescription_A2For_participantParts` | the two assumptions | theorem |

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
| `SmallestUnit` | `Kind`, `Kind.Indistinguishable`, `Kind.Physical`, `Kind.toPhysical_eq_iff` (the first module); `Kind.A1`, `Kind.toPhysical_surjective` (`TwoAssumptions`); `PairState`, `PairState.jointProb`, `PairState.Reciprocal`, `PairState.transpose_eq_or_neg`, `PairState.jointProb_rays` and the lemmas of `LinAlg` (`Pairing`); `PairState.Shared`, `PairState.Indivisible`, `PairState.SmallestSharedMeasurement`, `PairState.pairing`, `PairState.four_amplitudes`, `PairState.indivisible_iff` with the steps of its proof (`Shared.mul_transpose`, `Shared.isProjector`, `shared_of_proj`, `mul_mul_transpose_eq_zero`, `det_ne_zero_of_smallest`, `transpose_eq_neg`, `marginal_quarter`, `planeProj` and its lemmas, `indivisible_eq_planeProj`) (`SharedMeasurement`); `Problem.OneSpace.exists_unit_smul`, `exists_unit_quad_zero`, `quad_eq_zero_iff`; Mathlib (positive matrices, traces, quotients) | `Kind.IsClosedTable`, `Kind.A1_asSystem_iff_asDetector`, `Kind.closedTable_of_symm`, `Kind.isClosedTable_lift_iff`; `PairState.Below`, `PairState.below_iff_posSemidef`, `PairState.indivisible_iff_below`; `PairState.IsLeastShared`, `PairState.SelectsSmallestUnit`, `PairState.isLeastShared_iff`, `PairState.selectsSmallestUnit_of_smallest`, `PairState.smallest_iff_selects`, `PairState.four_amplitudes_of_selects`; `PairState.transpose_eq_neg_of_sameState` | Notes 1, 2 | theorem; the smallest unit itself: the scope, stated as a selection in the domain |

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
| `Step` | `Assumptions` (`Description`, `Kind.Exchange`, `Description.settings`, `Description.segments`, `Description.Reproduces`, `Description.translate`); `Pairing` (`PairState`, `Instrument`, `PairState.after`, `after_append_first`, `after_append_second`, `operationOf`, `PairState.description`); `Uniqueness` (`PairState.isPairing_of_solution`, `Instrument.conj`, `PairState.after_translate`, `PairState.trace_conj_unitary`); `Observables` (`IsPairing`, `IsSharedObservable`, `trace_mul_of_rel`, `conj_sandwich`, `two_smul_one`); `TwoDescriptions` (`IsFrame`, `IsFrame.words` with `words_g`, `words_z`, `words_omega`, `words_nU`, `IsFrame.omega_eq`, `IsFrame.neg`, `IsFrame.omega_neg`, `IsFrame.exists_unitary`, `omega_five`, `neg_one_ne_one_mat`, `operationOf_append'`); `Paths` (`half_sq`, `trace_half`, `PathAmp.frame_transpose`, `translate_single`); `Problem.Words` (`omega`, `omega_map`, `gU`, `zU`, `nU`, `zp`, `zmod2_cases`); `Problem.Tables` (`ones`, `CommutesPerm`); Mathlib (matrices, permutations and their sign, finite sums, `Real.sqrt`) | `PairState.relabel_equivalent`, `PairState.relabel_odd`; `isFrame_comp`, `omega_comp`; `obs`, `UnchangedOn`, `unchangedOn_iff`, `unchangedOn_two_lines`; `lineState_eq`, `trace_lines`, `step_eq_sum`, `step_eq_unchanged`, `junction_apply`, `junction_eq`, `junction_unitary`, `junction_mul_self`, `junction_commutesPerm`, `stepped_sign`; `nextLine`, `nextLine_eq`, `nextLine_ne`, `nextLine_self`, `sum_nextLine`, `nextLine_given_change`, `nextLine_five` | Notes 2, 4, 5 | theorem |
| `SharedRecords` | `PairState`, `Instrument`, `PairState.description`, `PairState.after` (`after_append_first`, `after_append_second`, `pair_trace`, `trace_mul_self_left`, `trace_mul_self_right`); `IsPairing`, `IsSharedObservable`, `frame_spans`, `trace_mul_of_rel`; `PairState.trace_conj_unitary`; `IsFrame`, `IsFrame.exists_unitary`, `IsFrame.omega_eq`, `IsFrame.neg`, `IsFrame.omega_neg`, `IsFrame.eq_smul_one_of_commute`, `projInst`; `PathAmp.frame_herm`, `PathAmp.frame_transpose`, `pair0`, `γ0`; `Problem.Words.P`, `Problem.Words.comm_letter`; `Problem.Clifford.P3c_weightedSquare`; `Vtx`, `step`, `vEmpty`, `Flag`, `B`; `RepeatedReturns.NoRepeat`, `endpoint`, `words`; `Recurrence.wordProb_eq`; `Description.ext_of_prob`; Mathlib | `PairState.sharedDescription`; `lineSum_isSharedObservable`, `lineSum_mul_self`, `exists_unique_direction`; `sharedDescription_eq`; `sharedSign_five`, `prob_tests_odd`, `prob_test_eq_oneSided`, `line_twice_indistinguishable`; `sharedSign_word`, `prob_walkRecord`, `prob_step_off`, `prob_walkRecord_present`; `sharedDescription_A2`, `prob_rename`, `renameExchange`; `unchanged_sq`, `unchanged_univ_iff`, `unchanged_one_sq`; `next_arrival`, `prob_ruleSteps`, `prob_ruleSteps_given_changes`, `uniform_rule`, `reflected_rule`, `lineSum_reflect`; `oneSided_ne_shared` | Notes 4, 5, 14 | theorem |
| `PathReturns` | `pathResult`, `Path.word`, `PathAmp.matrix`, `PathAmp.result`, `PathAmp.pathResult_eq_trace`, `PathAmp.result_eq_trace'` (`Paths`); `IsFrame.words`; `F`, `Phi` (`Problem.Returns`); `RepeatedReturns.IsFirstReturn`, `FRset`, `spell`, `omegaW_spell`, `sum_sgn_FRset`, `sretW_eq_sum_sretLines`, `coeff_Phi_closed`, `Phi_value`; `Recurrence.wordProb`, `coeff_F_eq_sum`, `hasSum_firstReturn` | `PathReturns.isPathFirstReturn_iff` (the first returns read off the results); `PathReturns.join` (the coefficients of `F` and `Φ` as sums over the paths, without and with their results); `PathReturns.prod_firstReturn` (the matrix of a first return is its result times one); `PathReturns.coeff_Phi_eq_sum_trace` (the same sum as traces, in every frame) | Notes 5, 14 | theorem |
| `Constraints` | `TwoAssumptions` (`Kind.Changes`, `Kind.Changes.A2`, `Description.swapChanges`, `Description.exchangeInvariant_iff_A2`, `PairState.reciprocal_of_swapChanges_A2`, `PairState.frameChanges`, `PairState.frameChanges_A2`); `Pairing` (`PairState`, `PairState.after`, `PairState.description`, `transpose_conjTranspose_swap`, `LinAlg.vecMulVec_mulVec`); `SharedMeasurement` (`PairState.transpose_eq_neg`, `PairState.four_amplitudes`, `examplePair`, `examplePair_transpose`, `LinAlg.eq_smul_one_of_eigen`); `Paths` (`operationOf_exchange`, `exchangeInvariant_of_antisymm`); `TwoDescriptions` (`IsFrame`); `Problem.Tables` (`CommutesPerm`, `commutesPerm_apply`); `Problem.Unit` (`freeXi`, `theorem2_free_angle`, `theorem2_free_angle_converse`); `Step` (`junction`, `junction_commutesPerm`, `nextLine`, `nextLine_self`, `UnchangedOn`); `EndpointWeights` (`retProb`, `retAmp_pi`, `retProb_eq_iff`, `junction_phases`, `cfCount`, `hasSum_crossingFree`); `Recurrence` (`sameOutcome`, `sameOutcome_eq`); `Reference` (`reference`, `card_reference`); `RestEnergy` (`Turn`); `Problem.Graph` (`Flag`, `vEmpty`); Mathlib (permutation matrices, `Equiv.Perm.swap_induction_on`, `Equiv.boolNot`) | `PairState.swapChanges_A2_of_transpose_eq_neg`, `PairState.swapChanges_A2_of_transpose_eq`, `PairState.swapChanges_A2_iff`, `PairState.four_amplitudes_of_swapChanges_A2`, `examplePair_constraints`; `junctionKind`, `renameChanges`, `renameChanges_A2_of_commutesPerm`, `renameChanges_A2_iff_commutesPerm`, `renameChanges_two_lines`, `renameChanges_A2_iff_freeXi`, `junction_renameChanges_A2`; `detectorKind`, `detectorChange`, `detectorChange_A2_iff`, `phases_of_detectorChange_A2`, `detectorChange_A2_at_pi`, `detectorChange_A2_iff_phases`, `earlierWeight_eq`, `step_detectorChange_five`, `step_detectorChange_three`, `retProb_pi_eq_nextLine` | Notes 1, 5, 9 | theorem |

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
| `Reference` | `Problem.Graph` (`Vtx`, `g`, `card_g`, `g_inj`, `step`, `vEmpty`, `Flag`, `B`, `row_sums`, `column_sums`); `Problem.FirstSteps.K`; `Kind`, `Kind.Exchange`, `Kind.IsFact`; `RestEnergy.Turn`, `Turn.target`, `sourceArrivals`, `card_sourceArrivals`, `sourceArrivals_eq_compl`, `detections`, `sum_detections`; `Recurrence.Retained`, `retainedTurns`, `retainedTurns_counts`; Mathlib (finite sets, permutations, finite sums) | `IsWalkExchange`, `walkExchanges`, `walkExchange`; `translate`, `rename`, `isWalkExchange_translate`, `isWalkExchange_rename`, `renamePoint_step`; `orbit_atPoint`, `orbit_alongLine`; `reference`, `reference_eq`, `card_reference`, `reference_eq_of_point_line`, `reference_originTurn`, `K_eq_compl_reference`, `retained_iff`; `translateTurn`, `renameTurn`, `reference_translateTurn`, `reference_renameTurn`, `eq_translateTurn_originTurn`, `exists_rename_translate`; `counts_outside`, `sum_reference`, `turns`, `isFact_turns_iff`, `isFact_counts`; `detections_eq_reference` | Notes 9, 11 | theorem; the rule of the count of a turn (once for each arrival of the reference, once more along the recorded line, nothing inside): a rule |
| `MarkingsWalk` | `Markings` (`chi_unique`, `chi_mul`, `chi_sq`, `character_orientation`, `pairSign`, `prod_pairSign_lines`, `marking_PD`, `liftLines`, `gamma_sq`, `gamma_anticomm`, `marginals_vecA`, `overlap_vecA`, `gprod`, `ketS`, `formD`, `formMat`, `Lmat`, `form_L`, `form_L_neg`, `null_blocks`); `CommonPhase.weightedStep`, `common_phase_root`, `weightedStep_one`; `IsFrame.words`, `IsFrame.trace_eq_zero`, `IsFrame.omega_eq`; `Problem.Graph` (`step`, `B`, `row_sums`); `RestEnergy.Turn` | `B_relabel`, `root_relabel`; `MarkingPhases`, `MarkingPhases.character`, `MarkingPhases.character_relabel`, `MarkingPhases.character_det_power`; `orientations`; `expansion`, `marginal_expansion`, `overlap_means`, `quarter_mean`; `gamma_mul_ketS`; `time_orientation` | Note 8 | theorem |
| `TransportTurns` | `Transport.Eb_apply`, `Transport.E_eq_flat`, `UnitaryTransport.E_isHermitian`, `Transport.trace_table`, `Transport.card_points`, `Transport.det_zeta_sq`, `Transport.half_trace_X_sq`, `re_trace_third`, `C3_eq`, `singletProb_eq`, `trace_Z_sq`, `trace_comm_gen`, `structureConst_real`, `k_sq` | `UnitaryTransport.sum_turnB`, `UnitaryTransport.turnSum_eq`, `UnitaryTransport.plaquette_log`, `exp_four_sub_le`, `re_trace_loop`, `hessian_C3`, `hessC3_eq`, `third_C3`, `third_C3_sub` | Note 13 | theorem |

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

The chapters of this layer. What is exact is a theorem; what the text on matter specifies (a reading, a
response, the meaning of a ratio) is a definition and is marked so:

| chapter | uses | gives | paper | state |
|---|---|---|---|---|
| `Invariants` | `Markings.R3`, `Markings.R3_eq`; `Recurrence.singletProj`, `Recurrence.singletProj_idem`, `Recurrence.colourContraction`, `Recurrence.colourContraction_eq`; `Transport.singlet`, `Transport.pairVec`, `Transport.sqrt3_mul_self`, `Transport.star_ofReal'`; Mathlib | `kept_eq_bot`, `kept_one_one`, `kept_three_zero`, `kept_zero_three`, `kept_two_two`, `finrank_kept_table`; `isKept_iff_mixing`; `mem_R3_iff`, `isKept_iff_R3`, `mem_range_singletProj_iff`, `colourContraction_kept_iff`, `kept_one_one_singlet`; `doublet_types`, `rot2_kept_iff`, `rot3_kept`; `card_pairs`, `occupation_one`, `occupation_two`, `occupation_three`, `occupation_totals` | matter | theorem |
| `ClosedShapes` | `Problem.Graph` (`Vtx`, `step`, `g`, `G`, `Flag`, `B`, `adj_step`, `adj_iff_step`, `g_inj`, `card_edges`, `card_vertices`, `card_flag`, `dist_le_two`, `column_sums`, `P5d_closed_subsets`); `RestEnergy` (`Turn`, `Turn.target`, `turnWalk`, `sum_turn`, `sourceArrivals`, `detections`, `detections_eq`, `referenceTurn`, `sum_detections`); Mathlib | `ClosedShape`, `ClosedShape.whole`, `ClosedShape.card_arr`, `ClosedShape.walk_row_sum`, `ClosedShape.walk_col_sum`, `ClosedShape.reach_of_branched`, `ClosedShape.cycle_classes`, `ClosedShape.arrival_stationary`, `ClosedShape.turn_stationary`, `ClosedShape.mean_visits`, `ClosedShape.mean_arrival_visits`, `ClosedShape.mean_count`, `ClosedShape.cycle_count`, `ClosedShape.whole_mean_count`, `ClosedShape.whole_reading_eq_detections`, `shared_neighbourhood`, `ClosedShape.repeat_prob`, `ClosedShape.repeatMean_eq`, `ClosedShape.repeatMean_whole`, `ClosedShape.repeatMean_excess`, `ClosedShape.repeatMean_ge`, `ClosedShape.repeatMean_eq_iff`, `oneAbsent_relabel` | matter | theorem; the reading of a turn on a shape: specified |
| `PointResponse` | `RestEnergy.laplacian`, `source`, `resolvent_source`, `response`, `Turn`, `card_turn`, `detections`, `detections_eq`, `sum_detections`, `mulVec_apply_eq`, `adjMatrix_rat`; `Source.resolvent_sum_zero`, `adj_sq_mulVec`, `readings_at_zero`; `Transport.sign`, `step_val`, `sign_mul_self`; `Propagation.altCount` (with `altCount_append`, `altCount_append_single_eq_nbr`, `nbr`), `walkEnd` (with `walkEnd_eq`, `walkEnd_append_single`, `endOfCount`); `Problem.Graph`; Mathlib | `farPoint_eq_three`, `lineSquare_inter_lineCube`; `laplacian_four_eight_source`, `response_solves`, `response_unique`, `response_unique_all`, `responseNum_values`, `responseSupport_eq_cube`, `responseSupport_seven`, `card_image_turnSupport`, `card_turnSupport_fibre`; `ten_sum_squares`, `lapInv`, `ten_readings`; `polygon`, `polygon_no_repeat`, `turn_occurs_once`, `polygon_closes`, `positionAt_injective`, `polygon_sign`, `le_length_of_all_turns`, `detections_between`, `sign_eq_neg_frame`, `wordSign_frame`; `wave_at_position`, `wave_closes`, `wave_norm`, `wave_arrivals` | matter | theorem; the response studied and the amplitudes of the standing wave: specified |
| `Grades` | `Problem.Graph` (`Vtx`, `step`, `vEmpty`, `card_vertices`); `Problem.System` (`Fz`, `Phiz`, `PhiC`, `F_one`, `Phi_one`); `Problem.Returns` (`F`, `Phi`, `sgnW`, `lmul`, `D_lmul`, `coeff_Phi_succ`); `Problem.Words` (`U`, `gU`, `rel_U`); `RepeatedReturns` (`IsFirstReturn`, `NoRepeat`, `endpoint`, `spell`, `FRset`, `mem_FRset`, `FRset_zero`, `FRset_one`, `sum_sgn_FRset`, `sretW_eq_sum_sretLines`, `coeff_Phi_low`, `Phi_value`, `stepWeight`, `spans`, `spanSum`, `spanSum_minus_bounds`, `step_vEmpty_ne`); `Recurrence` (`wordProb`, `wordProb_firstReturn`, `coeff_F_eq_sum`, `firstReturn`, `hasSum_firstReturn`, the marks `markN` with their `separation` over `pairsLT`, `sum_pairs_eq_spans`); `CompleteReturn.label_weight`; `Motion.Frame` (`Frame.sq`, `Frame.anti`); Mathlib (the matrix exponential, `Matrix.charpoly_eq_of_mul_eq_mul`, real powers) | `gradeOf_values`, `card_gradeTwo`, `card_gradeFour`, `gradeOf_two_iff`, `gradeOf_four_iff`; `conj_blade`, `turnSum_eq`; `returnFunction_quarter`, `returnFunction_fifth`; `hasSum_negReturns`, `negReturns_fifth`; `turnResponse_blade`, `trace_ten`, `trace_five`; `tenLaplacian_charpoly`, `trace_tenPower_nine`; `clock_geometric_mean`; `ratioTen`, `ratioFive`, `ratioTen_pieces`, `ratioFive_pieces`, `ratioTen_enclosure`, `ratioFive_enclosure`; `elimination`, `ratios_determine` | matter | theorem; the two ratios read as ratios of rest energies: specified |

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
