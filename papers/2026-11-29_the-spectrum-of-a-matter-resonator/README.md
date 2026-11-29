# What returns in a matter resonator

The four-page Article is in `matter_resonator.pdf`. Its Supplementary Information is in `supplement.pdf`. Both PDFs have self-contained TeX sources. The code and numerical inputs to all tests are in `reproduction/`.

## Charged returns, complete ground-state comparisons and spin gaps

The charged ground calculation resolves the marked whole and the one-turn unit in the same six-component space. The supplement gives its three terminal outcomes and the variance on a single four-step history. The calculation with all 80 two-point supports accepted at once gives ten poles visible to the points. The magnetic and pairing counts use one common ground orbital, three levels, two sides and the spin doublet. The static rest-energy interpretation of the joint mean uses a common calibration of the three responses. The cross-flavour spin-gap bound is an experimental test of the earlier pair-additive mass law.

Run from the reproduction directory with the Python dependencies below. The final two commands take the directory containing the existing ground tables as its argument.

    python -B charged_single_comparison.py
    python -B repro_all_dipoles_1129.py
    python -B ground_half_closure.py
    python -B internal_pair_returns.py
    python -B common_point_all_orders.py
    python -B colour_characters.py
    python -B three_end_traces.py
    python -B contact_all_shares.py
    python -B spin_spectral_moment.py .
    python -B spin_ground_projection.py .

## Reproducing the main result

Run the following commands in the reproduction directory with Python 3.10 or later, NumPy, SymPy and SciPy. No network access is required.

```text
python -B complete_reversal_ports.py
python -B signed_relative_step.py
python -B signed_continuation.py
python -B reversal_controls.py
python -B reversal_dimension.py
python -B charged_circuit.py
python -B charged_pole_from_counts.py
python -B proton_mass_clocks.py
python -B bottom_spin_splittings.py
```

The first command checks 6,400 primitive arrival pairs, all 80 two-point supports and the complete two-dimensional part of each source that can return to the points. It solves the independent signed first-return equations in the same run. In adjacent-point amplitude units the source correction has its zero at 38/5 and the single-return probability is 5/38. The next four commands check the phase projection, the signed continuation and the alternative geometries. The sequential test assumes a coherent binary comparison on the accepted arrivals. The supplement also gives a reconstruction through definite-length words and relative sign changes.

The charged-circuit calculation verifies the integer and the log attenuation on the same closed history. The earlier mass prescription identifies their sum with its pole correction as a rest energy. The isotope, optical and trapped-ion comparisons in `proton_mass_clocks.csv` constrain the total. The ground-state spin equation gives the opposite ordering of two charged bottom baryon splittings to the LHCb measurements. No model uncertainty is assigned to this exact fixed-coefficient test.

Additional checks include `coherent_halfstep.py` for the distinct joint questions consistent with the same point intensities and `proton_electric_radius.py` for the conditional electric-radius and shape tests. The latter reads the 71 extracted form-factor values in `prad_release_formfactors_1129.csv` from the [PRad data release](https://www.jlab.org/prad/data/readme.pdf). The other CSVs in this directory are calculated by the included programs. Proton and electron masses were known during the development of the proposed mass source.

## Reconstructing a neutral spectrum

A charged-end conversion sends the normalized difference of two neutral end states. The light and six-end rest prescriptions give different probabilities for the return to that same difference. Some of their original source terms were chosen with measured masses in view. The tests below examine propagation using only the specified sources. A single internal mass fixes the origin in the inverse reconstruction.

| Files in `reproduction/` | What is calculated |
|---|---|
| `neutral_light_poles.py` | Three light masses, protected direction, three beat frequencies, and a five-state common two-photon absorption matrix evaluated at the same invariant energy |
| `neutral_returns.py`, `neutral_returns.csv` | All six closed neutral pseudoscalar poles and residues in each of nine charged-end conversions, computed without a mass table |
| `neutral_probability.py`, `neutral_return_probability.csv` | Fifteen frequencies from derivatives of one return probability, all gap assignments and the positive rest spectrum |
| `weak_strengths.py`, `ground_weak_strengths.csv`, `weak_neutral_modes.csv` | 18 strengths in each of 168 ground configurations, a mixing-independent sum and coherent neutral-mode strengths |
| `whole_comparisons.py`, `self_source_pole.py`, `charged_pole_from_counts.py` | Unordered comparisons, first-return covariance and point-current responses, the charged pole recovered from native binary outcomes, the neutral whole mass and an axial normalization |
| `joint_source_inputs.py`, `contact_normalization.py` | Three separate inversions of the carried strength, mixed return moments, the linear contact and mass combinations from which it cancels |
| `received_edges.py`, `received_edges.csv`, `pair_spin_closure.py`, `pair_spin_closure.csv` | Which receiving pairs survive the end's projection and all 20 distinct three-end spin blocks reconstructed from the repeated-end sources |
| `leptonic_returns.py`, `leptonic_returns.csv` | Charged-lepton partial widths and lifetime, with separate entries for finite-model inputs, electromagnetic corrections, hadronic inputs and the electron unit |
| `pion_multiplets.py`, `pion_multiplets.csv`, `pion_beta.py`, `pion_beta.csv` | 47 charge-resolved pion channels and the normalized pion beta width from two independent phase-space integrations |
| `mixing_returns.py`, `mixing_returns.csv` | Geometric ingredients of flavour mixing, their ordering, and measured-channel comparisons in which mixing cancels |
| `opening_sum_rules.py`, `opening_sum_rules.csv`, `sixth_thresholds.py`, `sixth_thresholds.csv` | Spectral weights, threshold densities, lepton helicity ratios and sixth-end kinematics under the specified dispersions |

The given weak and strong vertices carry their historical normalizations. The Supplementary Information identifies choices informed by earlier mass or width data. For the 41 width records it identifies the observable being supplied, the final products, and the influence of comparison data. Widths involving hadronic final states and an energy-dependent continuation remain specific to their stated channels.

## Ground configurations and original source tables

`ground_spectrum.csv` contains all 168 candidate ground-orbital configurations with charge, spin, degeneracy and source mass reading in whole-energy units. A static energy, a mass inferred from a counting convention and the real part of a continued open-channel pole have separate labels. The table contains 42 conjugate-pair and 126 three-end spin multiplets. In the flavour basis neutral diagonal entries need to be resolved by the appropriate mixed source. A closed pole of a six-end calculation makes a prediction for that response; its appearance as a measured scattering resonance additionally requires the physical open channel.

The `registered.csv` and `configurations.csv` tables give the 117 original registered observables and 105 five-label ground configurations. The `sixth_pairs.csv`, `sixth_triples.csv` and `sixth_current_source.csv` tables supply the other 63 configurations and their stated sources. `elementary_returns.csv` includes the elementary charged and neutral sources. `registered_widths.csv` contains 37 registered partial and four total width readings. `binary_returns.csv` compares all 192 binary middle/side responses in the double-heavy problem. `doubly_charmed.csv`, `middle_return.csv` and `top_middle.csv` give the corresponding stationary mass tests. The three `legacy_six_end_*.csv` tables preserve the earlier 198 directed records (168 after the conjugate quotient) and its six mixed neutral states.

## Reproduction

Use Python 3.11+ with NumPy, SciPy, SymPy and mpmath. Start in `reproduction/`. No network access is needed. Run the following commands in order to regenerate the ground tables and then their dependent comparisons.

```text
python -B spectrum.py
python -B elementary_returns.py
python -B legacy_six_end.py
python -B sixth_pairs.py
python -B sixth_triples.py
python -B sixth_current.py --csv sixth_current_source.csv
python -B middle_return.py
python -B top_middle.py
python -B ground_spectrum.py
python -B registered_widths.py
python -B single_return_event.py --csv binary_returns.csv
python -B neutral_light_poles.py
python -B neutral_returns.py
python -B neutral_probability.py
python -B weak_strengths.py
python -B whole_comparisons.py
python -B self_source_pole.py
python -B charged_pole_from_counts.py
python -B charged_relative_rotation.py
python -B joint_source_inputs.py
python -B contact_normalization.py
python -B received_edges.py
python -B pair_spin_closure.py
python -B leptonic_returns.py
python -B pion_beta.py
python -B pion_multiplets.py
python -B mixing_returns.py
python -B opening_sum_rules.py
python -B sixth_thresholds.py
```

Additional independent checks are `charm_gap.py`, `shell_events.py`, `coincident_returns.py`, `return_roots.py`, `open_channel.py --solve-inputs`, `common_holder.py`, `encounter_hierarchy.py`, `moving_overlaps.py` and `colour_transport.py`. They test the original compound return, the distinction between common and independently carried questions, the finite encounter hierarchy and the long-wavelength motion and colour normalizations. Scripts without table files print their comparison or exact identities on standard output.

The comparison involving double charm uses the published splitting and the mass available when the original contact was selected. The particle labels follow the original assignments. The neutral weight and return comparisons require a specified incident state and observable throughout. Both manuscripts compile with pdfLaTeX and standard TeX Live packages.
