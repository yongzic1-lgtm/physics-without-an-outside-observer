# Four interaction laws when a system can be its own detector

Supplementary software for the article. The section numbers refer to the Supplementary Information.

## Reproduce the calculations

Run the commands below in the extracted directory with Python assertions enabled. The tested versions were Python 3.11.5, NumPy 2.4.6, SciPy 1.17.1, SymPy 1.11.1 and mpmath 1.3.0.

```sh
python -B CONSTRAINTS.py
python -B word_check.py
python -B sample_fields.py
python -B sample_charge.py
python -B verify.py
python -B compare.py
```

CONSTRAINTS.py solves the finite constraints numerically, including 75 scalar residual equations in 68 unknowns for the two systems. In the reported run four of eight starts converged and the largest residual at the best solution was below 6 × 10⁻¹⁴. S4 supplies the analytic selection. The program writes CONSTRAINTS.out beside its source. The reported run used one BLAS thread and took about two minutes. Set OPENBLAS_NUM_THREADS, OMP_NUM_THREADS and MKL_NUM_THREADS to 1 to reproduce that execution setting.

word_check.py starts from signed reversals and four-dimensional spinors. It checks the shared binary outcome on the agreement state and all signed transitions, obtains both first-return generating functions, and compares the coherent charged-current and material endpoints as rational functions. It also computes the four strengths and compares the lowest pole from a scalar equation with a full matrix diagonalization.

sample_fields.py generates two walks of 40 million steps from seeds 1 and 2. It counts first-return signs and lengths, and steps on which the two systems reach the same two-line record. S4 gives the denominators and block standard errors.

sample_charge.py counts local comparisons between successive recurrences of each of the 320 marked turns. It also samples joint outcomes for a coherent passage and a passage on which the individual face is recorded. S7 and S8 give the raw counts, the paired uncertainty and the analytic values. Both samplers accept shorter runs via --help and report Monte Carlo uncertainties.

verify.py checks all 64 coordinate markings, counts qualifying returns and one-step coincidences, and reconstructs the sourced potential for all 320 charged turns. It computes the logarithmic response of the marked return and checks the overlap of the two registered volume states directly. It separately counts directed paths through eight steps from each of 64 spatially resolved starting points and checks two lifts of the same source against the internal response. It checks local current conservation for noncommuting transports, recovers a double commutator from closed paths, reconstructs a standing doublet and calculates binding from returning passages. Separate checks insert a local endpoint transmission between two propagators and shift the clock of the complete mode. compare.py reproduces the comparisons in S10, including the mass–electromagnetic relation, the correlated ALEPH colour fit, the sixteen-input gravity comparison and the muon lifetime. All six programs run offline.

## Reproduce Figure 1

Run **python -B figure1.py** beside sample_charge.py with NumPy and Matplotlib. This writes figure1.pdf and figure1.png. The program traces the two paths to the charged endpoint, projects the two closed six-step paths onto their area plane and computes the spectral weights of the difference between the two endpoint records. It constructs the graph from its five flips and verifies the binding weights with rational arithmetic. The distributed figure uses Matplotlib 3.7.2 and NumPy 1.24.4 with embedded TrueType text.
