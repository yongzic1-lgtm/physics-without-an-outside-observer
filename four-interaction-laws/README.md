# Reproducibility code for four long-wavelength interactions

Supplementary software for the article. The section numbers refer to the Supplementary Information.

## Reproduce the calculations

Run the commands below from this directory in a checkout of the repository with Python assertions enabled. The tested versions were Python 3.11.5, NumPy 2.4.6, SciPy 1.17.1, SymPy 1.11.1 and mpmath 1.3.0.

```sh
python -B word_check.py
python -B CONSTRAINTS.py
python -B ../closed-description/DIRECT.py
python -B sample_fields.py
python -B sample_charge.py
python -B verify.py
python -B compare.py
```

word_check.py starts from signed reversals and four-dimensional spinors. It checks the shared binary outcome on the agreement state and all signed transitions, obtains both first-return generating functions, and compares the transmission moments of the charged current and of its source as rational functions. It also computes the four strengths and compares the lowest pole from a scalar equation with a full matrix diagonalization. For all twenty ordered line pairs it checks the polarized contact and solves the simultaneous charge and clock equations. At all 320 turns it projects the bound-state residue onto their joint solution space. It checks the action of either participant using left and right multiplication of signed words, traces the chiral gauge anomalies and resolves the two spins transmitted by the pole. Coherent pairs of closed paths check the spin response of the carried electric phase. The relative position and velocity give the Dirac moment of the translation at the same pole. A mixed three-outcome measurement checks that a state carried from one pair comparison gives the Born distribution on recorded returns in the next.

CONSTRAINTS.py uses the paired form of role exchange proved in S1 and tests the binary-observable equations in dimensions two to six. On the resulting finite graph it counts coincidences and qualifying returns using integers at every vertex. For each junction size the endpoint equation gives the required number of resolved states as a fraction. The program keeps a junction precisely when this number is an allowed integer. It independently evaluates the endpoint overlaps and return weights with the signed and unsigned step matrices and obtains all four strengths. It checks both reflected fifth positions and all 40 labellings of the carried turn. S4 gives the equations and the counts. The program writes CONSTRAINTS.out beside its source. For the reported run, OPENBLAS_NUM_THREADS, OMP_NUM_THREADS and MKL_NUM_THREADS were all set to 1.

DIRECT.py estimates the four dimensionless strengths from individual simulated encounters. Parts 1–3 compute the finite-matrix factors, generate two walks of 40 million steps, and use the sampled returns and transition frequencies in the strength equations. Part 3 prints the four estimates and sampling uncertainties in S4 and writes them to DIRECT.out. Its [source](../closed-description/DIRECT.py) and [reference output](../closed-description/DIRECT.out) accompany the program in the repository. Part 4 of that file uses a measured Fermi constant for a separate energy conversion. The charged-source rest-energy calculation in this article is reproduced by word_check.py and verify.py.

sample_fields.py generates two walks of 40 million steps from seeds 1 and 2. It counts first-return signs and lengths, and steps on which the two systems reach the same two-line record. S4 gives the denominators and block standard errors.

sample_charge.py counts local comparisons between successive recurrences of each of the 320 marked turns. It also samples joint outcomes for a coherent passage and a passage on which the individual face is recorded. S7 and S8 give the raw counts, the paired uncertainty and the analytic values. Both samplers accept shorter runs via --help and report Monte Carlo uncertainties.

verify.py checks all 64 coordinate markings, counts qualifying returns and one-step coincidences, and reconstructs the sourced potential for all 320 charged turns. It computes the logarithmic response of the marked return and checks the overlap of the two registered volume states directly. It separately counts directed paths through eight steps from each of 64 spatially resolved starting points and checks two lifts of the same source against the internal response. It checks local current conservation for noncommuting transports, recovers a double commutator from closed paths, reconstructs transport within a two-dimensional eigenspace and calculates binding from returning passages. Separate checks insert a local endpoint transmission between two propagators and shift the clock of the complete mode. It certifies the joint length and crossing series on every transient arrival, verifies the two-sided spatial sum of the bound-source response from each starting site, and evaluates the ordered response of two noncommuting sources. The same field gives the bound-mode weights, the phase return of all eight occupied vertices and the mixed field response on each joining edge. The verifier checks its relation to the first-return series and the colour-current contraction on the fundamental pair. The verifier reconstructs the internal field and bound-pole residue from endpoint differences. It calculates the variance of the duration relative to the count of point returns and its covariance with every oriented edge current. For all five lines it also checks the finite-momentum current against link variations on a periodic cover.

compare.py reproduces the comparisons in S10, including the mass–electromagnetic relation, the correlated ALEPH colour fit, the sixteen-input gravity comparison, the muon lifetime, the molecular-hydrogen-ion line shift and the one-loop static-potential conversions. All seven calculation programs run offline.

## Reproduce Figure 1

Run **python -B figure1.py** beside sample_charge.py with NumPy and Matplotlib. This writes figure1.pdf and figure1.png. The program traces the two paths to the charged endpoint, projects the two closed six-step paths onto their area plane and computes the spectral weights of the difference between the two endpoint records. It constructs the graph from its five flips and verifies the binding weights with rational arithmetic. The distributed figure uses Matplotlib 3.7.2 and NumPy 1.24.4 with embedded TrueType text.
