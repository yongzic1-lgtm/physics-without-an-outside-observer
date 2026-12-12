import ClosedDescription.Laws.Transport.Squares
import ClosedDescription.Laws.Transport.Table
import ClosedDescription.Laws.Transport.Bass
import ClosedDescription.Laws.Transport.Currents
import ClosedDescription.Laws.Transport.Loops
import ClosedDescription.Laws.Transport.Colour

/-!
# Transport between the systems

Let every one of the sixteen joint outcomes carry its own frame of `n` complex amplitudes. A step along one of
the five lines then carries the amplitudes by a matrix, and the step back along the same line carries them by
its inverse (`Transport`; unitary in `UnitaryTransport`). A change of frame at every point (`FrameChange`)
conjugates the table and changes none of its determinants (`det_table_change`, `det_arcTable_change`): only
what is carried around a closed history responds (`around_change`).

The table of the lines with the transport and the real signs of the steps (`Transport.table`) squares to
`5 + E` (`table_mul_table`), and `E` joins only the opposite corners of the forty squares
(`Eb_eq_zero_of_not_opposite`, `E_opposite`). On the squares there is one formula:
`Tr(E E) = 8 Σ_squares Tr[1 - (W + W⁻¹)/2]`, `W` what is carried around a square
(`trace_E_mul_E_squares`); `Tr(A E) = 0` (`trace_table_mul_E`) and
`det(c - A) det(c + A) = det(c² - 5 - E)` (`det_paired`). The sign follows what the transport is: carried by
unitary matrices the sum is eight times a sum of squared distances from the identity, never negative
(`UnitaryTransport.trace_E_mul_E_nonneg`, `normSq_sub_one`); carried by real positive factors the same formula
is never positive (`RealTransport.trace_E_mul_E_nonpos`).

On the eighty arcs the non-reversing table gives the identity of Ihara and Bass with the transport,
`det(1 - u B) = (1 - u²)^{24 n} det[(1 + 4u²) - u A]` (`bass`), and the paired weights
`det(ζ² - A²)/(ζ² - 5)^{16 n}` with `ζ = 1/u + 4u` (`bass_paired`, `paired_ratio`). The coefficient of the
sum over the squares is `κ(u) = 2/[(1/u + 4u)² - 5]²`, equal to `1/200` at `u = ±1/4` and `1/98` at
`u = ±i/4` (`kappa_quarter`, `kappa_I_quarter`, `kappa_marking`).

The field of a source carried by the transport has step currents that are reversed by the transport, add up
to the commutator with the source and so are conserved where there is no source, vanish for one amplitude,
and are the first-order response to turning one line (`current_reverse`, `sum_current`,
`variation_current`); the two variations of the turn sum cancel (`cut_sum`). Around a square the real trace
through third degree is `-½ Tr X² - Tr(X Y)` with `Tr(X Y) = ½ Σ_{j<l<k} Tr(X_k [X_l, X_j])`
(`re_trace_third`), so transports that do not commute act on themselves at third degree with the sign of the
turning (`noncommuting_cubic`); for a single phase the real trace is `1 - cos φ` with no cubic term
(`re_trace_phase`, `phase_second_order`). For the mixings of the three colour lines the octet response is
`C₃(U) = (|Tr U|² - 1)/576 = (9 P₁(U) - 1)/576`, at most `C₃(1) = 1/72` and negative exactly when
`|Tr U| < 1` (`C3_eq`, `C3_eq_singlet`, `C3_le_C3_one`, `C3_neg_iff`, `C3_omega`).

The long-wavelength field equations (the position cover, the continuum limit of the turn sum, the
identification with the action of Maxwell and of Yang and Mills) are not formalized here.

Thing: a transport on the five lines of the sixteen joint outcomes, its table with the real signs, and what is
carried around the forty squares.
Unknown: which numbers and signs the table, its square and its determinants take for every transport, and what
of them a change of frame leaves alone.
Uses: the graph and its steps (`Problem.Graph`), the real step phases and the sign around a square
(`Problem.Pair.P4c_phases`, `Problem.Pair.P4c_square`), the source operator `RestEnergy.laplacian`, and
`π₃ = 8 (1/24)²` (`Problem.System.P13_A`).
Gives: `A² = 5 + E`, the formula of the squares with its sign by the kind of transport, `Tr(A E) = 0`, the
paired determinant, the identity of Ihara and Bass with the transport, `κ(u)` at the four places, the
conserved currents, the cubic term of noncommuting transports, and the signed colour response.
-/
