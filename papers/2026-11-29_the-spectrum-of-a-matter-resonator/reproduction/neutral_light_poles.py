"""Light neutral pseudoscalar returns and the common two-real-photon channel.

Run python -B neutral_light_poles.py next to registered_widths.py. The JSON
is in units of the whole-system rest energy, M = 1. No catalogue is read.
The three neutral pair sources are given in R338/b22, lines 1189--1214, and
R345/CXJ4/the_one_2.py, lines 3308--3326. SEAT_Z24/CELL.md, lines 62--74,
records comparisons with the measured eta and eta-prime during its selection.
"""

import json
from math import pi, sqrt

import registered_widths as source
import numpy as np
from mpmath import mp


def light_parameters():
    """Two finite returns at F={h,k} and {h,a}, with one held strange rung."""
    held = source.walk(holds=[(2, source.S["s"])])
    green, projector, perron = source.regular(held)
    free_green, _, _ = source.regular(source.B)

    def leg(mask):
        x = (source.xmask == mask).astype(float) - (source.xmask == 0)
        return float((x @ (green + projector/2) @ x - 2)/(x @ free_green @ x - 2))

    face, strange = leg(3), leg(5)
    c = perron*face/4
    strange_diagonal = 6*source.meeting(source.S["s"], source.S["s"])*4/perron*strange
    return {
        "rho": float(perron), "g_hk": face, "g_ha": strange, "c": c,
        "p2": float(source.mass_pi**2), "d_s": float(strange_diagonal),
        "lambda": 6*source.b/8, "f": source.meet,
    }


def light_block():
    """Real symmetric rest mass squared in the ordered basis (u,d,s), M=1."""
    p = light_parameters()
    v = np.sqrt([p["c"], p["c"], p["f"]/p["c"]])
    return np.diag([p["p2"], p["p2"], p["d_s"]]) + p["lambda"]*np.outer(v, v)


def endpoint_currents():
    """Columns [E_du,E_ud] and [E_su,E_us] in the neutral basis; norm squared 2."""
    return np.array([[-1., -1.], [1., 0.], [0., 1.]])


def positive_sqrt(matrix):
    """Positive matrix square root by Newton iteration from a scalar identity."""
    n = matrix.rows
    root = mp.sqrt(mp.norm(matrix))*mp.eye(n)
    for _ in range(60):
        updated = (root + (root**-1)*matrix)/2
        root = (updated + updated.T)/2
        if mp.norm(root*root-matrix) < 100*mp.eps:
            return root
    raise ArithmeticError("positive-square-root iteration did not converge")


def probability_moments(matrix, current):
    """Seven even derivatives of the return probability, calculated in end space."""
    energy = positive_sqrt(matrix)
    b = current/mp.norm(current)
    y = b*b.T
    commutator_power = y.copy()
    moments = []
    for order in range(7):
        moments.append((b.T*commutator_power*b)[0])
        if order < 6:
            derivative = energy*commutator_power - commutator_power*energy
            commutator_power = energy*derivative - derivative*energy
    return moments


def invert_probability(moments, protected_energy, protected_probability):
    """Recover gaps, weights and oriented levels of this three-simple-pole return."""
    # Shifting by one derivative removes the static atom at squared gap zero.
    h0 = mp.matrix([[moments[i+j+1] for j in range(3)] for i in range(3)])
    h1 = mp.matrix([[moments[i+j+2] for j in range(3)] for i in range(3)])
    inv_cholesky = mp.cholesky(h0)**-1
    symmetric = inv_cholesky*h1*inv_cholesky.T
    gaps2 = list(mp.eigsy((symmetric+symmetric.T)/2, eigvals_only=True))
    if min(gaps2) <= 0:
        raise ArithmeticError("three positive gap squares required")
    vandermonde = mp.matrix([[x**(i+1) for x in gaps2] for i in range(3)])
    weights = list(mp.lu_solve(vandermonde, mp.matrix(moments[1:4])))
    gaps = [mp.sqrt(x) for x in gaps2]
    tolerance = mp.mpf("1e-40")
    assert abs(gaps[2]-gaps[1]-gaps[0]) < tolerance
    assert min(weights) > 0
    # The largest gap joins the endpoints. Try the two reflected assignments;
    # the protected light state has precisely one quarter of this current.
    fits = []
    for first, second in [(0, 1), (1, 0)]:
        p0 = mp.sqrt(weights[first]*weights[2]/(2*weights[second]))
        p1 = weights[first]/(2*p0)
        p2 = weights[2]/(2*p0)
        if abs(p0-protected_probability) < tolerance:
            fits.append(([protected_energy, protected_energy+gaps[first],
                          protected_energy+gaps[2]], [p0, p1, p2]))
    if len(fits) != 1:
        raise ArithmeticError("the protected current does not fix the reflection")
    energies, p = fits[0]
    static = 1-mp.fsum(weights)
    assert abs(mp.fsum(p)-1) < tolerance
    assert abs(static-mp.fsum(x*x for x in p)) < tolerance
    return energies, p, gaps, weights, static


def recover_light_probability(matrix):
    """Use one normalized physical s-u return. The d-u eigenvalue fixes the origin."""
    with mp.workdps(75):
        h = mp.matrix([[mp.mpf(float(x)) for x in row] for row in matrix])
        ud = mp.matrix([-1, 1, 0])/mp.sqrt(2)
        us = mp.matrix([-1, 0, 1])/mp.sqrt(2)
        p2 = (ud.T*h*ud)[0]
        assert mp.norm(h*ud-p2*ud) < mp.mpf("1e-60")
        moments = probability_moments(h, us)
        masses, probabilities, gaps, weights, static = invert_probability(
            moments, mp.sqrt(p2), (ud.T*us)[0]**2)
        return {
            "even_moments_orders_0_to_6": list(map(float, moments)),
            "nonzero_gaps_ascending": list(map(float, gaps)),
            "cosine_coefficients_in_that_order": list(map(float, weights)),
            "constant_term": float(static),
            "energies_over_M": list(map(float, masses)),
            "normalized_us_probabilities": list(map(float, probabilities)),
        }


def gamma_gamma_magnitudes(energy, eigenvectors):
    """Absorptive-width magnitudes at ONE common positive real E/M.

    Both laws take running E in the source, R345/CXJ4/the_one_2.py 5548--5587
    and 5622--5633. The outgoing real photons have one parity-odd spin-zero
    tensor. Their integrated Gram matrix consequently has rank one. Complex
    phase conventions and the dispersive part are not returned by this function.
    """
    if energy <= 0:
        raise ValueError("a common positive energy is required")
    isovector = np.array([1., -1., 0.])/sqrt(2)
    nonstrange = np.array([1., 1., 0.])/sqrt(2)
    legs = (np.outer(isovector, isovector) + sqrt(source.slope)*np.outer(nonstrange, nonstrange)
            + np.diag([0., 0., sqrt(source.lam/source.nfull["s"])]))
    charge_squared = np.array([source.charges[q]**2 for q in "uds"])
    photon_source = legs @ (3*sqrt(2)*charge_squared)
    amplitudes = eigenvectors.T @ photon_source
    light = source.alpha**2*energy**3*amplitudes**2/(64*pi**3*source.f_pi2)
    heavy = [source.gg_head(energy, q) for q in "cb"]
    diagonal = np.r_[light, heavy]
    moduli = np.sqrt(np.outer(diagonal, diagonal))
    return diagonal, moduli


def calculation():
    h = light_block()
    currents = endpoint_currents()
    # The probability calculation is complete before the comparison with direct
    # diagonalization. No mode or mass enters its double commutators.
    inverse = recover_light_probability(h)
    values, vectors = np.linalg.eigh(h)
    energy = np.sqrt(values)
    residuals = [
        (currents.T @ u[:, None]) @ (u[None, :] @ currents) for u in vectors.T
    ]
    assert np.allclose(sum(residuals), currents.T @ currents)
    assert np.allclose(energy, inverse["energies_over_M"], atol=5e-14, rtol=0)
    assert np.allclose([r[1, 1]/2 for r in residuals], inverse["normalized_us_probabilities"])
    assert np.allclose([r[0, 0] for r in residuals], [2, 0, 0])
    assert np.allclose([r[0, 1] for r in residuals], [1, 0, 0])
    assert np.allclose(values, source.neutral_block()[0], atol=2e-14, rtol=0)
    c_ns = sqrt(2)*h[0, 2]
    assert abs(c_ns - 21/(16*sqrt(15))) < 2e-15
    diagonal, offdiag = gamma_gamma_magnitudes(energy[-1], vectors)
    own_shell = [gamma_gamma_magnitudes(e, vectors)[0][i] for i, e in enumerate(energy)]
    assert np.allclose(own_shell, source.gg_ride(), rtol=2e-13, atol=0.)
    assert np.linalg.matrix_rank(offdiag) == 1
    assert np.allclose(offdiag[:3, 3], 4*offdiag[:3, 4], atol=1e-18, rtol=0)
    # Remove floating point noise from the symmetry-protected zeros.
    cleaned = [np.where(abs(r) < 1e-13, 0, r).tolist() for r in residuals]
    return {
        "light_order": ["pi0", "eta", "eta_prime"],
        "source_coefficients_M_equals_one": light_parameters(),
        "H_over_M_squared_order_u_d_s": h.tolist(),
        "energies_over_M": energy.tolist(),
        "H_ns": c_ns, "twice_H_ns_lower_bound_on_squared_mass_gap": 2*c_ns,
        "sin_two_mixing_angle": 2*c_ns/(values[2]-values[1]),
        "residue_matrices_channels_ud_us": cleaned,
        "inverse_from_single_us_return_probability": inverse,
        "photon_order": ["pi0", "eta", "eta_prime", "eta_c", "eta_b"],
        "common_photon_energy_over_M": energy[-1],
        "gamma_gamma_diagonal_over_M": diagonal.tolist(),
        "gamma_gamma_absolute_matrix_over_M": offdiag.tolist(),
    }


if __name__ == "__main__":
    print(json.dumps(calculation(), indent=2))
