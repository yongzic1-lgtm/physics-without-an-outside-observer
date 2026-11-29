"""Dimensionless forms of the previously specified two-end open-channel readings.

The channel prescription is FORM_B (functions rho_count_zero, terminal,
dstar_opening, heavy_opening). The input is the solved finite b22 model.
"""

import numpy as np
from scipy.linalg import eig
from scipy.optimize import brentq


def continued_zero(base, self_energy):
    """Follow the zero of z^2 - base^2 - coupling * self_energy(z)."""
    z = complex(base)
    h = 1e-7 * base
    for coupling in np.arange(1, 9) / 8:
        for _ in range(80):
            residual = z*z - base*base - coupling*self_energy(z)
            derivative = 2*z - coupling*(self_energy(z+h)-self_energy(z-h))/(2*h)
            step = residual / derivative
            z -= step
            if abs(step) < 2e-15 * base:
                break
    assert abs(z*z-base*base-self_energy(z)) < 5e-13 * base*base
    return z


def momentum(energy, mass_a, mass_b):
    return np.sqrt(complex((energy**2-(mass_a+mass_b)**2)*(energy**2-(mass_a-mass_b)**2)))/(2*energy)


def terminal(c, basis, strength):
    """Face visit and conditional residue when one of the three equal lines is followed."""
    line = c["c_a"]
    face = c["F_st"]
    outer = c["L_st"]
    outside = face + outer
    walk = c["Bw"] * np.exp(-strength * c["T_a"])
    step = basis.u_step
    visit = step * walk[np.ix_(face, face)] + step**2 * walk[np.ix_(face, outer)] @ walk[np.ix_(outer, face)]
    pole = 1 / max(np.linalg.eigvals(visit).real)
    sector = np.arange(len(outside)) < len(face)
    matrix = (1+(pole-1)*sector[:, None]) * step * walk[np.ix_(outside, outside)]
    eigenvalues, left, right = eig(matrix, left=True, right=True)
    idx = np.argmax(eigenvalues.real)
    assert abs(eigenvalues[idx] - 1) < 1e-11
    left, right = left[:, idx].real, right[:, idx].real
    left /= left @ right
    clock = left @ (sector[:, None] * matrix) @ right
    keep = [i for i, p in enumerate(face) if not c["holds_"](basis.point(p), line)]
    return pole, (left[keep] @ right[keep])/(len(keep)*clock)


def open_readings(c, basis, matter, aligned, held, values):
    pi0, pic, face_root = (values[g] for g in ("G001", "G002", "G003"))
    alpha = held["al"]
    carrier = np.exp(-pi0**2/c["L_ans"][0])
    release = 2 / c["back_i"]

    def rho_count(charged):
        first, second = pic, pi0 if charged else pic

        def real_squared_error(count):
            k0 = momentum(count, first, second)
            def self_energy(z):
                k = momentum(z, first, second)
                width = release*carrier*k**3*(count/z)**2*(np.sinc(k/np.pi)/np.sinc(k0/np.pi))**2/(3*np.pi)
                return -1j*z*width
            return (continued_zero(count, self_energy)**2).real - face_root**2

        return brentq(real_squared_error, face_root, face_root*1.2, xtol=1e-15)

    charged_count, neutral_count = rho_count(True), rho_count(False)
    free_pole, free_residue = terminal(c, basis, 0)
    rider_pole, rider_residue = terminal(c, basis, held["S"][3])
    terminal_factor = rider_residue / free_residue * (rider_pole/free_pole)**-3
    d_base = aligned["one_holder"](3, 1)
    def d_self_energy(z):
        total = 0j
        for weight, first, second in ((2, values["G007"], pic), (1, values["G013"], pi0)):
            k = momentum(z, first, second)
            e_first = (z*z + first**2 - second**2)/(2*z)
            total += weight * k**3 * e_first / z
        return -1j*z*terminal_factor*release*carrier*total/(6*np.pi)

    # Column norms and projectors can be evaluated in any permutation of the three residual directions.
    columns = np.column_stack([np.kron(basis.gam[i], basis.I4) @ basis.Om for i in c["C3"]])
    volume = np.linalg.det((columns.conj().T @ columns).real/len(c["C3"]))**-0.5
    responses = 1 / np.linalg.eigvalsh(40*np.eye(3)-4*np.ones((3, 3)))
    residues = [(1+1/np.sqrt(1+4*q))/2 for q in responses]
    u = -basis.u_step
    weights = [1+4*u*u-u*(5-2*n) for n in (2, 4)]
    colour_factor = (weights[1]/weights[0]/c["n8"])**2
    assert abs(colour_factor - held["pC"]/c["n8"]) < 2e-14
    hadronic_factor = volume * sum(residues) * colour_factor
    triplet_weight = 3/4 * c["back_i"]
    mu_over_e, tau_over_mu = np.exp(matter[15:23].reshape(2, 4)[:, 2])
    leptons = np.array([1.0, mu_over_e, mu_over_e*tau_over_mu])/matter[6]

    def opened_vector(index, charge_squared):
        base = aligned["two_holders"](index, index)
        beam = 4*np.pi/3*alpha**2*charge_squared*triplet_weight
        flavours = 2 + (4/3 if base > 2*values["G007"] else 0)
        def self_energy(z):
            def lepton(mass):
                a = 2 * mass**2 / z**2
                return (1+a) * np.sqrt(1-2*a+0j)
            channels = sum(lepton(m) for m in leptons if base > 2*m) + flavours*lepton(leptons[1])
            return -1j*(hadronic_factor/(16*np.pi)*(1-4*neutral_count**2/z**2)**2.5 + z*beam*channels)
        return continued_zero(base, self_energy).real

    return {"G004":charged_count, "G014":continued_zero(d_base, d_self_energy).real,
            "G023":opened_vector(3, 4/9), "G027":opened_vector(4, 1/9)}
