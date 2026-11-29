"""Inclusive three-body decays of charged leptons in the long-wave V-A description.

Run python -B leptonic_returns.py [--out DIR] [--electron-mev VALUE]. The
dimensionless results use the adjacent finite-system solver. Only the conversion
to seconds needs an external energy unit. The default is the 2022 CODATA
electron rest energy, https://physics.nist.gov/cgi-bin/cuu/Value?mec2mev .

The source long article, SI equations chargedcurrent, neutralfullnorm and
muondecay, specifies the chiral current, accessible mixing and phase space.
The latter uses the Lorentz-invariant three-body continuum. Neutrino masses
are neglected in its kinematics, while their finite mixing is retained.
We identify g1/M^2 with the Fermi-theory coefficient G_F, as in the SI. The
three-channel continuum correction uses one-loop inclusive QED (virtual and real
photons, full charged-daughter mass) and the first finite-W term. It uses the
Fermi-theory G_F convention of Fael et al., equations (8)-(10). The common
conversion factor to their independent weak coefficient G_mu is recorded.
The tau comparison retains that order. For the absolute muon lifetime we also
evaluate two- and three-loop QED, keeping measured hadronic vacuum polarization
and the estimate of its next-order correction in separate rows. MuLan data
are used only in the final comparison. In this Fermi convention the common
finite-vector correction for muon decay is already absorbed into G_F.

Primary formulae:
  A. Arbuzov, equations (15)-(16), https://arxiv.org/pdf/hep-ph/0110047
  M. Fael, L. Mercolli and M. Passera, https://doi.org/10.1103/PhysRevD.88.093011
  A. Pak and A. Czarnecki, Appendix A, https://doi.org/10.1103/PhysRevD.78.114015
  T. van Ritbergen and R. Stuart, https://arxiv.org/pdf/hep-ph/9802341
  A. Eberhart et al., published version, https://doi.org/10.1103/l12j-mdsl
  V. Tishchenko et al. (MuLan), https://doi.org/10.1103/PhysRevD.87.052003
"""

import argparse
import csv
import math
import os
from pathlib import Path

for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[name] = "1"

import numpy as np
from scipy.integrate import quad
from scipy.special import spence, zeta

import b22_equations
from elementary_returns import lepton_angles
from mass_register import full_ratio
from mass_solver import upstream


HBAR_MEV_S = 6.62607015e-34 / (2 * math.pi * 1.602176634e-13)
CODATA_ELECTRON_MEV = 0.51099895069
CHANNELS = {"mu_e": (1, 0), "tau_e": (2, 0), "tau_mu": (2, 1)}


def phase_space(x):
    """Squared daughter/parent mass ratio x, with massless light neutrinos."""
    return 1 - 8*x + 8*x**3 - x**4 - 12*x*x*math.log(x)


def check_phase_integral(x, expected):
    # s = (p_daughter + p_parent-neutrino)^2 / m_parent^2. The spin trace
    # is 64 G_F^2 (P.p_antineutrino)(p_daughter.p_neutrino).
    def density(s):
        return 12 * (1-s)**2 * (s-x)**2 / s

    # Divide the integral near the logarithmic endpoint for the electron cases.
    splits = [x, math.sqrt(x), 1.]
    value = sum(quad(density, a, b, epsabs=2e-14, epsrel=2e-14)[0]
                for a, b in zip(splits, splits[1:]))
    assert math.isclose(value, expected, rel_tol=2e-13)


def finite_w_term(parent, daughter, w_mass):
    x = (daughter/parent)**2
    return 3/5*(parent/w_mass)**2*(1-x)**5/phase_space(x)


def qed_function(x):
    """Arbuzov F1(x): Gamma_1/Gamma_0(m_d=0) = alpha F1/(2 pi)."""
    t = math.sqrt(x)
    l = math.log(x)
    l1 = math.log1p(-x)
    zeta2 = math.pi**2 / 6
    # scipy.special.spence(z) = Li_2(1-z).
    dilog = lambda z: spence(1-z)
    half_terms = (3*zeta2 - 2*dilog(t) + 2*dilog(-t)
                  - l*(math.log1p(-t)-math.log1p(t)))
    return (
        (1-x*x)*(25/4-239*x/3+25*x*x/4)
        - x*l*(20+90*x-4*x*x/3+17*x**3/3)
        - x*x*l*l*(36+x*x)
        - (1-x*x)*(17/3-64*x/3+17*x*x/3)*l1
        + 4*(1+30*x*x+x**4)*l*l1
        + 6*(1+16*x*x+x**4)*(dilog(x)-zeta2)
        + 64*x*t*(1+x)*half_terms
    )


def muon_two_loop_coefficients(r):
    """Purely photonic, electron/pair, and closed-muon parts in MS at m_mu.

    These are the Abelian X_A, X_C and X_H of Pak and Czarnecki, Appendix A,
    including daughter-mass terms through r^5. The zero-mass coefficients
    agree with van Ritbergen and Stuart. At the physical r, discarded mass
    powers shift the radiative correction below 1e-14.
    """
    p = math.pi**2
    l = math.log(r)
    ln2 = math.log(2)
    z3, z5 = zeta(3), zeta(5)
    # Li_4(1/2) converges geometrically. This expression adds no input data.
    li4 = sum(0.5**k/k**4 for k in range(1, 64))
    massless = np.array([
        11047/2592-223*z3/36-515*p/81+53*p*ln2/6+67*p*p/720,
        -1009/288+8*z3/3+77*p/216,
        16987/576-64*z3/3-85*p/216,
    ])
    photonic = (
        (497*p/108-2089/8+86*z3-8*p*ln2+121*p*p/540-105*l-36*l*l)*r**2
        + (752/9-112*math.pi/3)*p*r**3
        + (16586/27-1139*p/24-795*z3/2+415*p*z3/3+13*p*ln2-96*li4
           -8*p*ln2**2-4*ln2**4-144*l**3
           -(19459/18+71*p/3-246*z3+60*p*ln2-40*p*p/3)*l
           -349*p*p/72+(99+4*p)*l*l+935*z5)*r**4
        + (67448/675-776*math.pi/15+160*l)*p*r**5
    )
    electronic = (
        -5*p*r/4+(145/3+16*p/3+52*l/3-8*l*l)*r**2
        +(569/36+64*l/3)*p*r**3
        +(196*z3+p/6-4483/36+44*l*l-32*l**3+(599/6+74*p/3)*l)*r**4
        +(50*l/3-172/9)*p*r**5
    )
    muonic = ((8*p/3-1198/45)*r**2
              +(156901877/2116800-11*p/18-64*z3-(186689/2520-20*p/3)*l)*r**4)
    finite = np.array([photonic, electronic, muonic])
    return massless, finite


def tau_vacuum_polarization(tau_over_mu):
    """Continuum tau-loop dispersion with the solved masses, no hadron data.

    Substitute t=4*(m_tau/m_mu)^2/z in van Ritbergen and Stuart Eq. (9).
    Equation (8) gives the kernel through z^-2; here z exceeds 1100.
    """
    threshold = 4*tau_over_mu**2
    def integrand(t):
        inverse_z = t/threshold
        log_z = math.log(threshold/t)
        kernel_over_t = (
            41/50-2*log_z/5
            + inverse_z*(4321/432-10*zeta(2)/3-97*log_z/36)
        ) / threshold
        return (1+t/2)*math.sqrt(1-t)*kernel_over_t/3
    return quad(integrand, 0, 1, epsabs=1e-14, epsrel=1e-12)[0]


def muon_precision(add, masses, alpha, g1, missing, whole_mev, electron_mev):
    """Separate the model and continuum QED terms from hadronic data and MuLan."""
    e, mu, tau = masses
    r = e/mu
    l_mass = -2*math.log(r)
    a = alpha/math.pi
    # Inverse charge conversion: both electron and muon are active. At mu=m_mu
    # only the electron contributes a one-loop log; each charged mass gives a
    # two-loop 15/16 threshold term. This expression suffices through order a^3
    # in the decay rate (Eberhart et al. Eq. 5 and references 80, 81).
    abar = a/(1-a*l_mass/3-a*a*(30/16+l_mass/4))
    add("muon matching", "mu_e", "inverse_alpha_bar_at_muon", 1/(math.pi*abar),
        "1", "two active leptons; Thomson coupling supplied by finite solver")
    add("muon matching", "mu_e", "G_F", g1/(whole_mev/1000)**2,
        "GeV^-2", "solved contact converted with the electron energy unit")
    q0 = phase_space(r*r)-1
    q1 = abar*qed_function(r*r)/2
    massless, finite = muon_two_loop_coefficients(r)
    exact_massless = (156815/5184-518*math.pi**2/81-895*zeta(3)/36
                      +53*math.pi**2*math.log(2)/6+67*math.pi**4/720)
    assert abs(sum(massless)-exact_massless) < 2e-14
    for channel, constant, increment in zip(("photons", "electron_loop_and_pairs", "muon_loop"),
                                            massless, finite):
        for tag, value in (("massless_daughter", constant), ("finite_daughter_minus_massless", increment)):
            add("muon two-loop QED", channel, tag, abar**2*value, "Gamma_0",
                "Pak-Czarnecki Appendix A; MS coupling at m_mu")
    tau_loop = tau_vacuum_polarization(tau/mu)
    q2_leptonic = abar**2*(sum(massless+finite)+tau_loop)
    add("muon two-loop QED", "tau_loop", "closed_tau_loop", abar**2*tau_loop,
        "Gamma_0", "leptonic dispersion kernel through inverse s squared")
    add("muon two-loop QED", "all", "finite_electron_mass_shift", abar**2*sum(finite),
        "Gamma_0", "already included in two-loop QED total")
    # Empirical e+e- to hadrons spectral integral, separate from the purely
    # leptonic prediction. Equivalent coefficients follow the published Eq. 16.
    q2_had = -0.0428*abar**2
    sigma_had2 = 0.0006*abar**2
    # Published Eq. 11, with one active electron and one active muon. The
    # purely photonic coefficient is numerical, with the authors' uncertainty.
    fermion3 = 2.109799281-0.01876788909-7.187551125-6.919459635-0.01288114148
    q3_leptonic = (fermion3-6.2)*abar**3
    sigma_qed3 = 1.6*abar**3
    q3_had = 27e-9
    sigma_had3 = 27e-9
    components = (
        ("F_minus_one", q0, "massive electron Born phase space"),
        ("QED_one_loop_MS", q1, "virtual and real photons with full daughter mass"),
        ("QED_two_loop", q2_leptonic, "photons, electrons, pairs, muons and virtual tau"),
        ("QED_three_loop", q3_leptonic, "published fermion terms and photonic approximation"),
        ("QED_three_loop_uncertainty", sigma_qed3, "photonic mass-expansion extrapolation"),
        ("hadronic_two_loop", q2_had, "external hadronic R(s) dispersion; published Eq. 16"),
        ("hadronic_two_loop_uncertainty", sigma_had2, "external spectral input"),
        ("hadronic_three_loop_estimate", q3_had, "published estimate; full spectra unavailable"),
        ("hadronic_three_loop_uncertainty", sigma_had3, "published 100 percent uncertainty"),
    )
    for name, term, provenance in components:
        add("muon inclusive correction", "mu_e", name, term, "Gamma_0", provenance)
    # Normalize once to the massless tree width. The inclusive factor below
    # already contains F(r^2), so multiplying by another F would double-count it.
    gamma0 = g1**2*mu**5*(1-missing[0])*(1-missing[1])/(192*math.pi**3)
    nnlo = q0+q1+q2_leptonic
    three = nnlo+q3_leptonic
    sigma_dq = math.sqrt(sigma_had2**2+sigma_qed3**2+sigma_had3**2)
    add("muon inclusive correction", "mu_e", "three_loop_total_uncertainty",
        sigma_dq, "Gamma_0", "published continuum terms conditional on the matching")
    hypotheses = (
        ("two-loop leptonic QED", nnlo),
        ("two-loop QED with external hadronic spectrum", nnlo+q2_had),
        ("three-loop leptonic QED", three),
        ("three-loop QED with external hadronic input and estimate", three+q2_had+q3_had),
    )
    for convention, total in hypotheses:
        width = gamma0*(1+total)
        lifetime = HBAR_MEV_S/(whole_mev*width)
        add("muon precision", "mu_e", "total_Delta_q", total, "1", convention)
        add("muon precision", "mu_e", "Gamma_over_M", width, "1", convention)
        add("muon precision", "mu_e", "partial_lifetime", lifetime, "s", convention)

    full = three+q2_had+q3_had
    lifetime = HBAR_MEV_S/(whole_mev*gamma0*(1+full))
    # MuLan direct lifetime is downstream of every model or continuum result.
    direct, sigma_direct = 2.1969803e-6, 2.2e-12
    add("external direct comparison", "mu_e", "MuLan_lifetime", direct, "s",
        "MuLan 2011 and 2013 primary measurement")
    add("external direct comparison", "mu_e", "MuLan_experimental_uncertainty",
        sigma_direct, "s", "experimental uncertainty alone")
    add("external direct comparison", "mu_e", "calculated_minus_MuLan", lifetime-direct, "s",
        "three-loop QED including external hadronic spectrum and estimate")
    add("external direct comparison", "mu_e", "relative_difference_from_MuLan",
        lifetime/direct-1, "1", "prediction uses finite g1 and lepton masses")
    add("muon precision", "mu_e", "continuum_correction_uncertainty_in_lifetime",
        lifetime*sigma_dq/(1+full), "s", "QED and hadronic terms only")
    if electron_mev == CODATA_ELECTRON_MEV:
        add("muon precision", "mu_e", "SI_energy_calibration_uncertainty_in_lifetime",
            lifetime*0.00000000016/electron_mev, "s", "CODATA 2022 electron energy only")
    return lifetime


def finite_inputs():
    model = b22_equations.two_systems(0, 1, 1j, joint=True)
    _, matter, weak, neutral, _, laws = upstream(model)
    _, whole = full_ratio(model, matter)
    gaps = np.exp(matter[15:23].reshape(2, 4)[:, model["d_one"]])
    masses = np.array([1., gaps[0], gaps.prod()]) / float(whole)
    g1, alpha = np.exp(laws[[model["d_unit"], model["d_one"]]])
    assert math.isclose(g1, 1/(math.sqrt(2)*math.exp(2*weak[7])), rel_tol=2e-14)
    w_mass = math.exp(weak[8]) / math.sqrt(weak[3])
    heavy = math.exp(neutral[0])
    light = np.array([0., math.exp(neutral[3]), math.exp(neutral[2])])
    assert heavy > masses[2] and 2*max(light) < masses[1]-masses[0]

    # |U_ei|^2 follows from the first row of the specified rotation.
    # The last row of R23(pi/4) R12(arcsin(sqrt(b))) is untouched by R12_l.
    s12, s13, s23, _, _ = lepton_angles(model)
    e_row = np.array([(1-s12)*(1-s13), s12*(1-s13), s13])
    b = model["g7"]
    tau_row = np.array([b/2, (1-b)/2, 1/2])
    overlaps = np.array([e_row, 1-e_row-tau_row, tau_row])
    assert np.all(overlaps >= 0)
    assert np.allclose(overlaps.sum(axis=1), 1, rtol=0, atol=2e-15)
    assert math.isclose(overlaps[1, 2], s23*(1-s13), rel_tol=2e-14)
    # Evaluate the tiny unobserved current weight directly, before subtracting it.
    missing = overlaps @ (light / (heavy + 2*light))
    return masses, g1, alpha, w_mass, light, missing


def results(electron_mev):
    masses, g1, alpha, w_mass, light, missing = finite_inputs()
    whole_mev = electron_mev / masses[0]
    rows = []

    def add(sector, channel, quantity, value, units, convention):
        rows.append(dict(sector=sector, channel=channel, quantity=quantity,
                         value=format(value, ".15g"), unit=units, convention=convention))

    add("input", "all", "weak_contact_g1", g1, "1", "G_F times whole energy squared")
    add("input", "all", "alpha", alpha, "1", "infrared electromagnetic coupling")
    add("input", "all", "W_mass", w_mass, "M", "finite-system weak contact")
    add("unit", "all", "electron_energy", electron_mev, "MeV", "external SI conversion")
    add("unit", "all", "whole_energy", whole_mev, "MeV", "electron energy times solved ratio")
    for i, lepton in enumerate(("e", "mu", "tau")):
        add("input", lepton, "mass", masses[i], "M", "charged-lepton rest coordinate")
        add("mixing", lepton, "inaccessible_current_weight", missing[i], "1",
            "sum over heavy companions outside decay phase space")
    # Charge conservation requires an outgoing charged member. Check every
    # candidate against the (least possible) two-neutrino threshold.
    allowed = {(i, j) for i, p in enumerate(masses) for j, m in enumerate(masses)
               if p > m + 2*min(light)}
    assert allowed == set(CHANNELS.values())
    add("width", "e_to_lighter_lepton", "Gamma_over_M", 0., "1",
        "empty charged-daughter phase space")
    # These verification points, including the published finite-mass two-loop
    # test case, exercise the continuum functions independently of the solver.
    assert math.isclose(qed_function(1e-18), 25/4-math.pi**2, abs_tol=2e-14)
    assert abs(qed_function(2.34e-5) + 3.6152) < 0.0001
    assert abs(qed_function(3.54e-3) + 3.3367) < 0.0004
    assert abs(sum(muon_two_loop_coefficients(0.00483633169)[1])+0.079159704) < 1e-8
    assert abs(tau_vacuum_polarization(math.sqrt(282.9))+0.00058) < 1e-5

    tree, corrected = {}, {}
    dw_mu = finite_w_term(masses[1], masses[0], w_mass)
    for channel, (parent, daughter) in CHANNELS.items():
        p, m = masses[parent], masses[daughter]
        x = (m/p)**2
        f = phase_space(x)
        check_phase_integral(x, f)
        # Factors n_parent*n_daughter sum all mutually orthogonal light returns.
        lost = missing[parent] + missing[daughter] - missing[parent]*missing[daughter]
        dw = finite_w_term(p, m, w_mass)
        dq = alpha/(2*math.pi)*qed_function(x)/f
        tree[channel] = (1-lost)*g1**2*p**5*f/(192*math.pi**3)
        corrected[channel] = tree[channel]*(1+dq)*(1+dw)/(1+dw_mu)
        add("kinematics", channel, "phase_space_F", f, "1", "massive charged daughter")
        add("kinematics", channel, "largest_light_neutrino_mass_squared_over_parent_squared",
            (max(light)/p)**2, "1", "scale neglected in the massless-neutrino phase space")
        add("mixing", channel, "inaccessible_current_pair_weight", lost, "1",
            "one minus the product of accessible row norms")
        add("correction", channel, "delta_QED", dq, "1", "one-loop photon-inclusive")
        add("correction", channel, "delta_W", dw, "1", "first propagator order before G_F convention")
    add("correction", "all", "G_mu_squared_over_G_F_squared", 1/(1+dw_mu), "1",
        "common conversion of Fael et al. Eq. 9")

    for approximation, rates in (("V-A contact tree", tree),
                                 ("one-loop QED and leading relative W correction", corrected)):
        tau_leptonic = rates["tau_e"] + rates["tau_mu"]
        for channel, gamma in {**rates, "tau_e+tau_mu": tau_leptonic}.items():
            add("width", channel, "Gamma_over_M", gamma, "1", approximation)
            add("inverse width", channel, "M_times_partial_lifetime_over_hbar",
                1/gamma, "1", approximation)
            add("inverse width", channel, "partial_lifetime",
                HBAR_MEV_S/(whole_mev*gamma), "s", approximation)
        for numerator, denominator in (("tau_mu", "mu_e"), ("tau_e", "mu_e"), ("tau_mu", "tau_e")):
            add("width ratio", numerator+"/"+denominator, "Gamma_numerator_over_denominator",
                rates[numerator]/rates[denominator], "1", approximation)
        for channel in ("tau_e", "tau_mu"):
            add("conditional fraction", channel, "fraction_of_tau_e_plus_tau_mu",
                rates[channel]/tau_leptonic, "1", approximation)
    lifetime = muon_precision(add, masses, alpha, g1, missing, whole_mev, electron_mev)
    # Rewriting the same matched coefficient in the explicit-W description
    # leaves the lifetime invariant. Assigning the *same numerical g1* to the
    # other coefficient is a distinct matching hypothesis.
    as_gmu = g1/math.sqrt(1+dw_mu)
    assert math.isclose(as_gmu**2*(1+dw_mu),g1**2,rel_tol=3e-16)
    add("muon matching", "mu_e", "equivalent_G_mu_times_M_squared", as_gmu,
        "1", "physical match g1=G_F M^2 expressed with explicit W propagator")
    add("alternative matching", "mu_e", "partial_lifetime", lifetime/(1+dw_mu), "s",
        "different hypothesis g1=G_mu M^2 at the same numeric g1")
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--electron-mev", type=float, default=CODATA_ELECTRON_MEV)
    args = parser.parse_args()
    if not math.isfinite(args.electron_mev) or args.electron_mev <= 0:
        parser.error("the electron energy unit must be finite and positive")
    table = results(args.electron_mev)
    args.out.mkdir(parents=True, exist_ok=True)
    with (args.out/"leptonic_returns.csv").open("w", encoding="utf-8", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=table[0].keys())
        writer.writeheader()
        writer.writerows(table)
    print(f"{len(table)} lepton inputs, partial widths, inverse widths and ratios checked")
