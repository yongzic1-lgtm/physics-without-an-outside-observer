"""Reproduce the numerical comparisons in si_measurements.tex.

Run python compare.py. Uses NumPy, the only third-party dependency of verify.py.
Finite values are calculated from verify.py without loading observed constants.
Parentheses in the paper represent one standard uncertainty.
"""
from contextlib import redirect_stdout
from decimal import Decimal, localcontext
from io import StringIO
from itertools import combinations

import numpy as np

import verify


D = Decimal
PI = D("3.141592653589793238462643383279502884197169399375105820974944592307816406286")
C = D("299792458")
H = D("6.62607015e-34")
JOULES_PER_GEV = D("1.602176634e-10")

# Eberhart et al., https://doi.org/10.1103/l12j-mdsl (17 November 2026).
FERMI, U_FERMI = D("1.16637860e-5"), D("0.00000059e-5")  # GeV^-2
# CODATA 2022, https://doi.org/10.1103/RevModPhys.97.025002
PROTON_GEV, U_PROTON_GEV = D("0.93827208943"), D("0.00000000029")
ELECTRON_GEV, U_ELECTRON_GEV = D("0.00051099895069"), D("0.00000000000016")
R_CODATA, U_R_CODATA = D("1836.152673426"), D("0.000000032")
INVERSE_ALPHA_CODATA = "137.035999177"
# Alighanbari et al., https://doi.org/10.1038/s41586-025-09306-2 (Table 3, LSA 1).
R_MOLECULAR, U_R_MOLECULAR = D("1836.152673414"), D("0.000000047")
# Each recoil or magnetic-moment paper reports an inferred value of 1/alpha.
INVERSE_ALPHA = (
    ("CODATA 2022", INVERSE_ALPHA_CODATA, "0.000000021"),
    ("Cs recoil (2018)", "137.035999046", "0.000000027"),  # 10.1126/science.aap7706
    ("Rb recoil (2020)", "137.035999206", "0.000000011"),   # 10.1038/s41586-020-2964-7
    ("Electron moment (2023)", "137.035999166", "0.000000015"),  # 10.1103/PhysRevLett.130.071801
    ("Same moment reanalysed (2025)", "137.035999163", "0.000000015"),  # 10.1016/j.physrep.2025.08.002
)
# SI units, in the order of the supplementary table.
GRAVITY = (
    ("CODATA 2022", "6.67430e-11", "0.00015e-11"),
    ("NIST 2026", "6.67387e-11", "0.00038e-11"),  # 10.1088/1681-7575/ae570f (journal result)
    ("BIPM 2014", "6.67554e-11", "0.00016e-11"),  # 10.1103/PhysRevLett.113.039901 (erratum)
)


def combined(a, b):
    """Standard uncertainty of a sum or difference of uncorrelated inputs."""
    return (a*a+b*b).sqrt()


def charged_return_at(transmission):
    """Rest ratio and its derivative in log t with the binding pole recomputed."""
    a = 1/(19*transmission)
    lo, hi = -a**5-7*a**6/16, -a**5
    for _ in range(220):
        shift = (lo+hi)/2
        green = (3/(4-shift)+1/(8-shift))/2
        if shift+a**5+a**6*green > 0:
            hi = shift
        else:
            lo = shift
    shift = (lo+hi)/2
    green = (3/(4-shift)+1/(8-shift))/2
    green_prime = (3/(4-shift)**2+1/(8-shift)**2)/2
    slope = -D(1)/6+(5*a**5+6*a**6*green)/(1+a**6*green_prime)
    return 1836-transmission.ln()/6+shift, slope


def electromagnetic_from_mass(ratio, drift, shift):
    """Return inverse alpha at the specified rest ratio and the slope d(1/alpha)/dR."""
    count = (5*(ratio-drift-shift)-4)/31
    agreement = D(9)/250
    rate = agreement/16
    separations = [D(j-i) for i,j in combinations((0,1,2,3,19),2)]
    forward = sum((rate*t/4).exp() for t in separations)
    backward = sum((-rate*t/4).exp() for t in separations)
    overlap = (10/(forward*backward).sqrt())**3
    numerator = rate*overlap

    # Sum the repeated histories of S4. The omitted terms are below 10^-85
    # because every first return requires at least four steps.
    root = overlap.sqrt()
    end_and_history = D(1)
    for j in range(1,37):
        z = 4*(root/4)**j
        if j % 2:
            end_and_history += z**4/(16-3*z*z)
        else:
            end_and_history += verify.ordinary((-1)**(j//2)*z)

    norm = count+end_and_history
    history_factor = 1-numerator/norm
    share = count/(count+4)
    inverse = (5/agreement) * share * history_factor
    derivative = (5/agreement)*(5/D(31))*(
        4*history_factor/(count+4)**2 + share*numerator/norm**2)
    return inverse, derivative


def hydrogen_molecular_line(rest_ratio, inverse_alpha, binding_shift):
    """Evaluate the spin-averaged H2+ (v,N)=(1,0)->(3,2) line in kHz."""
    # Alighanbari et al., doi:10.1038/s41586-025-09306-2, Methods,
    # "Ab initio theory of f_spin-avg". All frequency terms use CODATA 2022.
    nonrelativistic = D("124485554550.71")
    other = D("0.54")  # muon and hadron vacuum polarization
    alpha_power_terms = {
        2: D("2002698.73"),
        3: D("-521345.53"),
        4: D("-3689.05"),
        5: D("228.67"),
        6: D("-1.62"),
    }
    reference = nonrelativistic + sum(alpha_power_terms.values()) + other
    mass_slope = D("-0.43976") * reference / R_CODATA
    mass_change = mass_slope * (rest_ratio - R_CODATA)
    binding_change = mass_slope * binding_shift
    alpha_ratio = D(INVERSE_ALPHA_CODATA) / inverse_alpha
    alpha_change = sum(term * (alpha_ratio**order - 1)
                       for order, term in alpha_power_terms.items())
    alpha_slope = sum(order * term for order, term in alpha_power_terms.items())
    frequency = reference + mass_change + alpha_change

    print(f"  H2+ (v,N)=(1,0)->(3,2), reference frequency: {reference:.2f} kHz")
    print(f"    Displayed powers of alpha: sum(n*f_n)={alpha_slope:.2f} kHz")
    print(f"    Substituting R0 and g2: {mass_change:+.6f} and {alpha_change:+.9f} kHz")
    print(f"    Binding at fixed count and transmission: {binding_change:+.3f} kHz")
    print(f"    Calculated line: {frequency:.1f} kHz; published molecular QED uncertainty 1.0 kHz")
    print("    Measured line: 124487032442.73 +/- 0.95 kHz (also used for the molecular mass ratio)")


def aleph_four_jets(strong):
    """ALEPH Sect. 6.5. Report colour ratios alone and the joint fit at m_Z."""
    stat = np.array([.0003,.06,.02])
    syst = np.array([.0014,.09,.07])
    stat_corr = np.array([[1,-.85,-.45],[-.85,1,.84],[-.45,.84,1]])
    syst_corr = np.array([[1,-.74,.83],[-.74,1,-.33],[.83,-.33,1]])
    covariance = stat_corr*np.outer(stat,stat) + syst_corr*np.outer(syst,syst)
    measurements = np.array([.0255,2.17,.37])
    theory = np.array([float(strong)*(4/3)/(2*np.pi),9/4,3/8])
    residual = theory-measurements
    colours = residual[1:]@np.linalg.solve(covariance[1:,1:],residual[1:])
    joint = residual@np.linalg.solve(covariance,residual)
    print(f"  ALEPH, colour ratios only: chi2={colours:.6f}/2; "
          f"with eta(m_Z)={theory[0]:.8f}: chi2={joint:.6f}/3 (same data)")


def finite_solution():
    # The functions in verify.py also print their separate intrinsic checks.
    with redirect_stdout(StringIO()):
        _, targets, signs, adjacency = verify.graph()
        counts = verify.counts(targets)
        g0, g1, alpha_inv, g3 = verify.fields(counts)
        ordinary_signs = np.ones_like(signs)
        ordinary = verify.flag_matrix(targets, ordinary_signs)
        signed = verify.flag_matrix(targets, signs)
        kernel = verify.endpoint_kernel(ordinary, targets, ordinary_signs)
        signed_kernel = verify.endpoint_kernel(signed, targets, signs)
        r0 = verify.charged_pole(adjacency, targets, kernel, signed_kernel, counts[-1])
    return g0, g1, alpha_inv, g3, r0


def gravity_archive(g_model, u_g_model, report=True):
    """Test a specified G against all 16 CODATA 2022 inputs.

    Both arguments are in SI units. The uncertainty of the single model input
    is shared across residuals. The measurements and correlations are from Table XXX of
    https://physics.nist.gov/cuu/pdf/JPCRD2022CODATA.pdf . The 3.9 multiplier
    is CODATA's convention for the gravity data, described in Section XV.A.
    """
    # Published values and original standard uncertainties, in units of 10^-11 SI.
    data = (
        ('NIST-82',  6.67248,  .00043),  ('TR&D-96',  6.6729,   .0005),
        ('LANL-97',  6.67398,  .00070),  ('UWash-00', 6.674255, .000092),
        ('BIPM-01',  6.67559,  .00027),  ('UWup-02',  6.67422,  .00098),
        ('MSL-03',   6.67387,  .00027),  ('HUST-05',  6.67222,  .00087),
        ('UZur-06',  6.67425,  .00012),  ('HUST-09',  6.67349,  .00018),
        ('BIPM-14',  6.67554,  .00016),  ('LENS-14',  6.67191,  .00099),
        ('UCI-14',   6.67435,  .00013),  ('HUSTT-18', 6.674184, .000078),
        ('HUSTA-18', 6.674484, .000077), ('JILA-18',  6.67260,  .00025),
    )
    names, values, errors = zip(*data)
    values, errors = np.asarray(values), np.asarray(errors)
    covariance = np.diag(errors**2)
    for a, b, rho in (('NIST-82','LANL-97',.351), ('HUST-05','HUST-09',.134),
                      ('HUST-09','HUSTT-18',.068)):
        i, j = names.index(a), names.index(b)
        covariance[i,j] = covariance[j,i] = rho*errors[i]*errors[j]
    prediction, uncertainty = float(g_model)*1e11, float(u_g_model)*1e11
    ones = np.ones(len(data))
    pulls = (prediction-values)/np.hypot(errors,uncertainty)
    summaries = []
    for scale in (1.0,3.9):
        measurement_cov = scale**2*covariance
        weights = np.linalg.solve(measurement_cov,ones)
        mean = weights@values/weights.sum()
        u_mean = 1/np.sqrt(weights.sum())
        fit_residual = values-mean
        fit = fit_residual@np.linalg.solve(measurement_cov,fit_residual)
        fixed_residual = values-prediction
        fixed_cov = measurement_cov + uncertainty**2*np.outer(ones,ones)
        fixed = fixed_residual@np.linalg.solve(fixed_cov,fixed_residual)
        delta = fixed-fit
        assert np.isclose(delta, ((mean-prediction)/np.hypot(u_mean,uncertainty))**2,
                          rtol=1e-8, atol=1e-10)
        summaries.append(dict(scale=scale, mean=mean, u_mean=u_mean, free_chi2=fit,
                              fixed_chi2=fixed, delta_chi2=delta))
        if report:
            print(f'  Gravity archive, x{scale:g}: free chi2={fit:.5f}/15, '
                  f'fixed chi2={fixed:.5f}/16, difference={delta:.7f}')
    if report:
        for name in ('BIPM-14','JILA-18'):
            print(f'  {name}: original signed pull (model minus datum) {pulls[names.index(name)]:+.4f}')
    return data, dict(zip(names,pulls)), summaries


def main():
    g0, g1, alpha_inv, g3, r0 = finite_solution()
    t = D(2)/5
    b = D(295)/296
    s_star = r0-D(1836)+t.ln()/6
    q0 = g0/g1
    # With G and hbar in SI, Q = G / (factor * f_mu[GeV^-2]).
    factor = (H/(2*PI))*C**5/JOULES_PER_GEV**2
    g_pred = q0*factor*FERMI
    u_g_pred = g_pred*U_FERMI/FERMI
    energy = (g1/FERMI).sqrt()
    u_energy = energy*U_FERMI/(2*FERMI)

    print(f"Finite solution: g0={g0:.16E}, g1={g1:.16E}, 1/g2={alpha_inv:.16f}, g3={g3:.16f}")
    print(f"Charged pole s*={s_star:.21f}, rest ratio R0={r0:.19f}, Q0={q0:.16E}")
    print("Residuals are (calculation minus reference) / combined standard uncertainty.")
    print("\nElectromagnetic and strong couplings")
    for name, central, uncertainty in INVERSE_ALPHA:
        pull = (alpha_inv-D(central))/D(uncertainty)
        print(f"  {name}: {central} +/- {uncertainty}, residual {pull:+.6f}")
    # PDG 2026 QCD review, Eq. (9.25), https://pdg.lbl.gov/2026/reviews/rpp2026-rev-qcd.pdf
    strong, u_strong = D("0.1180"), D("0.0009")
    print(f"  Five-flavour MS-bar at m_Z: {strong} +/- {u_strong}, tree-level residual {(g3-strong)/u_strong:+.6f}")
    # Peter, doi:10.1016/S0550-3213(97)00373-8, Eqs. (42) and (44).
    # At five massless flavours a1=43/9 and beta0=23/3.
    a1, beta0 = D(43)/9, D(23)/3
    euler_gamma = D("0.577215664901532860606512090082402431")
    one_loop = strong**2 / (4*PI)
    momentum_correction = one_loop * a1
    position_correction = one_loop * (a1 + 2*beta0*euler_gamma)
    print(f"  One-loop potential corrections: momentum |q|=mu {momentum_correction:+.7f}, "
          f"position mu*r=1 {position_correction:+.7f}")

    lattice, u_lattice = D("0.11876"), D("0.00058")  # ALPHA, 10.1038/s41586-026-10339-4
    print(f"  Lattice at the same scale and in the same scheme: {lattice} +/- {u_lattice}, "
          f"residual {(g3-lattice)/u_lattice:+.6f}")
    aleph_four_jets(g3)

    print("\nCommon energy scale and mass ratios")
    print(f"  Muon-lifetime f_mu [GeV^-2]: {FERMI} +/- {U_FERMI}")
    e_pull = (energy-PROTON_GEV)/combined(u_energy, U_PROTON_GEV)
    print(f"  Energy [GeV]: {energy:.14f} +/- {u_energy:.6E}, residual against proton energy {e_pull:+.6f}")
    r_fermi = energy/ELECTRON_GEV
    u_r_fermi = r_fermi*combined(u_energy/energy, U_ELECTRON_GEV/ELECTRON_GEV)
    print(f"  From f_mu in electron rest-energy units: R_F={r_fermi:.12f} +/- {u_r_fermi:.9f}")
    # Use the full system at both ends. The muon mass and rate correction are PRL
    # 137, 211801 (2026), Eqs. (4), (18). hbar below is in GeV ps.
    f_charged = g1/(r0*ELECTRON_GEV)**2
    u_f_charged = 2*f_charged*U_ELECTRON_GEV/ELECTRON_GEV
    g_charged = g0*factor/(r0*ELECTRON_GEV)**2
    u_g_charged = 2*g_charged*U_ELECTRON_GEV/ELECTRON_GEV
    assert abs(g_charged/(factor*f_charged)-q0) < D("1e-100")
    assert abs(charged_return_at(t)[0]-r0) < D("1e-64")
    charged_energy = r0*ELECTRON_GEV
    print(f"  Full rest energy [GeV]: {charged_energy:.14f} +/- {r0*U_ELECTRON_GEV:.5E}")
    print(f"  Gravity and contact in turn units: {g0/r0**2:.15E}, {g1/r0**2:.15E}")
    print(f"  G from the full source [SI]: {g_charged:.14E} +/- {u_g_charged:.7E}")
    strength_ratio = FERMI/f_charged
    u_strength_ratio = strength_ratio*combined(U_FERMI/FERMI, u_f_charged/f_charged)
    print(f"  Observed weak strength in full-source units / g1: "
          f"{strength_ratio:.12f} +/- {u_strength_ratio:.8E}")
    muon, u_muon = D("0.1056583755"), D("0.0000000023")
    correction, u_correction = D("-0.004384700"), D("0.000000034")
    hbar_gev_ps = H*D("1e12")/(2*PI*JOULES_PER_GEV)
    lifetime = 192*PI**3*hbar_gev_ps/(f_charged**2*muon**5*(1+correction))
    u_lifetime = lifetime*combined(combined(2*u_f_charged/f_charged, 5*u_muon/muon),
                                    u_correction/(1+correction))
    print(f"  Weak coefficient from the charged pole: {f_charged:.14E} "
          f"+/- {u_f_charged:.3E} [GeV^-2]")
    print(f"  Positive-muon lifetime from this coefficient: {lifetime:.5f} "
          f"+/- {u_lifetime:.5f} [ps, propagated input uncertainties]")
    hydrogen_molecular_line(r0, alpha_inv, s_star)
    drift = -t.ln()/6
    molecular_drift = R_MOLECULAR - 1836 - s_star
    print(f"  Molecular drift / calculated logarithmic drift: {molecular_drift/drift:.12f} "
          f"+/- {U_R_MOLECULAR/drift:.9f}")
    for name, ratio, error in (("CODATA 2022", R_CODATA, U_R_CODATA), ("H2+ LSA 1", R_MOLECULAR, U_R_MOLECULAR)):
        print(f"  {name} m_p/m_e: {ratio} +/- {error}, residual {(r0-ratio)/error:+.6f}")

    phase, phase_slope = electromagnetic_from_mass(R_MOLECULAR,drift,s_star)
    u_phase = phase_slope*U_R_MOLECULAR
    no_binding, _ = electromagnetic_from_mass(R_MOLECULAR,drift,D(0))
    assert abs(electromagnetic_from_mass(r0,drift,s_star)[0]-alpha_inv) < D("1e-64")
    print(f"  From the H2+ mass ratio: 1/alpha={phase:.14f} +/- {u_phase:.5E}; "
          f"change due to the binding shift {phase-no_binding:+.5E}")
    for name, value, error in INVERSE_ALPHA[1:4]:  # three original experimental determinations
        difference = phase-D(value)
        error = D(error)
        pull = difference/combined(error,u_phase)
        bounds = sorted((difference/(error+u_phase),difference/abs(error-u_phase)))
        print(f"    {name}: {pull:+.5f}; any correlation [{bounds[0]:+.5f}, {bounds[1]:+.5f}]")

    print("\nGravity and the joint field and binding-pole comparison")
    print(f"  From f_mu and Q0: G={g_pred:.14E} +/- {u_g_pred:.8E} [m^3 kg^-1 s^-2]")
    gravity_archive(g_pred, u_g_pred)
    _, _, full_stats = gravity_archive(g_charged, u_g_charged, report=False)
    for row in full_stats:
        print(f"  Full-source G, x{row['scale']:g}: fixed chi2={row['fixed_chi2']:.6f}/16, "
              f"difference from fitted G={row['delta_chi2']:.7f}")
    for name, central, uncertainty in GRAVITY:
        g, ug = D(central), D(uncertainty)
        q = g/(factor*FERMI)
        r_gravity = (g0*factor/g).sqrt()/ELECTRON_GEV
        u_r_gravity = r_gravity*combined(ug/(2*g), U_ELECTRON_GEV/ELECTRON_GEV)
        assert abs((r_gravity/r_fermi)**2-q0/q) < D("1e-65")
        rel_q = combined(ug/g, U_FERMI/FERMI)
        t_from_field = ((q*g1/b**18).ln()/96).exp()
        r, slope = charged_return_at(t_from_field)
        ur = abs(slope)*rel_q/96
        d_g = (g_pred-g)/combined(u_g_pred, ug)
        d_r = (r-R_CODATA)/combined(ur, U_R_CODATA)
        print(f"  {name}: G={central} +/- {uncertainty}, Q={q:.13E} +/- {q*rel_q:.6E}")
        print(f"    From G in electron rest-energy units: R_G={r_gravity:.10f} +/- {u_r_gravity:.9f}")
        print(f"    d_G={d_g:+.6f}, R(Q)={r:.13f} +/- {ur:.7E}, d_R={d_r:+.6f}")
        assert abs(t_from_field**96*b**18/g1-q) < D("1e-95")

    log_t = t.ln()
    for _ in range(5):
        trial, slope = charged_return_at(log_t.exp())
        log_t -= (trial-R_CODATA)/slope
    trial, slope = charged_return_at(log_t.exp())
    assert abs(trial-R_CODATA) < D("1e-64")
    q_from_mass = b**18/g1*(96*log_t).exp()
    u_q_mass = q_from_mass*abs(96/slope)*U_R_CODATA
    g_from_mass = factor*FERMI*q_from_mass
    from_r = g_from_mass*u_q_mass/q_from_mass
    from_fermi = g_from_mass*U_FERMI/FERMI
    print(f"  From CODATA m_p/m_e: Q={q_from_mass:.13E} +/- {u_q_mass:.6E}")
    print(f"  Adding f_mu: G={g_from_mass:.14E} +/- {combined(from_r,from_fermi):.8E} [SI]")
    print(f"    Standard uncertainty from mass ratio {from_r:.7E}, from f_mu {from_fermi:.7E} [SI]")
    print("\nData dependencies: the energy scale, inferred G and each measured Q share f_mu.")
    print("R_F and R_G share the electron rest energy, which cancels in their ratio.")
    print("The two residuals in each gravity row reuse its G. The BIPM result enters CODATA and NIST reused the BIPM balance.")
    print("The electron-moment extractions reuse the same measurement. Recoil and magnetic-moment data enter CODATA.")
    print("Earlier HD+ data enter the CODATA mass ratio. The proton mass ratio was known during model development.")


if __name__ == "__main__":
    with localcontext() as context:
        context.prec = 75
        main()

