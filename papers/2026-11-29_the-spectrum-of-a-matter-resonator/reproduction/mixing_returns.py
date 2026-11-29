"""Rebuild the ordered charged current and CKM-independent meson ratios.

Usage: python -B mixing_returns.py [--out FILE]. Dependencies: numpy, sympy.
The mixing computation reads no table. The independent rate calculation reads
only scalar masses, alpha, and the two phase integrals in the packet's other
reproducible outputs. Experimental comparisons are created separately.
"""

import argparse
import csv
from itertools import combinations, permutations
from math import atan2, hypot, pi, sqrt
from pathlib import Path

import numpy as np
import sympy as sp
from mpmath import mp


HERE = Path(__file__).resolve().parent


def return_records():
    z, x, y = sp.symbols("z x y")
    # Each class has four allowed non-reversing continuations.
    transition = sp.Matrix([[0, z*y, 0, 0], [0, 0, 3*z*y/4, z*x/4],
                            [0, 0, z*y/2, z*x/2], [0, 3*z*y/4, 0, 0]])
    stop = sp.Matrix([0, 0, 0, z/4])
    generating = sp.factor(z*x*((sp.eye(4)-transition).inv()*stop)[0])
    def moment(*variables):
        expr = generating
        for var in variables:
            expr = var*sp.diff(expr, var)
        return expr.subs({z: 1, x: 1, y: 1})
    def covariance(a, b):
        return moment(a, b)-moment(a)*moment(b)
    # The conditional mean is affine, E[F|L=q]=5(q-1)/2.
    # Check this exactly by equating coefficients in the L generating series.
    conditional_first = sp.diff(generating, y).subs({z: 1, y: 1})
    marginal = generating.subs({z: 1, y: 1})
    assert sp.simplify(conditional_first-sp.Rational(5, 2)*(x*sp.diff(marginal, x)-marginal)) == 0
    residual = covariance(y, y)-covariance(x, y)**2/covariance(x, x)
    return moment(z), covariance(z, z), residual


def graph_records():
    vertices = [v for v in range(32) if v.bit_count() % 2 == 0]
    n = len(vertices)
    degree = 5
    adjacency = sp.zeros(n)
    for i, vertex in enumerate(vertices):
        for direction in range(degree):
            adjacency[i, vertices.index(vertex ^ (31 ^ (1 << direction)))] = 1
    contrast = sp.eye(n)+adjacency
    laplacian = degree*sp.eye(n)-adjacency
    constant = sp.ones(n)/n
    green = (laplacian+constant).inv()-constant
    # Sort unordered pairs by relation; each pair in the same orbit agrees.
    resistances = {green[i,i]+green[j,j]-2*green[i,j]
                   for i in range(n) for j in range(i) if not adjacency[i,j]}
    assert len(resistances) == 1
    u = -sp.Rational(1, degree-1)
    transmission = 1/(1-degree*u+(degree-1)*u*u)
    return (degree-1), sp.trace(contrast**2), transmission, resistances.pop()


def passage_order():
    line_steps = [31^(1<<i) for i in range(5)]
    frame_turns = [(1<<i)^(1<<j) for i,j in combinations(range(5),2)]
    def reach(actions):
        reached, sizes = {0}, [1]
        for _ in range(3):
            reached |= {v^a for v in reached for a in actions}
            sizes.append(len(reached))
        return tuple(sizes)
    assert reach(frame_turns) == (1,11,16,16)
    assert reach(line_steps) == (1,6,16,16)
    # One renaming cycles the passage's one-step routes. The initial orbit
    # representatives range over the whole shape, so no direction is fixed.
    for size, target, expected in [(0,2,0),(2,4,2),(0,4,5),(2,2,3)]:
        for v in range(32):
            if v.bit_count() == size:
                assert sum((v^a).bit_count()==target for a in line_steps) == expected
    pairs = ((0,1),(0,2),(1,2))
    admissible = [word for word in permutations(pairs)
                  if all(a<=c and b<=d for (a,b),(c,d) in zip(word,word[1:]))]
    [word] = admissible
    return word


def all_character_checks(transmission, small, middle):
    group = list(permutations(range(5)))
    def characters(g):
        fixed = sum(i == v for i, v in enumerate(g))
        fixed_square = sum(g[g[i]] == i for i in range(5))
        pairs = sum({g[i], g[j]} == {i,j} for i in range(5) for j in range(i))
        parity = (-1)**sum(a > b for i,a in enumerate(g) for b in g[i+1:])
        a, b = fixed-1, pairs-fixed
        return [1, parity, a, parity*a, b, parity*b, (a*a-fixed_square+1)//2]
    char = np.array([characters(g) for g in group], dtype=int)
    assert np.array_equal(char.T@char, 120*np.eye(7,dtype=int))
    dim = char[0]
    exchange, cycle5, cycle3 = [group.index(g) for g in
                                [(1,0,2,3,4), (1,2,3,4,0), (1,2,0,3,4)]]
    matches = []
    for mask in range(1, 1 << 7):
        subset = np.array([(mask >> q) & 1 for q in range(7)], dtype=int)
        numerator = char@(dim*subset)  # entries are 120 times the kernel
        if numerator[exchange] and numerator[cycle5]*int(transmission.q) == numerator[exchange]*int(transmission.p):
            matches.append((mask, numerator))
    assert len(matches) == 2
    [(mask, num)] = [(m, n) for m, n in matches if sum(n) == 120]
    assert mask == 0b0010011  # trivial, sign, [3,2] in the chosen order
    # Group convolution. Each pair (h,k) contributes to g=h*k.
    index = {g: i for i,g in enumerate(group)}
    conv = np.zeros(120, dtype=int)
    for i, h in enumerate(group):
        for j, k in enumerate(group):
            product = tuple(h[k[a]] for a in range(5))
            conv[index[product]] += num[i]*num[j]
    assert np.array_equal(conv, 120*num)
    values = [sp.Rational(int(num[i]),120) for i in (0, exchange, cycle5, cycle3)]
    assert values[0] == small and values[1] == middle and values[2] == transmission*middle
    return values


def rotation(i, j, sine, phase=0.):
    sine = float(sine)
    cosine = sqrt(1-sine**2)
    mat = np.eye(3,dtype=complex)
    mat[i,i] = mat[j,j] = cosine
    mat[i,j] = sine*np.exp(-1j*phase)
    mat[j,i] = -np.conj(mat[i,j])
    return mat


def output(origin, quantity, value, detail, uncertainty=None):
    return {"origin": origin, "quantity": quantity, "value": format(float(value),".16g"),
            "unit": "1", "uncertainty": "" if uncertainty is None else format(uncertainty,".8g"),
            "detail": detail}


def mixing():
    n, var_n, residual = return_records()
    choices, tr, t, b = graph_records()
    s12, s23 = residual*t/n, choices/tr
    s13 = t*s12*s23
    delta = atan2(1.,float(b))
    chars = all_character_checks(t,s12,s23)
    r12, r13, r23 = rotation(0,1,s12),rotation(0,2,s13,delta),rotation(1,2,s23)
    rotations = {(0,1):r12, (0,2):r13, (1,2):r23}
    v = np.eye(3,dtype=complex)
    for p in passage_order():
        v = rotations[p]@v
    alternate = r23@r12@r13
    u = rotation(0,1,sqrt(2*float(b))*s12,pi/2-delta).conj().T@rotation(1,2,1/sqrt(2))@rotation(0,1,sqrt(float(b)))
    for mat in v, alternate, u:
        assert np.allclose(mat@mat.conj().T,np.eye(3),atol=2e-15,rtol=0)
    rows = [output("internal return",k,x,str(x)) for k,x in
            (("mean return length",n),("return length variance",var_n),
             ("mean conditional face variance",residual),("trace of comparison squared",tr),
             ("singlet transmission",t),("two-direction dipole",b))]
    for lab,x in zip(("identity","exchange","five-cycle","three-cycle"),chars):
        rows.append(output("central projector","k("+lab+")",x,str(x)))
    for lab,x in (("s12",s12),("s23",s23),("s13",s13),("delta_q (radians)",delta)):
        rows.append(output("ordered quark current",lab,x,str(x)))
    rows.append(output("ordered quark current","J_q",np.imag(v[0,0]*v[1,1]*v[0,1].conj()*v[1,0].conj()),"ordered rephasing invariant"))
    for mat,kind in ((v,"ordered quark current"),(alternate,"first-arrival alternative"),(u,"ordered lepton current")):
        for i in range(3):
            for j in range(3):
                rows.append(output(kind,f"modulus {i+1}{j+1}",abs(mat[i,j]),"same finite records"))
    return rows, float(n), float(var_n), float(b)


def packet_scalars():
    with (HERE/"pion_beta.csv").open(encoding="utf-8-sig",newline="") as f:
        pion = list(csv.DictReader(f))
    with (HERE/"leptonic_returns.csv").open(encoding="utf-8-sig",newline="") as f:
        alpha = next(float(r["value"]) for r in csv.DictReader(f)
                     if r["sector"] == "input" and r["quantity"] == "alpha")
    scalars = {r["quantity"]:float(r["value"]) for r in pion
               if r["origin"] == "finite model" and r["quantity"] in ("m_pi_plus","m_K_plus","m_e","m_mu")}
    # The two phase integrals have no coupling or mixing weight.
    phases = {r["quantity"]:float(r["value"]) for r in pion if r["channel"]=="pi_beta" and
              r["quantity"] in ("invariant_phase_I","phase_I_including_slope")}
    return scalars, phases, alpha


def finite_neutrino_envelope(masses):
    """Sharp weight-independent double-ratio interval for all three light roots.

    A quotient of two positive weighted sums is a convex combination of the
    component quotients. Heavy companions are above both parent thresholds.
    The light current weights for one charged lepton are common to both parents.
    Allowing the electron and muon weights to vary independently is conservative.
    """
    with (HERE/"elementary_returns.csv").open(encoding="utf-8-sig",newline="") as f:
        roots = [r["value_in_m_p_units"] for r in csv.DictReader(f)
                 if r["sector"] == "neutral two-point" and r["observable"].startswith("light ")]
    assert len(roots) == 3
    with mp.workdps(65):
        pi_, k, e, mu = (mp.mpf(str(masses[key])) for key in
                         ("m_pi_plus","m_K_plus","m_e","m_mu"))
        def relative(parent, lepton, neutral):
            x, y = (lepton/parent)**2, (neutral/parent)**2
            kinematic = mp.sqrt((1-x-y)**2-4*x*y)*(x+y-(x-y)**2)
            return kinematic/(x*(1-x)**2)
        def envelope(lepton):
            ratios = [relative(k,lepton,mp.mpf(t))/relative(pi_,lepton,mp.mpf(t)) for t in roots]
            return min(ratios),max(ratios)
        low_e, high_e = envelope(e)
        low_mu, high_mu = envelope(mu)
        return float(low_e/high_mu-1),float(high_e/low_mu-1)


def meson_ratios(n, var_n, dipole):
    m, phases, alpha = packet_scalars()
    pion, kaon, e, mu = [m[k] for k in ("m_pi_plus","m_K_plus","m_e","m_mu")]
    def endpoint(parent):
        return (1-(e/parent)**2)/(1-(mu/parent)**2)
    double = (endpoint(kaon)/endpoint(pion))**2
    cr_pi = 1-.03929+.00053+.00073
    cr_k = 1-.03786+.00135
    rows = [output("tree continuum","double ratio K over pion",double,"only the four mass coordinates; light-neutrino massless limit"),
            output("external radiative factors","double ratio K over pion",double*cr_k/cr_pi,
                   "Cirigliano and Rosell table 2; common leading logarithm cancels")]
    for tag, bound in zip(("lower","upper"),finite_neutrino_envelope(m)):
        rows.append(output("exact two-body kinematics",f"double ratio fractional shift {tag}",bound,
                           "all nonnegative light-neutrino weights; envelope relative to the massless double ratio"))
    # Two historic prescriptions for the charged axial current are kept distinct.
    mu_p = sqrt(var_n/20*(1-alpha**2/((1+alpha/10)*n**2*dipole)))
    f1 = (295/296)*sqrt(6)/(2*pi*mu_p)
    f2 = 5/36
    phase = phases["invariant_phase_I"]
    axial_e = (1+.0176)*cr_pi*1.00055
    vector = (1+.03403)*.999993**2*phases["phase_I_including_slope"]/phase
    for tag,f in (("G08",f1),("A002",f2)):
        tree = pion**4*phase/(8*pi**2*f**2*e**2*(1-(e/pion)**2)**2)
        rows.append(output("archived axial source",f"f_pi/M {tag}",f,"charged axial convention; G08 used comparison-informed eta"))
        rows.append(output("tree continuum",f"pion beta over pion e2 {tag}",tree,"same charged hadron and same lepton; vector/axial residue remains"))
        rows.append(output("external radiative factors",f"pion beta over pion e2 {tag}",tree*vector/axial_e,
                           "if the finite residue is identified with the pure-QCD charged f_pi convention; common weak factors cancel"))
    return rows


def comparisons():
    # PIENU and NA62 are independent experiments; no averages or CKM extractions.
    pion, dpion = 1.2344e-4, hypot(.0023,.0019)*1e-4
    kaon, dkaon = 2.488e-5,.010e-5
    ratio = kaon/pion
    # Undo PIBETA's absolute normalization to the experimental pi_e2 branching
    # fraction. Its common pi_e2 normalization error cancels in the yield ratio.
    norm = 1.230e-4
    return [output("direct experiments","double ratio K over pion",ratio,"NA62 divided by PIENU",ratio*hypot(dkaon/kaon,dpion/pion)),
            output("direct experiment","pion beta over pion e2",1.036e-8/norm,
                   "PIBETA original yield ratio reconstructed using its quoted normalization; rounded published entries",
                   hypot(.004,.004)*1e-8/norm)]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path,default=HERE/"mixing_returns.csv")
    args = parser.parse_args()
    rows,n,var_n,b = mixing()
    rows += meson_ratios(n,var_n,b)+comparisons()
    with args.out.open("w",newline="",encoding="utf-8-sig") as f:
        writer = csv.DictWriter(f,fieldnames=rows[0])
        writer.writeheader()
        writer.writerows(rows)
    for row in rows:
        if "over" in row["quantity"] or row["quantity"] == "J_q":
            print(row["origin"],row["quantity"],row["value"],row["uncertainty"])

