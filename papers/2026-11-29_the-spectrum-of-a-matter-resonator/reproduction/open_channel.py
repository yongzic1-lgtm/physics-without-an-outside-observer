"""Sixth-end charged transitions, the real momentum band and first returns.

Run `python -B open_channel.py` with Python 3.9+ (standard library).
`--solve-inputs` additionally reconstructs the printed dimensionless mass
inputs with the companion b22 equations, NumPy, SciPy and SymPy.

M is the whole-system rest energy. The finite-spacing test uses the real
positive branch of TH_REC_OPEN. The unbounded relativistic shell, left-handed
vertex, spin sum and two-body phase space specify a separate tree-level
comparison. An exponential loss up to the first unweighted point return is
a further conditional comparison. The flavour checks use integer amplitudes.
"""
import argparse
from cmath import exp as complex_exp
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import atan2, cos, exp, factorial, fsum, hypot, isclose, log, pi, sqrt
import os
import sys


TOP = "k2"
DOWN = ("h0", "h1", "h2")
ENDS = ("k0", "h0", "h1", "k1", "h2", TOP)


@dataclass(frozen=True)
class Inputs:
    mw: float
    mt: float
    down: tuple
    gf: float


# Native b22 quantities in units M, with G_F M^2. No masses in GeV enter this block.
ARCHIVED = Inputs(85.65498853418359, 182.19657979126046,
                  (0.00283950598129, 0.05668123136857, 3.0563136011363152),
                  1.0268268587191457e-5)


def solve_inputs():
    """Solve the same upstream equations used in spectrum.py, without writing output."""
    sys.dont_write_bytecode = True
    for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
        os.environ[key] = "1"
    import b22_equations
    from mass_register import full_ratio
    from mass_solver import upstream

    c = b22_equations.two_systems(0, 1, 1j, joint=True)
    _, matter, weak, _, _, log_laws = upstream(c)
    _, ratio = full_ratio(c, matter)
    masses = [exp(v)/float(ratio) for v in matter[27:33]]
    result = Inputs(exp(weak[8])/sqrt(weak[3]), masses[5], tuple(masses[:3]),
                    exp(log_laws[c["d_unit"]]))
    for a, b in zip((result.mw, result.mt, *result.down, result.gf),
                    (ARCHIVED.mw, ARCHIVED.mt, *ARCHIVED.down, ARCHIVED.gf)):
        assert isclose(a, b, rel_tol=2e-9)
    return result


def weak_row():
    """Third row of R23 R13(delta) R12; overall phase is immaterial."""
    a, b, c = 9/40, 1/24, 3/800
    ca, cb, cc = (sqrt(1-x*x) for x in (a, b, c))
    phase = complex_exp(1j*atan2(16, 7))
    amplitudes = a*b-ca*cb*c*phase, -ca*b-a*cb*c*phase, cb*cc
    p = tuple(abs(v)**2 for v in amplitudes)
    assert min(p) > 0 and isclose(fsum(p), 1, abs_tol=1e-15)
    return p


def kappa_squared(amplitude):
    if not 4 <= amplitude <= 5:
        raise ValueError("the retained real branch has 4 <= A <= 5")
    return -6*log((amplitude+sqrt(amplitude**2-16))/8)


def two_body(mt, md, mw, gf, flavour_weight):
    """Unbounded momenta. GeV throughout, or M units throughout (then gf is G_F M^2)."""
    if mt <= mw+md:
        return 0., 0.
    p = sqrt((mt*mt-(mw+md)**2)*(mt*mt-(mw-md)**2))/(2*mt)
    tb = (mt*mt+md*md-mw*mw)/2
    tw = (mt*mt+mw*mw-md*md)/2
    bw = (mt*mt-mw*mw-md*md)/2
    g_squared = 4*sqrt(2)*gf*mw*mw
    spin_sum = g_squared*flavour_weight/2 * (tb+2*tw*bw/(mw*mw))
    gamma = p*spin_sum/(8*pi*mt*mt)
    x, y = (mw/mt)**2, (md/mt)**2
    compact = (gf*mt**3/(8*pi*sqrt(2)) * flavour_weight
               * sqrt((1-x-y)**2-4*x*y) * ((1-y)**2+x*(1+y)-2*x*x))
    assert isclose(gamma, compact, rel_tol=4e-13)
    return p, gamma


def check_momentum(data, mixing):
    # On a unit direction theta=(0, chi/sqrt(2),-chi/sqrt(2),0,0),
    # A=|sum exp(i theta)|=3+2cos(chi/sqrt(2)). Both ends are attained.
    chi = 1e-3
    assert isclose(kappa_squared(3+2*cos(chi/sqrt(2)))/chi**2, 1, rel_tol=2e-6)
    assert isclose(3+2*cos(pi/3), 4) and kappa_squared(5) == 0
    kmax = sqrt(kappa_squared(4))
    assert isclose(kmax*kmax, 6*log(2), abs_tol=1e-14)
    print(f"Native mt/M={data.mt:.10f}, MW/M={data.mw:.10f}, G_F M^2={data.gf:.12g}")
    print(f"Real-branch 4 <= A <= 5; 0 <= kappa^2 <= 6 log(2); kappa_max={kmax:.12f}")
    for f, md, weight in zip(DOWN, data.down, mixing):
        k, gamma = two_body(data.mt, md, data.mw, data.gf, weight)
        maximum = hypot(data.mw, kmax)+hypot(md, kmax)
        assert k > kmax and data.mt > maximum
        assert two_body(data.mw+md, md, data.mw, data.gf, weight) == (0., 0.)
        print(f" {f}: finite max E_Wq/M={maximum:.10f} < mt/M={data.mt:.10f}; "
              f"unbounded p/M={k:.10f}, tree Gamma_q/M={gamma:.10g}")


def replace_one(states, target):
    """Apply sum_i |target><k2|_i. Coefficients count indistinguishable orders."""
    out = Counter()
    for word, amplitude in states.items():
        for i, flavour in enumerate(word):
            if flavour == TOP:
                out[word[:i]+(target,)+word[i+1:]] += amplitude
    return out


def verify_clear(ends):
    """On the full fixed-composition space check D^dagger D = r! I for each
    choice of r different vacant flavours and every ordering of those targets.
    Commutation with slot permutations restricts the identity to both spins.
    """
    r = ends.count(TOP)
    words = sorted(set(permutations(ends)))
    empty = tuple(f for f in DOWN if f not in ends)
    assert 1 <= r <= len(empty)
    for targets in combinations(empty, r):
        reference = None
        for order in permutations(targets):
            columns = []
            for word in words:
                paths = Counter({word: 1})
                for target in order:
                    paths = replace_one(paths, target)
                assert all(TOP not in final for final in paths)
                columns.append(paths)
            for i, a in enumerate(columns):
                for j, b in enumerate(columns):
                    inner = sum(n*b[final] for final, n in a.items())
                    assert inner == (factorial(r) if i == j else 0)
            if reference is None:
                reference = columns
            assert columns == reference


def verify_all_compositions():
    pair_count = triple_count = 0
    for pair in combinations_with_replacement(ENDS, 2):
        if TOP not in pair:
            continue
        # One particle and one antiparticle; their W charges separate the two
        # changes. Each active orientation has one end and all three targets.
        for end in pair:
            if end == TOP:
                verify_clear((end,))
        for daughters in product(*(DOWN if x == TOP else (x,) for x in pair)):
            assert TOP not in daughters
        pair_count += 2    # spin zero and one
    for triple in combinations_with_replacement(ENDS, 3):
        if TOP not in triple:
            continue
        verify_clear(triple)
        # One symmetric spin-3/2 record and d-1 spin-1/2 records when the
        # triple has d distinct flavours (the spin projection +1/2 count).
        triple_count += len(set(triple))
    assert (pair_count, triple_count) == (12, 51)
    print("All 12 pair and 51 triple labels admit removal of every sixth end in 1--3 turns.")


def first_return(z):
    return z**4*(1+z)/(16-8*z-3*z*z-3*z**3)


def verify_first_returns(order=20):
    """Enumerate first visits after nonbacktracking steps on the sixteen even subsets."""
    generators = tuple(31 ^ (1 << i) for i in range(5))
    living = Counter((g,i) for i,g in enumerate(generators))
    coefficients = [Fraction(0)]
    for n in range(1, order+1):
        hits = sum(count for (vertex, _), count in living.items() if vertex == 0)
        coefficients.append(Fraction(hits, 5*4**(n-1)))
        lhs = 16*coefficients[n] - sum(weight*coefficients[n-lag]
                 for lag,weight in ((1,8),(2,3),(3,3)) if n >= lag)
        assert lhs == int(n == 4 or n == 5)
        next_living = Counter()
        for (vertex,last), count in living.items():
            if vertex:
                for s, g in enumerate(generators):
                    if s != last:
                        next_living[(vertex^g,s)] += count
        living = next_living
    assert first_return(1) == 1 and coefficients[4] == Fraction(1,16)
    # A positive-weight cycle in both directed walks, including the memory
    # deletion k,h,k. It uses h on half its steps; a stationary mean is a
    # different quantity from a bound on every history or a first-return law.
    word = (4, 0, 4, 1)*2
    vertex = 0
    for i, s in enumerate(word):
        assert s != word[i-1] and not (word[i-1] == 4 and s == word[i-2])
        vertex ^= generators[s]
    assert vertex == 0 and 2*word.count(4) == len(word)
    print(f"First-return coefficients verified through n={order}; first positive f4={coefficients[4]}.")


def archived_rate_and_survival(mixing):
    # Original OD26/FUSED register in GeV: the bottom used for the first two
    # comparisons is its native mass coordinate, not an on-shell determination.
    mp, mf = .9382720894202, 2.867653748462
    mw, gf = 80.36625104033, 1.166378858706e-5
    native, radial, pole = 170.949965606, 172.6466136144, 172.8027440947
    for label, mt, md in (("native", native, mf), ("weak radial", radial, mf),
                          ("matched pole, massless b", pole, 0.)):
        momentum, gamma = two_body(mt, md, mw, gf, mixing[-1])
        print(f" OD26/FUSED {label}: p={momentum:.9f} GeV, Gamma_b={gamma:.10f} GeV")
    x = (mw/radial)**2
    radial_ratio = (59/(1920*pi))*mixing[-1]*(1-x)**2*(1+2*x)
    assert isclose(radial_ratio, two_body(radial,0.,mw,gf,mixing[-1])[1]/radial, rel_tol=2e-11)
    gamma = two_body(native, mf, mw, gf, mixing[-1])[1]
    print(f" Original OD26 Gamma_b/(M/3)={3*gamma/mp:.9f}, massless-b radial Gamma_b/mt={radial_ratio:.12g}")
    # Survival for n independent copies with constant loss Gamma_b, in the
    # clock M^-1 up to the first point return; this is a single-channel diagnostic.
    for n in (1, 2, 3):
        value = first_return(exp(-n*gamma/mp))
        assert value > 0
        print(f" Conditional first-return survival n={n}: {value:.12g}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solve-inputs", action="store_true", help="recompute the b22 inputs")
    args = parser.parse_args()
    mixing = weak_row()
    verify_all_compositions()
    verify_first_returns()
    check_momentum(solve_inputs() if args.solve_inputs else ARCHIVED, mixing)
    archived_rate_and_survival(mixing)


if __name__ == "__main__":
    main()
