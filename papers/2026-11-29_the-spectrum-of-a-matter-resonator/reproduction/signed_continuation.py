"""Complete first-return histories on the original five-direction graph.

Run python -I -B nature_root_anchored_1129.py with SymPy. No other files
or measurements are read. The formal series proof uses the 75 transient
incoming flags. An excursion's first departure is fixed, so a length-n
word has counting weight 4 u**n at u=z/4.
"""

from collections import defaultdict
from itertools import permutations

import sympy as sp


LINES = tuple(range(5))
H, K = 0, 1
COLOR = (2, 3, 4)
EVEN = tuple(x for x in range(32) if x.bit_count() % 2 == 0)
TRANSIENT_SIZE = 15 * 5
u = sp.symbols("u")


def step(x, direction):
    return x ^ (31 ^ (1 << direction))


def step_sign(x, direction):
    odd = x ^ (1 << direction)
    parity = (x & ((1 << direction) - 1)).bit_count()
    parity += sum(j for j in LINES if odd & (1 << j))
    return (-1)**parity


def first_return_counts(start_line, signed, terms):
    """Counts by actual last incoming line, stopping on first arrival at o."""
    output = [[0] * terms for _ in LINES]
    first_sign = step_sign(0, start_line) if signed else 1
    live = {(step(0, start_line), start_line): first_sign}
    for length in range(2, terms):
        following = defaultdict(int)
        for (x, incoming), count in live.items():
            for outgoing in LINES:
                if outgoing == incoming:
                    continue
                y = step(x, outgoing)
                weight = count * (step_sign(x, outgoing) if signed else 1)
                if y == 0:
                    output[outgoing][length] += 4 * weight
                else:
                    following[y, outgoing] += weight
        live = following
    return output


def prove_rational_form(series, candidate):
    """An exact identity, using the degree bound on a finite resolvent."""
    numerator, denominator = sp.fraction(sp.factor(candidate))
    num = sp.Poly(numerator, u)
    den = sp.Poly(denominator, u)
    # The true generating function is 4 u^2 e^T(I-uT)^(-1)d.
    # Its numerator and denominator have degrees at most 76 and 75.
    degree_bound = max(TRANSIENT_SIZE + 1 + den.degree(), TRANSIENT_SIZE + num.degree())
    assert den.nth(0) != 0 and len(series) > degree_bound
    coefficients = [int(den.nth(j)) for j in range(den.degree() + 1)]
    for n in range(degree_bound + 1):
        assert sum(coefficients[k] * series[n-k] for k in range(min(n, den.degree()) + 1)) == num.nth(n)


def verify_excursions():
    common_unsigned = -16*u**4*(4*u + 1)/(12*u**3 + 3*u**2 + 2*u - 1)
    common_signed = -16*u**4/(3*u**2 + 1)
    contrast_unsigned = -4*u**4*(4*u + 1)**2/(12*u**4 + 6*u**3 + 4*u**2 + 2*u + 1)
    contrast_signed = -4*u**4*(4*u - 1)*(4*u + 1)/(12*u**4 + 2*u**2 + 1)
    kernels = {}
    terms = 92
    for signed, common, contrast in ((False, common_unsigned, contrast_unsigned),
                                     (True, common_signed, contrast_signed)):
        diagonal = sp.factor((common + 4*contrast)/5)
        off_diagonal = sp.factor((common - contrast)/5)
        for initial in LINES:
            columns = first_return_counts(initial, signed, terms)
            for terminal, series in enumerate(columns):
                prove_rational_form(series, diagonal if terminal == initial else off_diagonal)
        kernels[signed] = (diagonal, off_diagonal)

    category = sp.factor((common_unsigned - common_signed)/8)
    at = {u: sp.Rational(1, 4)}
    a = category.subs(at)
    assert a == sp.Rational(5, 38)
    assert category.subs(u, -sp.Rational(1, 4)) == sp.Rational(1, 152)
    assert sp.simplify(category.subs(u, sp.I/4)) == sp.Rational(71, 5018) + 3*sp.I/386
    assert sp.simplify(category.subs(u, -sp.I/4)) == sp.Rational(71, 5018) - 3*sp.I/386
    dn, on = [sp.factor((kernels[False][i] - kernels[True][i])/2) for i in range(2)]
    # Compose the actual last incoming line with the next legal departure.
    next_contrast = sp.factor((on - dn)/4)
    assert next_contrast.subs(at) == sp.Rational(1, 242)
    assert next_contrast.subs(u, -sp.Rational(1, 4)) == 0
    negative = sp.eye(5)*(dn-on) + sp.ones(5)*on
    continued = negative * (sp.ones(5)-sp.eye(5))/4
    t = continued.subs(at)
    assert t == sp.eye(5)/242 + sp.Rational(2401, 22990)*sp.ones(5)
    assert continued.subs(u, -sp.Rational(1, 4)) == sp.ones(5)/190
    print("Negative first-return kernel with the actual last line:",
          dn.subs(at), on.subs(at), "(same, different).")
    print("Next outgoing line, contrast eigenvalue:", sp.factor(next_contrast))

    for size in (3, 5):
        fixed_word = a**size * sp.Rational(2401, 3025)**(size-1)
        assert fixed_word == a*t[0, 1]**(size-1)
        independent = a**size
        print(f"{size} distinct named departures, continued={fixed_word}, independent={independent}")

    # Every one of the five neighbors is reached on its own incoming flag.
    # Four distinct records at that flag have equal norm a, even if the
    # receiver tests a coherent unit vector rather than one particular exit.
    for nslots, sector_sign in ((3, -1), (5, -1), (7, -1)):
        assert sp.det(a*sp.eye(nslots) * sp.diag(sector_sign, *([1]*(nslots-1)))) == sector_sign*a**nslots
    still_allowed = [e for e in EVEN if e and not (e & (1 << H))]
    assert len(still_allowed) == 7
    assert sp.prod(sp.sign(6 - 2*x.bit_count()) for x in still_allowed) == -1
    assert {step(0, t) for t in LINES} == {x for x in EVEN if x.bit_count() == 4}
    return a


def verify_anchored_mark(a):
    e = (0, K, H)
    normalized_signs = []
    for order in permutations(COLOR):
        x, before = step(0, H), H
        sign = step_sign(0, H)
        e_occurrences = []
        for n, t in enumerate((*order, K, H), start=1):
            assert t != before
            if (x, before, t) == e:
                e_occurrences.append(n)
            if n < 5:
                sign *= step_sign(x, t)
            x, before = step(x, t), t
        assert e_occurrences == [5] and (x, before) == (step(0, H), H)
        inversions = sum(a1 > a2 for i, a1 in enumerate(order) for a2 in order[i+1:])
        normalized_signs.append((sign, (-1)**inversions*sign))
    assert sum(x[0] for x in normalized_signs) == 0
    assert abs(sum(x[1] for x in normalized_signs)) == 6

    p = a**5
    j, t = sp.symbols("j t")
    marked = sp.log(1 - p + p*sp.exp(-j))
    assert marked.diff(j).subs(j, 0) == -p
    assert sp.factor(marked.diff(j, 2).subs(j, 0)) == p*(1-p)
    linear = -t*p
    repeated = sp.log(1 - t*p)
    assert linear.diff(t, 2) == 0 and repeated.diff(t, 2).subs(t, 0) == -p**2
    print("One charged whole event:", p, "first log-marker derivative:", -p)


if __name__ == "__main__":
    verify_anchored_mark(verify_excursions())
