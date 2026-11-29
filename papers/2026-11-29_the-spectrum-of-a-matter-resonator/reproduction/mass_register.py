"""Identify row variables and evaluate the returned spectrum."""

import itertools
import math
from decimal import Decimal, localcontext
from fractions import Fraction

import numpy as np
SPECIAL = {'two units exchanged at the own point': 'G001', 'existing on the ten alone': 'G003', 'the system three times with 7/16': 'G028', 'the system itself': 'G029', 'the ten against the system': 'G031'}


def register_id(name):
    if name in SPECIAL:
        return SPECIAL[name]
    if name[:1] in {"q", "x", "d"} and name[1:].isdigit():
        return "G" + name[1:]
    return "C " + name


def full_ratio(c, native):
    """Sixth-order and resolvent values from the solved integer and rational entries."""
    def rational(x):
        f = Fraction(float(x)).limit_denominator(100_000)
        assert abs(float(f) - float(x)) < 1e-12
        return Decimal(f.numerator) / Decimal(f.denominator)

    with localcontext() as ctx:
        ctx.prec = 44
        a, det, comp = map(rational, (native[0], c["detF0"], c["L_ans"][0]))
        count = rational(c["direct_count"].real)
        # The two residues of the internal current are 3/2 and 1/2. These follow from the incidence projectors.
        c4, c8 = Decimal(3) / 2, Decimal(1) / 2
        origin = count - det.ln() / comp
        lo = -a**5 - a**6 * (c4 / 4 + c8 / 8)
        hi = -a**5
        sixth = origin + lo
        assert abs(float(sixth) - native[6]) < 1e-12
        def equation(s):
            return s + a**5 + a**6 * (c4 / (4-s) + c8 / (8-s))
        assert equation(lo) < 0 < equation(hi)
        for _ in range(150):
            s = (lo + hi) / 2
            if equation(s) < 0:
                lo = s
            else:
                hi = s
        return sixth, origin + (lo + hi) / 2


def spectrum_entries(c, vector, ratio):
    start = sum(c["n_" + k] for k in ("two", "matter", "weak", "neutral", "five"))
    aligned = start + c["n_held"]
    three = aligned + c["n_aligned"]
    more = three + c["n_three"]
    groups = [(start+2, c["HELD_"]), (aligned, c["ALIGNED_"]), (three+4, c["THREE_"]),
              (more, c["FORE_"] + [key for key, _ in c["LEVELS_"]] + ["x022", "x026"])]
    outputs = {}
    for pos, keys in groups:
        for i, key in enumerate(keys, pos):
            v = float(vector[i])
            if key.startswith("q"):  # the original variable is squared
                assert v > 0
                v = math.sqrt(v)
            outputs[register_id(key)] = (key, v)
    assert len(outputs) == 117
    m = vector[c["n_two"]:]
    f = vector[start-c["n_five"]:start]
    special = {"G001": math.exp(m[33])/ratio, "G003": math.exp(f[1]),
               "G028": f[3], "G029": 1.0, "G031": math.exp(m[8])}
    return outputs, {**{k: x for k, (_, x) in outputs.items()}, **special}


def occupations(labels):
    """Symmetric three-end spin and label states, once for each copy of spin J."""
    for pair in itertools.combinations_with_replacement(labels, 2):
        yield pair, "reversed"
        yield pair, "aligned"
    for triple in itertools.combinations_with_replacement(labels, 3):
        # At spin projection +3/2 there is one state. At +1/2 there is one
        # state per distinct label one can flip. Subtract the +3/2 multiplet.
        if len(set(triple)) >= 2:
            yield triple, "two aligned beside the third"
        if len(set(triple)) == 3:
            yield triple, "two reversed beside the third"
        yield triple, "all aligned"


def locked_shift(pair_strength, rider_strength):
    """Perron shift of the six-class quotient for two equal heavy ends and a rider."""
    states = list(itertools.product((0, 1), range(3)))
    quotient = np.zeros((6, 6))
    for i, (occupation, incoming) in enumerate(states):
        for direction, count in enumerate((1, 1, 3)):
            target = (occupation ^ (direction != 1), direction)
            exponent = 2 * pair_strength * occupation + rider_strength * (direction == 0)
            quotient[i, states.index(target)] = (count - (incoming == direction)) * math.exp(-exponent)
    return math.log(4/max(np.linalg.eigvals(quotient).real))


def heavy_partners(terms, values, hold):
    """Use the existing cell-X prescription on the previously unlisted words.

    b22 uses one path for the two distinct heavy ends; THE_TEN counts their
    two holds separately. Their common part is evaluated with dimensionless
    b22 ingredients. The seven matching u words check the b22 prescription.
    """
    lock, spin, together = (terms[k] for k in ("Lmix", "spin", "U2"))
    strengths, bottom = terms["S"], terms["bR"]
    two = strengths[3] + strengths[4]
    separation = terms["Dz"][3] + terms["Dz"][4] - hold(two)
    assert separation > 0
    members = {}
    for index, light in enumerate(("k0", "h0")):
        rows = {}
        for i, heavy, ids in ((3, "k1", ("G049","C K59")), (4, "h2", ("C K71","C K72"))):
            e = lock(i, index)
            pos = (light, heavy, heavy)
            rows[(pos, "two aligned beside the third")] = (e, 0.0, ids[0])
            rows[(pos, "all aligned")] = (e+3*spin(i, i, index)[0], 0.0, ids[1])
        pos = (light, "k1", "h2")
        turning = spin(index, 3, 4)[0]
        q = together(terms["n119"], two, 4) + bottom
        rows[(pos, "two reversed beside the third")] = (together(terms["n60"], two, 4), separation, "C K76")
        rows[(pos, "two aligned beside the third")] = (q-2*turning, separation, "C K77")
        rows[(pos, "all aligned")] = (q+turning, separation, "C K78")
        if index == 0:
            for component, difference, control in rows.values():
                assert abs(component-values[control]) < 2e-11
        else:
            members.update(rows)
    return members
