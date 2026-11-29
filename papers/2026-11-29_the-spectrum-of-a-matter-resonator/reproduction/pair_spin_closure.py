"""Reconstruct the 20 spin blocks with three distinct ground labels.

Run python -B pair_spin_closure.py after the component CSVs have been made.
Inputs from ground_spectrum.csv are restricted to repeated-label words. Distinct
words from that file and sixth_triples.csv are used only for the final checks.
The assumptions are the registered holding source and the two separate real
exchange currents acting on the same three spins. Numerical results are in M.

Let D(i|j)=C(iij)-a(iij). A spectator-independent Heisenberg term would give
D(i|j)=D(j|i)=6 J_ij. For an actual receiver q the two departure coefficients
p_i,p_j and the sum at arrival need not agree with such an unordered term.
The common operator reconstructed here is

  H = o I + B P_triplet(ij) + p_i sigma_i.sigma_q + p_j sigma_j.sigma_q
      + kappa P_(3/2).

The common holding energy, the pair census B and the change at arrival kappa
each enter once. The coherent roots and the conditional pair readings follow
from this operator. The projected energies are returned as separate quantities.
"""
import csv
import itertools
import math
from pathlib import Path

import numpy as np

from sixth_triples import LABELS, native_inputs, ordinary_rest


HERE = Path(__file__).resolve().parent
NAMES = "udscbt"
PAIRS = ((0, 1), (0, 2), (1, 2))


def check(x, y, tol=2e-12):
    if not math.isclose(float(x), float(y), abs_tol=tol, rel_tol=0):
        raise AssertionError((x, y, tol))


def read_csv(name):
    with (HERE / name).open(encoding="utf-8-sig", newline="") as src:
        return list(csv.DictReader(src))


def word(*labels):
    return "".join(NAMES[k] for k in sorted(labels))


def exchange(first, second):
    """sigma_first.sigma_second = 2 Swap(first,second) - I, no spin axis in H."""
    swap = np.zeros((8, 8))
    for bits in itertools.product((0, 1), repeat=3):
        other = list(bits)
        other[first], other[second] = other[second], other[first]
        row = np.ravel_multi_index(tuple(other), (2, 2, 2))
        col = np.ravel_multi_index(bits, (2, 2, 2))
        swap[row, col] = 1
    return 2*swap - np.eye(8)


I8 = np.eye(8)
S12, S1Q, S2Q = (exchange(*pair) for pair in PAIRS)
P12 = (3*I8 + S12)/4
PQ = (3*I8 + S12 + S1Q + S2Q)/6
W = tuple((7/16)*I8 - (I8-sigma)/16 for sigma in (S12, S1Q, S2Q))
# The one-flipped-spin section represents each SU(2) multiplet once.
ONE_FLIP = (4, 2, 1)
BASIS = np.column_stack((np.array([-1, 1, 0])/math.sqrt(2),
                         np.array([-1, -1, 2])/math.sqrt(6),
                         np.ones(3)/math.sqrt(3)))


def controls(rows):
    repeated = {(r["content"], r["record"]): float(r["baseline_source_m_over_M"])
                for r in rows if len(set(r["content"])) == 2}

    def mass(i, j, rec):
        return repeated[word(i, i, j), rec]

    gaps = {(i, j): mass(i, j, "C") - mass(i, j, "a")
            for i, j in itertools.permutations(range(6), 2)}
    return mass, gaps


def heavy_source(i, j, q, strengths, rests, f, gaps):
    """Registered n=60/119, middle residue, departure and arrival for c,b,t."""
    lam = 1/3
    norm = f["r"] if q == 3 else 1.
    special = 2 in (i, j)
    n = 119 if special else 60
    held = sum(strengths[k] for k in (i, j, q) if k >= 3)
    o = f["P"](n) + ordinary_rest(held) - 1/(n*(lam + rests[q]))
    B = f["P"](119) - f["P"](60) + (1/60-1/119)/(lam + rests[q])
    if special:
        open_return = rests[q]/(60*(lam + rests[q])*(lam + rests[2]))
        o -= open_return
        B = f["Fm"][1] + open_return
    if q in (4, 5):
        B += f["bR"]

    def departure(a, b):
        if a == 2:
            # Reverse q q s carries s's middle-layer norm at its own receiving end.
            return (norm/f["r"])*gaps[q, 2]/6
        return gaps[a, q]*(math.exp(rests[2]) if b == 2 else 1.)/6

    p, h = departure(i, j), departure(j, i)
    arrival = (gaps[i, q] + gaps[j, q])/6
    kappa = 3*(arrival - (p+h)) if special else 0.
    separate = sum(rests[k] for k in (i, j, q) if k >= 3) - ordinary_rest(held)
    return o, B, p, h, kappa, separate


def light_source(rests, f, mass, gaps):
    """R338 geometric family conditions at one middle label, read on its members."""
    zeta = 3*(7/16)*math.exp(rests[2])

    def light_current(i, receiver, other):
        return gaps[i, receiver]*gaps[other, 2]/(6*gaps[other, receiver])

    p, h = (light_current(i, 4, 3) for i in (0, 1))
    for i, x in enumerate((p, h)):
        check(x, light_current(i, 3, 4), 5e-14)
    C = zeta**3 / (mass(0, 2, "C")*mass(1, 2, "C"))
    a = math.prod(zeta - 3*x for x in (2*p, p+h, 2*h)) / (mass(0, 2, "a")*mass(1, 2, "a"))
    check(a, mass(0, 2, "a")*f["r"]**2, 3e-14)
    o = f["P"](60)
    # These scalars implement the registered family corrections once. Lifting
    # the diagonal family zeros to entries of a coherent spin operator is explicit.
    return o, a-o+2*(p+h), p, h, C-a-3*(p+h), 0.


def block(source):
    o, B, p, h, kappa, shift = source
    # Shift the scalar zero before taking traces of terms as small as 10**-7.
    H = B*P12 + p*S1Q + h*S2Q + kappa*PQ
    block3 = BASIS.T @ H[np.ix_(ONE_FLIP, ONE_FLIP)] @ BASIS
    a = B - 2*(p+h)
    C = B + p+h + kappa
    z = math.sqrt(3)*(p-h)
    np.testing.assert_allclose(np.diag(block3), (0, a, C), rtol=0, atol=5e-16)
    check(abs(block3[0, 1]), abs(z), 3e-16)
    assert np.max(abs(block3[:2, 2])) < 2e-16
    # Normalized three-spin trace extracts the actual two different incident
    # exchanges. Projection onto the counted pair sets their difference to zero.
    check(np.trace(H@(S1Q-S2Q))/24, p-h, 2e-17)
    pinched = P12@H@P12 + (I8-P12)@H@(I8-P12)
    check(np.trace(pinched@(S1Q-S2Q))/24, 0., 2e-17)
    width = math.hypot(a, 2*z)
    shift_down = 2*z*z/(width+a)
    lo, hi = -shift_down, a+shift_down
    np.testing.assert_allclose(np.linalg.eigvalsh(H), sorted([lo]*2 + [hi]*2 + [C]*4),
                               rtol=0, atol=4e-16)
    # Both energy eigen-doublets have the same absolute difference of their
    # two actual point readings, with opposite signs. The quartet has zero.
    eigenvalues, vec = np.linalg.eigh(block3[:2, :2])
    weights = [BASIS.T @ x[np.ix_(ONE_FLIP, ONE_FLIP)] @ BASIS for x in W]
    point_difference = math.sqrt(3)*abs(z)/(4*width)
    point_operator = (weights[1]-weights[2])[:2, :2]
    point_values = np.diag(vec.T@point_operator@vec)
    np.testing.assert_allclose(abs(point_values), point_difference, rtol=0, atol=2e-16)
    np.testing.assert_allclose(np.diag(point_operator), 0., rtol=0, atol=1e-16)
    np.testing.assert_allclose(sum(weights)[:2, :2], np.eye(2)*15/16, rtol=0, atol=4e-16)
    check(eigenvalues[1]-eigenvalues[0], width, 5e-16)
    return dict(o=o, a=o+a, C=o+C, pair_census=B, departure_i=p, departure_j=h,
                quartet_arrival_correction=kappa, offdiagonal_abs=abs(z),
                lower=o+lo, upper=o+hi, downward_shift=shift_down,
                point_readout_abs_difference=point_difference,
                separate_history_translation=shift,
                doublet_trace_minus_twice_quartet=a-2*C)


def main():
    rows = [r for r in read_csv("ground_spectrum.csv") if r["relative_roles"] == "three ends"]
    mass, gaps = controls(rows)
    reciprocal = {(i, j) for i, j in itertools.combinations(range(6), 2)
                  if abs(gaps[i, j]-gaps[j, i]) < 1e-12}
    assert [word(*pair) for pair in sorted(reciprocal)] == ["ub", "ut", "db", "dt", "bt"]
    targets = {(r["content"], r["record"]): float(r["baseline_source_m_over_M"])
               for r in rows if len(set(r["content"])) == 3}
    previous = {(r["word"], r["record"]): float(r["coherent_shared_m_over_M"])
                for r in read_csv("sixth_triples.csv")}
    S, rests, speeds, _, f = native_inputs()
    check(math.exp(rests[2]), f["sp_"][1])
    # Resolve the middle-layer clock in either receiving role.
    check(gaps[5, 3]/gaps[3, 5], f["r"], 2e-9)
    out = []
    max_residual = 0.
    for i, j, q in itertools.combinations(range(6), 3):
        source = (light_source(rests, f, mass, gaps) if q == 2
                  else heavy_source(i, j, q, S, rests, f, gaps))
        result = block(source)
        # Independent check against the primitive, before closure or pinching.
        for a, b, p in ((i, j, source[2]), (j, i, source[3])):
            elementary = f["As"]*speeds[a]*speeds[q]
            if q in (2, 3):
                elementary *= f["r"]
            if b == 2:
                elementary *= math.exp(rests[2])
            check(p, elementary, 4e-14)
        label = word(i, j, q)
        for record in ("o", "a", "C"):
            err = abs(result[record]-targets[label, record])
            max_residual = max(max_residual, err)
            check(result[record], targets[label, record])
        if q == 5:
            tags = " ".join(LABELS[k] for k in (i, j, q))
            for record, root in (("o", "lower"), ("a", "upper"), ("C", "C")):
                check(result[root], previous[tags, record], 2e-12)
        # On these triangles three *reciprocal* isolated pair gaps exist.
        # Their raw addition has a trace prediction independent of any root
        # shift and of the choice of coherent versus projected spin.
        pairs = list(itertools.combinations((i, j, q), 2))
        bare = (-2*sum(gaps[a, b] for a, b in pairs)/3
                if all(pair in reciprocal for pair in pairs) else None)
        if bare is not None:
            check(result["doublet_trace_minus_twice_quartet"]-bare,
                  -(result["pair_census"]-2*gaps[i, j]/3))
        out.append(dict(word=label, counted_pair=word(i, j), receiver=NAMES[q],
                        source=("three-member products" if q == 2 else "shared holding return"),
                        **result, reciprocal_bare_pair_trace=bare))
    assert len(out) == 20 and sum(r["reciprocal_bare_pair_trace"] is not None for r in out) == 2
    path = Path(__file__).with_suffix(".csv")
    with path.open("w", encoding="utf-8", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(out[0]), lineterminator="\n")
        writer.writeheader()
        for row in out:
            writer.writerow({k: (format(v, ".16g") if isinstance(v, (float, np.floating)) else v)
                             for k, v in row.items()})
    print(f"Verified 20 spin blocks, 60 projected records and 10 sixth-end coherent spectra. "
          f"Maximum projected residual {max_residual:.3g} M.")
    print("Reciprocal repeated-label gaps:", ", ".join(word(*p) for p in sorted(reciprocal)))
    print("Two complete reciprocal triangles:", ", ".join(r["word"] for r in out
                                                           if r["reciprocal_bare_pair_trace"] is not None))


if __name__ == "__main__":
    main()
