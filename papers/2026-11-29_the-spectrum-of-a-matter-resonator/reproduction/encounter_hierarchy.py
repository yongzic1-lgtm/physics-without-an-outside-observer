"""Ordered returns and simultaneous coincidences in the five-line model.

Run python -I -B encounter_hierarchy.py with NumPy and SymPy. The ordered
statistic uses the actual transfer on retained encounters in Supplement S6.
The simultaneous statistic concerns an exchangeable family with consistent
marginals. Adding an interacting participant need not produce such a family.
"""

from fractions import Fraction
from itertools import product
from math import lcm, prod
from pathlib import Path
from runpy import run_path

import numpy as np
import sympy as sp
from sympy.polys.matrices import DomainMatrix


def encounter_matrices():
    """Return integer factors giving the column-stochastic encounter walk FD/64."""
    graph = run_path(str(Path(__file__).with_name("self_source_pole.py")))
    flags, index, move = graph["FLAGS"], graph["INDEX"], graph["move"]
    lines, own = graph["LINES"], graph["OWN"]
    retained = [i for i, flag in enumerate(flags) if flag not in own]
    eliminated = [i for i, flag in enumerate(flags) if flag in own]
    retained_index = {a: i for i, a in enumerate(retained)}
    own_index = {a: i for i, a in enumerate(eliminated)}

    graph_step = np.zeros((len(flags), len(flags)), dtype=np.int64)
    for a, (point, previous) in enumerate(flags):
        for line in lines:
            if line != previous:
                graph_step[index[move(point, line), line], a] = 1
    exit_step = graph_step[np.ix_(retained, eliminated)]
    own_step = graph_step[np.ix_(eliminated, eliminated)]
    assert not np.any(own_step @ own_step)
    # Conditional exit from an own flag in one or two more steps, scaled by 16.
    exit_weights = 4 * exit_step + exit_step @ own_step

    events = [(a, s) for a in retained for s in lines if s != flags[a][1]]
    flags_to_events = np.zeros((len(events), len(retained)), dtype=np.int64)
    events_to_flags = np.zeros((len(retained), len(events)), dtype=np.int64)
    for i, (a, s) in enumerate(events):
        flags_to_events[i, retained_index[a]] = 1
        b = index[move(flags[a][0], s), s]
        if b in own_index:
            events_to_flags[:, i] = exit_weights[:, own_index[b]]
        else:
            events_to_flags[retained_index[b], i] = 16
    return flags_to_events, events_to_flags


def ordered_returns():
    """Average the difference of the two cyclic orders over actual histories.

    Write P=FD/64, J=11^T/M, G=(I-zP)^-1 and R=(I-P+J)^-1-J. The
    (1-z)^-3 terms cancel in G_ba G_cb G_ac - G_ab G_bc G_ca. Its next
    coefficient, multiplied by M^2, is S_ba+S_cb+S_ac with S=R-R^T.
    Averaging with P_ba P_cb/M gives the Frobenius pairing of 2P-P^2 with
    S, divided by M. This directed comparison keeps the order of encounters.
    """
    F, D = encounter_matrices()
    M, n = F.shape
    assert (M, n) == (296, 74)
    P64 = F @ D
    assert np.all(P64.sum(axis=0) == 64) and np.all(P64.sum(axis=1) == 64)
    P2_scaled = P64 @ P64
    # There are no adjacent identical events. Of the 8192 allowed ordered
    # triples, eight have last=first. Both cyclic products then agree exactly.
    edges = P64 > 0
    triple_count = int(edges.sum(axis=0) @ edges.sum(axis=1))
    repeated_count = np.count_nonzero(edges & edges.T)
    repeated_weight = Fraction(int(np.trace(P2_scaled)), M * 64**2)
    assert not np.any(P64.diagonal())
    assert (triple_count, repeated_count, repeated_weight) == (8192, 8, Fraction(1, 9472))

    # G=I+z F(I-z DF/64)^-1 D/64. Rank-one stationary terms are symmetric.
    # For A=64n(I-DF/64+11^T/n), the required skew part is
    # n [F A^-1 D - (F A^-1 D)^T]. Invert the smaller matrix over Q.
    A = n * (64 * np.eye(n, dtype=np.int64) - D @ F) + 64 * np.ones((n, n), dtype=np.int64)
    inverse = DomainMatrix.from_Matrix(sp.Matrix(A.tolist())).to_field().inv().to_Matrix()
    denominator = lcm(*(int(entry.q) for entry in inverse))
    numerator = np.array([[int(x) for x in row] for row in (inverse * denominator).tolist()], dtype=object)
    assert np.array_equal(A.astype(object) @ numerator, denominator * np.eye(n, dtype=object))
    L = F.astype(object) @ numerator @ D.astype(object)
    pairing = np.sum((128 * P64 - P2_scaled) * (L - L.T))
    coefficient = Fraction(int(pairing) * n, M * 64**2 * denominator)
    assert coefficient == Fraction(158437, 378880)

    # Check the original three Green functions, before Laurent expansion.
    P = P64 / 64.0
    triples = [(i, j, k) for j in range(M) for i in np.flatnonzero(edges[j])
               for k in np.flatnonzero(edges[:, j])]
    i, j, k = np.array(triples).T
    weights = P[j, i] * P[k, j] / M
    eps = 1e-5
    G = np.linalg.inv(np.eye(M) - (1-eps) * P)
    forward = G[j, i] * G[k, j] * G[i, k]
    reverse = G[i, j] * G[j, k] * G[k, i]
    assert np.allclose(forward[i == k], reverse[i == k])
    limit_check = (M * eps)**2 * np.sum(weights * (forward - reverse))
    assert abs(limit_check - float(coefficient)) < 2e-4
    print(f"ordered triples {triple_count}, repeats {repeated_count}, repeat probability {repeated_weight}")
    print(f"ordered circulation (all stationary histories) = {coefficient}")
    print(f"ordered circulation conditional on distinct events = {coefficient / (1-repeated_weight)}")


def two_native_events():
    """Recover the ten-state and eight-state coincidences from the original walk."""
    source = run_path(str(Path(__file__).with_name("single_return_event.py")))
    points, move = source["POINTS"], source["move"]
    ten = [point for point in points if point.bit_count() == 2]
    weight = {point: Fraction(0) for point in ten}
    for point in ten:
        for line in source["LINES"]:
            target = move(point, line)
            if target in weight:
                weight[target] += Fraction(1, 5 * len(ten))
    p2 = sum(w*w for w in weight.values())
    assert set(weight.values()) == {Fraction(3, 50)} and p2 == Fraction(9, 250)
    assert sum(w**3 for w in weight.values()) == Fraction(27, 12500)

    adjacency = sum(source["signed_generators"]())
    assert np.array_equal(adjacency @ adjacency, 5 * np.eye(16, dtype=int))
    # The nonbacktracking path series is (1-x²)/(1-xA+4x²), x=z/4.
    # Its diagonal follows from A²=5I. A first step has weight 1/5, later
    # steps 1/4. F=1-1/G for the resulting return series at the own point.
    x2 = Fraction(-1, 16)  # z=i, so x²=-1/16
    vertex_series = (1-x2) * (1+4*x2) / ((1+4*x2)**2 - 5*x2)
    return_series = 1 + Fraction(4, 5) * (vertex_series - 1)
    signed_first = 1 - 1/return_series
    signed_weight = -signed_first
    p2_eight = signed_weight / (6 * (1-signed_weight))
    kept = abs(1-Fraction(2, 3))
    assert signed_first == Fraction(-1, 13) and p2_eight == Fraction(1, 72)
    assert kept**2 / p2_eight == 8
    return ((len(ten), sum(weight.values()), p2), (8, kept, p2_eight))


def simultaneous_returns():
    """Compute the coincidences and exhibit the scope of the extension condition.

    For arbitrary N exchangeable, marginally consistent observations let F_j
    be the empirical fraction of retained outcome j. The one-end weight is a
    and the two-end coincidence is p2=a^2/n. Counting pairs with replacement
    yields E sum_j(F_j-a/n)^2=(a-p2)/N. For fixed k, sampling without
    replacement differs from sampling with replacement only if two sampled
    indices coincide, of probability at most k(k-1)/(2N). Boundedness and the
    variance bound therefore force p_k=n(a/n)^k. This is a theorem about a
    common family of outcomes, not a premise that physical partners decouple.
    """
    for n, a, p2 in two_native_events():
        p3 = a**3 / n**2
        assert p3 == p2 * a / n
        print(f"{n} states, retained weight {a}, pair {p2}, extendible triple {p3}")

    # Two positive symmetric distributions with exactly the same pair tables.
    # The second has all labels equal with probability 1/n and otherwise all
    # distinct. This family extends up to n retained participants. At n+1,
    # a repeated label is compulsory and every triple forbids exactly one
    # equal pair. All labels would coincide, contradicting the pair table.
    # The diagonal density operator may also be averaged under common U^3.
    # That leaves its product pair marginals and the cyclic-exchange trace
    # fixed, since tensor-factor permutations commute with common U^3.
    n, a = 8, Fraction(1, 3)
    iid = Fraction(1, n**3)
    one_label = Fraction(1, n**2)
    all_distinct = (1 - Fraction(1, n)) / prod((n, n-1, n-2))
    pairs = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    rho_triple = Fraction(0)
    for i, j, k in product(range(n), repeat=3):
        if i == j == k:
            weight = one_label
            rho_triple += weight
        elif len({i, j, k}) == 3:
            weight = all_distinct
        else:
            weight = 0
        pairs[i][j] += weight
    assert all(value == n * iid for row in pairs for value in row)
    assert rho_triple == Fraction(1, n)
    assert a**3 * rho_triple == Fraction(1, 216)
    assert a**3 * n * iid == Fraction(1, 1728)
    print(f"same eight-state pair {a**2/n}, finite correlated triple {a**3*rho_triple}")


if __name__ == "__main__":
    simultaneous_returns()
    ordered_returns()
