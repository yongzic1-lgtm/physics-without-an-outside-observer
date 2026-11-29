"""One binary comparison on complete nonbacktracking turns.

Run `python -I -B single_return_event.py` with NumPy and SciPy. The graph and
all path identities are checked independently; only the end strengths are
read from the adjacent middle_return.py. Use --csv FILE to export all 192 comparisons.
"""

import argparse
import csv
from collections import deque
from itertools import permutations, product
from math import exp, prod
from pathlib import Path
from runpy import run_path

import numpy as np


H, K, A = 0, 1, 2
LINES = range(5)
POINTS = tuple(x for x in range(32) if x.bit_count() % 2 == 0)
FLAGS = [(x, t) for x in POINTS for t in LINES]
INDEX = {flag: i for i, flag in enumerate(FLAGS)}


def move(x, line):
    return x ^ (31 ^ (1 << line))


def occupancy(x, line=A):
    return (x >> line) & 1


def signed_generators():
    """Left multiplication by the four-letter Clifford word omitting line j."""
    identity = np.eye(16, dtype=int)
    plane = np.diag([int(x.bit_count() == 2) for x in POINTS])
    generators = []
    for j in LINES:
        gamma = np.zeros_like(identity)
        for col, x in enumerate(POINTS):
            swaps = sum((x & ((1 << k) - 1)).bit_count() for k in LINES if k != j)
            gamma[POINTS.index(move(x, j)), col] = (-1) ** swaps
        assert np.array_equal(gamma @ gamma, identity)
        assert all(not np.any(gamma @ other + other @ gamma) for other in generators)
        commutator = plane @ gamma - gamma @ plane
        bit = np.diag([occupancy(x, j) for x in POINTS])
        assert np.array_equal(commutator.T @ commutator, bit)
        generators.append(gamma)
    return generators


def closed_path(start, word):
    """A complete flag closes, including its incoming line."""
    x, t = start
    steps = []
    for j in word:
        assert t != j
        y = move(x, j)
        steps.append((INDEX[x, t], INDEX[y, j]))
        x, t = y, j
    assert (x, t) == start
    return steps


def cycle_counts(steps):
    turns = holds = overlaps = 0
    for start, finish in steps:
        x, _ = FLAGS[start]
        _, j = FLAGS[finish]
        b = occupancy(x)
        turns += j == H
        holds += b
        overlaps += b * (j == H)
    return turns, holds, overlaps


def check_cycles():
    # Each square forces a binary mark on every touched turn: four hits in
    # four steps. On these transitions the difference of two binary marks
    # with identical closed sums must vanish. It is a flag gradient because
    # its sum vanishes on every closed path.
    touched = {flag: [] for flag in FLAGS}
    for x, t in FLAGS:
        for j in LINES:
            if j == t or H not in (t, j):
                continue
            steps = closed_path((x, t), (j, t, j, t))
            assert cycle_counts(steps)[:2] == (2, 2)
            touched[x, t].append((move(x, j), j))
    for flag in FLAGS:
        reached, queue = {flag}, deque([flag])
        while queue:
            for other in touched[queue.popleft()]:
                if other not in reached:
                    reached.add(other)
                    queue.append(other)
        assert len(reached) == 80
    assert sum(map(len, touched.values())) == 128
    # The gradient vanishes on a strongly connected spanning graph, so its
    # potential is constant. This proves uniqueness on the other turns too.
    five_counts = {cycle_counts(closed_path((x, word[-1]), word))[:2]
                   for x in POINTS for word in permutations(LINES)}
    assert five_counts == {(1, 2), (1, 3)}
    # If u*T+v*H counts unit events, u+2v and u+3v are integers. Subtracting
    # shows that v and then u are integers. The square bounds 2u+2v by 4.
    assert [(u, v) for u in (1, 2) for v in (1, 2) if 2*u + 2*v <= 4] == [(1, 1)]


def turn_matrices(generators):
    """All matrices use [destination, origin], as in SI S4."""
    size = len(FLAGS)
    walk = np.zeros((size, size), dtype=int)
    hold, turn, event = (np.zeros_like(walk) for _ in range(3))
    potential = np.array([int(t == H and not occupancy(x)) for x, t in FLAGS])
    for col, (x, t) in enumerate(FLAGS):
        b = occupancy(x)
        for j in LINES:
            if j == t:
                continue
            y = move(x, j)
            row = INDEX[y, j]
            touch = int(t == H or j == H)
            received = (1 - b) * touch
            assert received - int(j == H) == potential[col] - potential[row]
            assert not received * b
            hold[row, col], turn[row, col] = b, int(j == H)
            event[row, col] = int(b or touch)
            assert event[row, col] == b + received
            walk[row, col] = generators[j][POINTS.index(y), POINTS.index(x)]
    assert np.count_nonzero(walk) == 320
    assert (int(hold.sum()), int(turn.sum()), int(event.sum())) == (160, 64, 224)
    return walk, hold, turn, event, potential


def verify_whole_source(laplacian, dipole, a):
    """Compare the direct and opened signed minors with the actual two-point current."""
    eye = np.eye(2)
    x = np.array([[0, 1], [1, 0]])
    y = np.array([[0, -1j], [1j, 0]])
    z = np.diag([1, -1])
    gamma = [np.kron(x, eye), np.kron(y, eye), np.kron(z, x), np.kron(z, y), np.kron(z, z)]
    agree = np.eye(16)
    comparison = np.eye(16)
    for gm in gamma:
        joint = np.kron(gm, gm)
        agree = agree @ ((np.eye(16) + joint)/2)
        comparison = comparison + joint
    np.testing.assert_allclose(np.trace(agree), 1)
    for effect in (np.eye(4), *gamma):
        paired = np.kron(np.eye(4), effect) @ comparison
        recovered = paired.reshape(4, 4, 4, 4).trace(axis1=1, axis2=3)/4
        np.testing.assert_allclose(recovered, effect, atol=2e-15)
    strengths = [np.trace(agree @ (comparison + np.kron(gamma[H], gm))) for gm in gamma]
    np.testing.assert_allclose(strengths, [6 + int(j == H) for j in LINES])
    own = {(0, j) for j in LINES} | {(move(0, H), H)}
    count = sum(strengths[j] for x0, t in FLAGS if (x0, t) not in own for j in LINES if j != t)
    np.testing.assert_allclose(count, 1836)
    sign = {q: int(np.sign(6 - 2*q.bit_count())) for q in POINTS}
    neighbours = [move(0, j) for j in LINES]
    seven = [q for q in POINTS if q and not occupancy(q, H)]
    assert len(seven) == 7 and prod(sign[q] for q in neighbours) == prod(sign[q] for q in seven) == -1
    direct = prod(a*sign[q] for q in neighbours)
    open_minor = len(seven)*a**(len(seven)-1)*prod(sign[q] for q in seven)/len(POINTS)
    susceptibility = dipole @ np.linalg.pinv(laplacian) @ dipole
    np.testing.assert_allclose(direct, -a**5, rtol=3e-14, atol=0)
    np.testing.assert_allclose(susceptibility, 7/16, rtol=3e-14)
    np.testing.assert_allclose(np.sqrt(-open_minor/susceptibility), a**3, rtol=3e-14)
    print("Whole count 1836. The five-point minor gives -a^5; the opened seven-point "
          "minor and the static two-end response give |current| per endpoint = a^3.")


def verify_point_return(matrices):
    """Recover the response of two physical endpoints from the full flag walk."""
    signed, *_ = matrices
    walk = abs(signed)
    point_map = np.repeat(np.eye(len(POINTS)), 5, axis=0)
    unit = np.eye(len(POINTS))
    adjacency = point_map.T @ walk @ point_map / 4
    laplacian = 5 * unit - adjacency
    dipole = unit[POINTS.index(3)] - unit[POINTS.index(0)]
    endpoints = point_map @ dipole
    # Off the free pole both inverses act on the full space. At the pole
    # the difference of endpoints removes the common stationary component.
    for z in (0.35, 0.7, 0.94, 1.0):
        weight = z / 4
        energy = 5 - 4 / z - z
        arc_inverse = np.eye(len(FLAGS)) - weight * walk
        value = (endpoints @ np.linalg.pinv(arc_inverse) @ endpoints) / 5
        response = dipole @ np.linalg.pinv(laplacian - energy * unit) @ dipole
        expected = (14 - 2 * energy) / ((4 - energy) * (8 - energy))
        np.testing.assert_allclose(response, expected, rtol=2e-13)
        np.testing.assert_allclose(value, 2/5 + 4/5 * (1 - weight**2) / weight * response,
                                   rtol=2e-13)
    np.testing.assert_allclose(value, 137/80, rtol=2e-13)
    point = point_map[:, POINTS.index(0)]
    def negative_first_return(z):
        visits = point @ np.linalg.solve(np.eye(len(FLAGS)) - z/4*signed, point) / 5
        return float(np.real_if_close(1/visits - 1))
    real_return = negative_first_return(1)
    imaginary_return = negative_first_return(1j)
    source = real_return / (2/5)
    strong = np.sqrt(imaginary_return / (6 * (1 - imaginary_return)))
    np.testing.assert_allclose([source, (1 + real_return)/8, strong],
                               [5/38, 5/38, 1/np.sqrt(72)], rtol=2e-13)
    np.testing.assert_allclose(1/(6*strong**2) + 5/(2*source), 31, rtol=2e-13)
    verify_whole_source(laplacian, dipole, source)
    print("Full-flag dipole at the stationary weight = 137/80; two readings of a = 5/38.")


def verify_closed_weights(strengths, matrices):
    signed, hold, turn, event, potential = matrices
    middle = strengths[2]
    receipt = ((1 << H) | (1 << K), A)
    words = ((H, K, A, H, K, A), (H, A, K, H, K, A))
    paths = [closed_path(receipt, word) for word in words]
    square_paths = [closed_path(receipt, word) for word in ((H, A, H, A), (K, A, K, A))]
    assert [cycle_counts(path) for path in square_paths] == [(2, 2, 1), (0, 2, 0)]
    counts = [cycle_counts(path) for path in paths]
    assert counts == [(2, 2, 0), (2, 3, 0)]
    assert all(all(finish != INDEX[receipt] for _, finish in path[:-1]) for path in paths)
    print("Six-step first returns (h departures, colour holds, overlap):", *counts)

    def path_ratio(matrix, closed_words=paths):
        weights = [prod(matrix[j, i] for i, j in path) for path in closed_words]
        return weights[1] / weights[0]

    for name, heavy in zip(("cc", "bb"), strengths[3:5]):
        baseline = np.exp(-2*heavy*hold)
        diagonal = np.exp(middle*potential)
        for walk in (abs(signed), signed):
            marked = walk*baseline*np.exp(-middle*event)
            summed = walk*baseline*np.exp(-middle*(hold + turn))
            # Equality on every flag pair proves similarity, including all
            # closed roots and all powers, also with edge signs retained.
            np.testing.assert_allclose(marked, diagonal[:, None]*summed/diagonal,
                                       rtol=2e-14, atol=0)
            for n in (4, 5, 6):
                np.testing.assert_allclose(np.linalg.matrix_power(marked, n).diagonal(),
                                           np.linalg.matrix_power(summed, n).diagonal(),
                                           rtol=2e-13, atol=1e-20)
            turn_only = walk*baseline*np.exp(-middle*turn)
            hold_only = walk*baseline*np.exp(-middle*hold)
            for choice, predicted in ((turn_only, exp(-middle)), (hold_only, 1.0),
                                      (marked, exp(-middle))):
                # path_ratio returns the second path over the first.
                side_reading = 1 / np.sqrt(path_ratio(choice, square_paths))
                np.testing.assert_allclose(side_reading, predicted, rtol=2e-13)
            for reference in strengths[:2]:  # u or h0 gives the same double ratio.
                light = walk*baseline*np.exp(-reference*turn)
                one_event = path_ratio(marked) / path_ratio(light)
                only_turn = path_ratio(turn_only) / path_ratio(light)
                np.testing.assert_allclose([one_event, only_turn], [exp(-middle), 1.0],
                                           rtol=3e-14, atol=0)
        unsigned = abs(signed)*baseline
        roots = [max(abs(np.linalg.eigvals(unsigned*np.exp(-middle*cost))))
                 for cost in (event, hold + turn)]
        np.testing.assert_allclose(*roots, rtol=1e-10, atol=0)
        print(f"{name}: positive roots {roots[0]:.12g} and {roots[1]:.12g}; "
              f"double ratios single event {one_event:.12g}, turn only {only_turn:.12g}")


def check_binary_spectra(strengths, incoming, mass_mev, matrices):
    """Read the two native facts, allowing the side to distinguish arrival and departure."""
    signed, hold, turn, _, _ = matrices
    walk = abs(signed)
    dst, src = np.nonzero(walk)
    points = np.array([FLAGS[i][0] for i in src])
    along_in = np.array([int(FLAGS[i][1] == H) for i in src])
    along_out = turn[dst, src].astype(int)
    side = along_in + 2 * along_out  # no h, arriving on h, departing on h
    assert set(side) == {0, 1, 2}
    masks = tuple(product((0, 1), repeat=6))
    reversible = tuple(m for m in masks if m[1] == m[2] and m[4] == m[5])
    gaps = {}
    def coefficients(m):
        return (m[0], m[3] - m[0], m[2] + m[4] - m[0] - m[3],
                m[1] + m[5] - m[2] - m[4])
    for heavy_name, strength in zip(("cc", "bb"), strengths[3:5]):
        base = walk * np.exp(-2 * strength * hold)
        rho_light = max(abs(np.linalg.eigvals(base * np.exp(-strengths[0] * turn))))
        for a in (2, 3, 4):
            layer = (points >> a) & 1
            cells = 3 * layer + side
            for mask in masks:
                local_weight = np.array(mask)[cells]
                test = base.copy()
                test[dst, src] *= np.exp(-strengths[2] * local_weight)
                rho = max(abs(np.linalg.eigvals(test)))
                # The closed six-cell table reduces the local mark to four counts.
                c0, cB, cT, cR = coefficients(mask)
                effective = c0 + cB*layer + cT*along_out + cR*layer*along_out
                alternate = base.copy()
                alternate[dst, src] *= np.exp(-strengths[2] * effective)
                rho2 = max(abs(np.linalg.eigvals(alternate)))
                np.testing.assert_allclose(rho, rho2, rtol=3e-10, atol=0)
                gaps[heavy_name, a, mask] = mass_mev * (
                    np.log(rho_light/rho) + 3*(incoming[2]-incoming[0])/8)
        for mask in masks:
            np.testing.assert_allclose(gaps[heavy_name, 3, mask], gaps[heavy_name, 4, mask],
                                       atol=2e-6, rtol=0)

    # Only this comparison uses the empirical central value and its reported uncertainties.
    observed = 104.3
    experimental_sigma = np.linalg.norm((1.0, 0.2, 0.4, 0.5))
    within = {(a, mask) for a in (2, 3, 4) for mask in masks
              if abs(gaps["cc", a, mask] - observed) <= experimental_sigma}
    union = (0, 1, 1, 1, 1, 1)
    alternatives = {tuple(map(int, bitstring)) for bitstring in
                    ("100001", "100010", "101000", "110000")}
    assert within == {(A, mask) for mask in alternatives | {union}}
    assert {(a, m) for a, m in within if m[0] == 0} == {(A, union)}
    assert {(a, m) for a, m in within if m in reversible} == {(A, union)}
    other = sorted((abs(gaps["cc", a, m] - observed), gaps["cc", a, m])
                   for a in (2, 3, 4) for m in reversible if (a, m) != (A, union))
    cross = gaps["cc", A, union] - gaps["bb", A, union]
    np.testing.assert_allclose([other[0][1], gaps["cc", A, union], gaps["bb", A, union], cross],
                               [96.224529, 104.092668, 95.178222, 8.914446], atol=2e-6, rtol=0)

    # The two words differ by one occupied point, without changing any other closed count.
    initial = ((1 << H) | (1 << K), A)
    paths = [closed_path(initial, w) for w in ((H,K,A,H,K,A), (H,A,K,H,K,A))]
    def word_count(mask, path):
        return sum(mask[3*occupancy(FLAGS[i][0]) + int(FLAGS[i][1] == H)
                        + 2*int(FLAGS[j][1] == H)] for i, j in path)
    for mask in alternatives | {union}:
        delta = word_count(mask, paths[1]) - word_count(mask, paths[0])
        assert delta == (1 if mask == union else -1)
    print("Side-reversal invariant functions: shared cc, transverse cc, shared bb (MeV)")
    for m in reversible:
        bits = "".join(str(m[i]) for i in (0, 1, 3, 4))
        print(bits, *(f"{gaps[q, a, m]:12.6f}" for q, a in (("cc", A), ("cc", 3), ("bb", A))))
    print(f"48 reversal-invariant assignments; nearest other cc gap {other[0][1]:.6f} MeV.")
    print("192 ordered assignments; only the shared union agrees in the 96 silent on no change.")
    alt = sorted(alternatives)[0]
    for m in alternatives:
        np.testing.assert_allclose([gaps[q, A, m] for q in ("cc", "bb")],
                                   [gaps[q, A, alt] for q in ("cc", "bb")], atol=2e-6, rtol=0)
    print(f"Union: four-mass difference {cross:.6f} MeV. Other four ordered marks: "
          f"cc {gaps['cc', A, alt]:.6f}, bb {gaps['bb', A, alt]:.6f}, "
          f"four-mass difference {gaps['cc', A, alt] - gaps['bb', A, alt]:.6f} MeV, "
          f"six-step double ratio {exp(strengths[2]):.9f}.")
    rows = []
    for a, line_name in ((2, "a"), (3, "b"), (4, "c")):
        for m in masks:
            charm, bottom = gaps["cc", a, m], gaps["bb", a, m]
            c0, cB, cT, cR = coefficients(m)
            rows.append(dict(layer_line=line_name, heavy_line="a",
                             ordered_0none_0in_0out_1none_1in_1out="".join(map(str, m)),
                             reversal_invariant_00_01_10_11=(
                                 "".join(str(m[i]) for i in (0,1,3,4)) if m in reversible else ""),
                             no_response_to_no_change=int(m[0] == 0),
                             length_count=c0, layer_count=cB, h_count=cT, layer_h_departure_count=cR,
                             scc_minus_ucc_MeV=f"{charm:.7f}", sbb_minus_ubb_MeV=f"{bottom:.7f}",
                             charm_gap_minus_bottom_gap_MeV=f"{charm-bottom:.7f}"))
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv", type=Path, help="write the complete comparison table")
    csv_path = parser.parse_args().csv
    inputs = run_path(str(Path(__file__).with_name("middle_return.py")))["inputs"]()
    strengths, incoming = inputs[:2]
    mass_mev = inputs[-1] * 0.51099895069
    generators = signed_generators()
    check_cycles()
    matrices = turn_matrices(generators)
    verify_point_return(matrices)
    print("All five shell commutators checked on the full 16-dimensional pair space.")
    print("320 turns, 224 marked; 128 forced turns connect all 80 flags. Positive units u=v=1.")
    verify_closed_weights(strengths, matrices)
    results = check_binary_spectra(strengths, incoming, mass_mev, matrices)
    if csv_path is not None:
        with csv_path.open("w", newline="", encoding="utf-8") as stream:
            writer = csv.DictWriter(stream, fieldnames=list(results[0]))
            writer.writeheader()
            writer.writerows(results)
