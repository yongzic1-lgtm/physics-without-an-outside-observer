"""The k2 endpoint in a singlet pair and in a symmetric three-end spin/flavour state.

R297 SI, eqs. (V) and (chargedcurrent), supplies the dimensionless weak current.
The six endpoint labels and spin counts follow R338/b22, lines 2695–2713.
Norms here sum the represented final internal states. No rates, phase space,
orbital wavefunctions or external masses enter.

Run with Python and NumPy: python sixth_current.py --csv sixth_current_source.csv
With no --csv argument the algebraic checks still run. In the CSV, p_f is
the k2 to f squared mixing entry for a down endpoint and zero for an up
endpoint. Each row is one spin multiplet. Within a fixed composition and J,
the multiplicity column counts equal eigenvalues before including magnetic
states. Coincident eigenbranches each retain a row to match the configuration
count. Low-spin eigenbranches of a three-distinct-end state belong to the
indicated common two-dimensional block.
"""

import argparse
import csv
from collections import Counter
from itertools import combinations_with_replacement
from math import factorial, prod, sqrt
from pathlib import Path

import numpy as np


LABELS = ("k0", "h0", "h1", "k1", "h2", "k2")
DOWN = (1, 2, 4)
TOP, BOTTOM = 5, 4
WORDS = list(combinations_with_replacement(range(2 * len(LABELS)), 3))
INDEX = {word: i for i, word in enumerate(WORDS)}
FLAVOURS = np.array([[v // 2 for v in w] for w in WORDS])
N_TOP = np.count_nonzero(FLAVOURS == TOP, axis=1)
N_BOTTOM = np.count_nonzero(FLAVOURS == BOTTOM, axis=1)
TWO_M = np.array([sum(1 - 2 * (x % 2) for x in w) for w in WORDS])
UNIT = np.eye(2)


def ckm_matrix():
    def rotation(i, j, sine, phase=0.0):
        out = np.eye(3, dtype=complex)
        cosine = sqrt(1 - sine**2)
        out[np.ix_((i, j), (i, j))] = [[cosine, sine * np.exp(-1j * phase)],
                                         [-sine * np.exp(1j * phase), cosine]]
        return out

    ckm = rotation(1, 2, 1 / 24) @ rotation(0, 2, 3 / 800, np.angle(7 + 16j)) @ rotation(0, 1, 9 / 40)
    assert np.allclose(ckm @ ckm.conj().T, np.eye(3))
    return ckm


def current(target, spin=UNIT):
    out = np.zeros((len(WORDS), len(WORDS)), dtype=np.result_type(spin, float))
    for column, word in enumerate(WORDS):
        occupancy = Counter(word)
        for s in range(2):
            before = 2 * TOP + s
            if before not in occupancy:
                continue
            for r in range(2):
                if spin[r, s] == 0:
                    continue
                after = 2 * target + r
                moved = list(word)
                moved.remove(before)
                moved.append(after)
                row = INDEX[tuple(sorted(moved))]
                out[row, column] += spin[r, s] * sqrt(occupancy[before] * (occupancy[after] + 1))
    return out


def spectrum_row(flavours, twice_spin, count, branch, degeneracy, value, formula,
                 diagonal_one=None, off_diagonal=None, diagonal_two=None):
    charges = [2 if LABELS[f].startswith("k") else -1 for f in flavours]
    triple = len(flavours) == 3
    charge3 = sum(charges) if triple else charges[0] - charges[1]
    assert charge3 % 3 == 0
    spin = ("0", "1/2", "1", "3/2")[twice_spin]
    names = " ".join(LABELS[f] for f in flavours)
    return {
        "endpoint_count": len(flavours),
        "endpoint_labels": names,
        "endpoint_roles": "q q q" if triple else "q qbar",
        "electric_charge_e": charge3 // 3,
        "conjugate_charge_e": -charge3 // 3,
        "J": spin,
        "heavy_end_count": flavours.count(TOP),
        "fixed_spin_block": f"{names} / J={spin}",
        "spin_multiplets_in_block": count,
        "eigenbranch": branch,
        "eigenvalue_multiplicity_in_spin_block": degeneracy,
        "magnetic_states_per_row": twice_spin + 1,
        "time_current_eigenvalue": format(value, ".17g"),
        "exact_expression": formula,
        "spin_block_basis": f"swap(k2,{LABELS[flavours[0]]})=+1,-1" if count == 2 else "one multiplet",
        "spin_block_K11": format(value if diagonal_one is None else diagonal_one, ".17g"),
        "spin_block_K12": "" if off_diagonal is None else format(off_diagonal, ".17g"),
        "spin_block_K22": "" if diagonal_two is None else format(diagonal_two, ".17g"),
    }


def fixed_compositions(total, probabilities):
    # Compress the inclusive norm only after summing final amplitudes. For a fixed
    # initial composition different down flavours then lead to orthogonal spaces.
    records = []
    smallest = np.inf
    for flavours in combinations_with_replacement(range(6), 3):
        nt = flavours.count(TOP)
        if nt == 0:
            continue
        other = [f for f in flavours if f != TOP]
        weights = [probabilities[f] for f in other]
        labels = [f"p_{LABELS[f]}" for f in other]
        high = nt * (1 + sum(weights))
        high_formula = f"{nt}*(1+{'+'.join(labels)})" if other else str(nt)
        if nt == 3:
            low = []
        elif nt == 2:
            low = [2 - weights[0]]
            records.append(spectrum_row(flavours, 1, 1, "single", 1, low[0], f"2-{labels[0]}"))
        elif other[0] == other[1]:
            low = [1 - weights[0]]
            records.append(spectrum_row(flavours, 1, 1, "single", 1, low[0], f"1-{labels[0]}"))
        else:
            p, q = weights
            split = sqrt(p * p + q * q - p * q)
            low = [1 - split, 1 + split]
            a, b = labels
            radical = f"sqrt({a}^2+{b}^2-{a}*{b})"
            terms = 1 + p - q / 2, sqrt(3) * q / 2, 1 - p + q / 2
            assert np.allclose(np.linalg.eigvalsh([[terms[0], terms[1]], [terms[1], terms[2]]]), low)
            for i, (value, sign) in enumerate(zip(low, ("-", "+"))):
                branch = ("lower", "upper")[i] if split else f"degenerate_copy_{i+1}"
                records.append(spectrum_row(flavours, 1, 2, branch, 1 if split else 2,
                                            value, f"1{sign}{radical}", *terms))
        records.append(spectrum_row(flavours, 3, 1, "single", 1, high, high_formula))
        smallest = min(smallest, high, *low)
        occupation = np.all(FLAVOURS == flavours, axis=1)
        for m, expected in [(3, [high]), (1, [high] + low)]:
            ix = np.flatnonzero(occupation & (TWO_M == m))
            actual = np.linalg.eigvalsh(total[np.ix_(ix, ix)])
            assert np.allclose(actual, sorted(expected), atol=1e-13)
    assert Counter(rec["J"] for rec in records) == {"3/2": 21, "1/2": 30}
    assert np.isclose(smallest, 1 - max(probabilities), atol=1e-14)
    return records, smallest


def spin_spectrum(total):
    # The time component commutes with spin. M=3/2 counts just J=3/2,
    # while M=1/2 counts one state from every J=1/2 and J=3/2 multiplet.
    def counts(m):
        ids = np.flatnonzero((N_TOP > 0) & (TWO_M == m))
        vals = np.linalg.eigvalsh(total[np.ix_(ids, ids)])
        nearest = np.rint(vals).astype(int)
        assert np.allclose(nearest, vals, atol=1e-13)
        return np.bincount(nearest, minlength=5)

    high = counts(3)
    low = counts(1) - high
    assert list(high) == [0, 10, 8, 2, 1]
    assert list(low) == [5, 17, 8, 0, 0]
    assert list(2 * low + 4 * high) == [10, 74, 48, 8, 4]
    return low, high


def dark_doublets(bright_current, flavour_basis):
    # Rotate all created endpoints, including the spectator, by the same basis.
    dark = []
    assert np.allclose(flavour_basis.conj().T @ flavour_basis, np.eye(6))
    for spectator in range(6):
        if spectator == TOP:
            continue
        for spin in range(2):
            vec = np.zeros(len(WORDS), dtype=complex)
            for s in range(2):
                for b in np.flatnonzero(flavour_basis[:, BOTTOM]):
                    for f in np.flatnonzero(flavour_basis[:, spectator]):
                        word = tuple(sorted((2 * TOP + s, 2 * b + 1 - s, 2 * f + spin)))
                        norm = sqrt(prod(factorial(n) for n in Counter(word).values()))
                        vec[INDEX[word]] += (-1)**s * norm * flavour_basis[b, BOTTOM] * flavour_basis[f, spectator]
            dark.append(vec / np.linalg.norm(vec))
    basis = np.stack(dark, axis=1)
    assert np.allclose(basis.conj().T @ basis, np.eye(10))
    assert np.allclose(bright_current @ basis, 0)
    return basis


def check_spin_components(bright_current):
    sx = np.array([[0, 1], [1, 0]])
    sy = np.array([[0, -1j], [1j, 0]])
    sz = np.diag([1, -1])
    spatial = [current(BOTTOM, s) for s in (sx, sy, sz)]
    gram_space = sum(t.conj().T @ t for t in spatial)
    gram_all = bright_current.T @ bright_current + gram_space
    assert np.allclose(gram_all, np.diag(2 * N_TOP * (N_BOTTOM + 2)))
    indices = np.flatnonzero(N_TOP)
    lower = gram_space - np.diag(N_TOP * (N_BOTTOM + 3))
    assert np.linalg.eigvalsh(lower[np.ix_(indices, indices)]).min() > -1e-12
    # Each of the two circular polarizations addresses a definite spin flip.
    lower_spin = current(BOTTOM, (sx - 1j * sy) / 2)
    upper_spin = current(BOTTOM, (sx + 1j * sy) / 2)
    trans = lower_spin.conj().T @ lower_spin + upper_spin.conj().T @ upper_spin
    assert np.allclose(trans, np.diag(np.diag(trans))) and np.all(np.diag(trans).real >= N_TOP - 1e-13)


def check_mesons(row):
    # For the component which consumes the specified heavy end, W+ accompanies
    # t and W- accompanies anti-t. Their norms add even on coherent initial states.
    one = np.zeros((6, 6), dtype=complex)
    one[list(DOWN), TOP] = row
    from_quark = np.kron(one, np.eye(6))
    from_anti = -np.kron(np.eye(6), one.conj())
    norm = from_quark.conj().T @ from_quark + from_anti.conj().T @ from_anti
    numbers = np.array([int(f == TOP) + int(g == TOP) for f in range(6) for g in range(6)])
    assert np.allclose(norm, np.diag(numbers))
    assert list(np.bincount(numbers)) == [25, 10, 1]
    results = []
    for f in range(len(LABELS)):
        for twice_spin in (0, 2):
            n = 1 + int(f == TOP)
            results.append(spectrum_row((f, TOP), twice_spin, 1, "single", 1, n, str(n)))
    return results


def main(csv_path=None):
    ckm = ckm_matrix()
    row = ckm[2].conj()  # lowering is the adjoint of the positive quark current
    channels = [current(j) for j in DOWN]
    mixed = sum(c * t for c, t in zip(row, channels))
    total = mixed.conj().T @ mixed
    probs = np.zeros(6)
    probs[list(DOWN)] = abs(row)**2
    baryons, minimum = fixed_compositions(total, probs)
    low, high = spin_spectrum(total)
    native = channels[-1]
    spin_spectrum(native.T @ native)
    dark_doublets(native, np.eye(6))
    physical_frame = np.eye(6, dtype=complex)
    physical_frame[np.ix_(DOWN, DOWN)] = ckm.conj().T
    physical_dark = dark_doublets(mixed, physical_frame)
    expected_nullity = np.count_nonzero(N_TOP) - np.linalg.matrix_rank(mixed[:, N_TOP > 0])
    assert physical_dark.shape[1] == expected_nullity == 10
    check_spin_components(native)
    # If the changed final flavour itself is recorded, amplitudes across
    # these distinct records cannot cancel, even for a coherent initial state.
    ids = np.flatnonzero(N_TOP)
    distinct = sum(t.T @ t for t in channels[:2])
    assert np.linalg.eigvalsh(distinct[np.ix_(ids, ids)]).min() > 0
    mesons = check_mesons(row)
    records = mesons + baryons
    assert len(records) == 63
    # Trace in the fixed-composition eigenbases agrees with the coherent
    # magnetic-state trace, even though their eigenvalues differ.
    baryon_trace = sum(float(r["time_current_eigenvalue"]) * r["magnetic_states_per_row"]
                       for r in baryons)
    assert np.isclose(baryon_trace, 210)
    if csv_path is not None:
        with csv_path.open("w", encoding="utf-8", newline="") as stream:
            writer = csv.DictWriter(stream, fieldnames=records[0].keys())
            writer.writeheader()
            writer.writerows(records)
    print("time-current squared eigenvalues:", [0, 1, 2, 3, 4])
    print("spin 1/2 multiplicities:", low.tolist(), "spin 3/2 multiplicities:", high.tolist())
    print("magnetic-state multiplicities:", (2 * low + 4 * high).tolist())
    print("t to h0, h1, h2 shares:", probs[list(DOWN)])
    print("smallest fixed-composition strength:", format(minimum, ".16g"))
    print("all 51 three-end configurations checked; identical spin transitions in the 12 two-end configurations")
    print("two-end strength:", "1 for a single heavy end, 2 for t and anti-t")
    print("all four spin-current components: 2 n_t(n_bright+2); the two transverse components have no common kernel")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--csv", type=Path, metavar="OUT", help="write the 63 fixed-composition spin multiplets")
    main(parser.parse_args().csv)
