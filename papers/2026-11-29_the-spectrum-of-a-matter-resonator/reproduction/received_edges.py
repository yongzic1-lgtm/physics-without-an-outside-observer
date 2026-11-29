"""Which two-end exchanges fit inside an end's own family subspace?

Run `python -I -B received_edges.py` with NumPy and SciPy. It regenerates
received_edges.csv. FUSED ARTICLE, "Three layers" and the cumulative-frame
construction (lines 1397--1402, 1846), give the reachable point spaces.
R282, section 107, lists the actual receipt endpoints used here. The rules
assigning these receipts to compositions are from THE_TEN, not fitted here.

The geometric test is for the direct, reciprocal, one-step exchange on
both endpoints. A projected-out endpoint can still mediate a virtual
return. Whether this whole exchange drives the orbital attenuation is the
physical assignment being tested. The quoted roots are orbital transfer
roots; the CSV does not choose spin contacts, widths, or mass standards.
"""

import csv
from collections import Counter, deque
from itertools import combinations
from math import comb, log
from pathlib import Path
from runpy import run_path

import numpy as np


HERE = Path(__file__).resolve().parent
LINES, FLAVOURS = "hkabc", "udscbt"
H, K, A, B, C = range(5)
POINTS = tuple(x for x in range(32) if x.bit_count() % 2 == 0)
FLAGS = [(x, t) for x in POINTS for t in range(5)]
SHELL = (0, 0, 1, 1, 2, 2)
FIELDS = ("kind", "case", "composition", "spin", "record", "end", "family",
          "point_1", "point_2", "step", "visible_ends", "compressed_exchange_rank",
          "orbital_reading", "registered_log4_over_rho", "tested_log4_over_rho",
          "source")


def shift(line):
    return 31 ^ (1 << line)


def label(point):
    return "".join(name for i, name in enumerate(LINES) if point & (1 << i)) or "0"


def reachable_spaces():
    # One frame turn changes two bits; the cumulative spans are generated,
    # not selected by the observed mass or by graph distance in whole steps.
    spaces = [{0}]
    for _ in range(2):
        old = spaces[-1]
        spaces.append(old | {x ^ (1 << i) ^ (1 << j) for x in old
                             for i, j in combinations(range(5), 2)})
    assert [len(s) for s in spaces] == [1, 11, 16]
    return spaces


def edge_info(x, y, family, spaces):
    delta = x ^ y
    direction = next((LINES[j] for j in range(5) if shift(j) == delta), "")
    visible = [int(p in spaces[family]) for p in (x, y)]
    projection = np.diag(visible)
    swap = np.array([[0, 1], [1, 0]])
    direct = projection @ swap @ projection
    rank = int(np.linalg.matrix_rank(direct))
    assert rank == 2*int(all(visible))
    if sum(visible) == 1:
        assert not np.any(direct)
        assert np.array_equal(projection @ swap @ swap @ projection, projection)
    return dict(family=family, point_1=label(x), point_2=label(y),
                step=direction or "face " + label(delta),
                visible_ends=sum(visible), compressed_exchange_rank=rank)


def edge_census(spaces):
    rows = []
    for x in POINTS:
        for j in range(5):
            y = x ^ shift(j)
            if x >= y:
                continue
            for family in range(3):
                rows.append(dict(kind="geometry", case="one of the 40 undirected edges",
                                 **edge_info(x, y, family, spaces)))
    accessible = Counter(r["family"] for r in rows if r["compressed_exchange_rank"] == 2)
    assert [accessible[i] for i in range(3)] == [0, 15, 40]
    # Move the system's own point, both endpoints and the family subspaces
    # together. An external, fixed origin would fail this covariance test.
    for origin in POINTS:
        local = [{x ^ origin for x in space} for space in spaces]
        for x in POINTS:
            for j in range(5):
                y = x ^ shift(j)
                for family in range(3):
                    native = int(x in spaces[family]) + int(y in spaces[family])
                    translated = int((x ^ origin) in local[family]) + int((y ^ origin) in local[family])
                    assert translated == native
    return rows


def check_internal_circuits(spaces):
    # The middle space contains the own point and the Petersen graph on
    # ten faces. Its thirty internal flags each have two true continuations.
    for level in (1, 2):
        space = spaces[level]
        flags = [(x, t) for x, t in FLAGS if x in space and x ^ shift(t) in space]
        arcs = {(x, t): [(x ^ shift(j), j) for j in range(5)
                           if j != t and (x ^ shift(j)) in space] for x, t in flags}
        assert len(flags) == (30 if level == 1 else 80)
        assert {len(v) for v in arcs.values()} == {2 if level == 1 else 4}
        for start in flags:
            distances = {start: 0}
            queue = deque([start])
            first_return = None
            while queue:
                current = queue.popleft()
                for nxt in arcs[current]:
                    if nxt == start and first_return is None:
                        first_return = distances[current] + 1
                    if nxt not in distances:
                        distances[nxt] = distances[current] + 1
                        queue.append(nxt)
            assert len(distances) == len(flags)
            assert first_return == (5 if level == 1 else 4)
    for x, word in ((FACE, "bhcka"), (FACE ^ shift(A), "hbkca")):
        flag = (x, A)
        for symbol in word:
            j = LINES.index(symbol)
            assert flag[1] != j and flag[0].bit_count() == 2
            flag = (flag[0] ^ shift(j), j)
        assert flag == (x, A)


# Canonical representatives; simultaneous renaming of all three colours is equivalent.
FACE = (1 << H) | (1 << K)
HA = (1 << H) | (1 << A)
HC = (1 << H) | (1 << C)
RECEIPTS = {
    "T18": (0, shift(A), "member", "THE_TEN 402-406; R282 section 107"),
    "T06/T07": (HC, shift(H), "member and electric contact",
                "THE_TEN 452-461; R338 b22 held_and_turned; R282 section 107"),
    "T24": (HA, HA ^ shift(H), "counted middle end",
            "THE_TEN 574-577; R338 b22 colour_walk; R282 section 107"),
    "T29": (FACE, FACE ^ shift(A), "member of locked pair plus rider",
            "THE_TEN 596-605; R338 b22 pair_held_one_turns; R282 section 107"),
    "T23": (0, FACE, "two-step clock", "THE_TEN 569-571; R282 section 107"),
    "neutral joining": (0, FACE, "two-step face contact", "THE_TEN 419-423 and 475-477"),
    "T26/T27/T30": (shift(H), shift(K), "two-line mixed Green entry with origin grounded",
                    "THE_TEN 586-593 and 608-610; R282 section 107"),
}


def receipt_catalogue(spaces):
    rows = []
    for key, (x, y, meaning, source) in RECEIPTS.items():
        for family in range(3):
            rows.append(dict(kind="source geometry", case=key, orbital_reading=meaning,
                             source=source, **edge_info(x, y, family, spaces)))
    assert [r["case"] for r in rows if r["family"] == 1 and len(r["step"]) == 1
            and r["compressed_exchange_rank"] == 2] == ["T29"]
    return rows


def check_carried_exchange(spaces):
    """Translate the internal cross term before comparing the two shell memberships."""
    gamma = run_path(str(HERE / "single_return_event.py"))["signed_generators"]()
    face_shell = np.diag([int(p.bit_count() == 2) for p in POINTS])
    translations = {}
    for z in POINTS:
        unitary = np.eye(16, dtype=int)
        for j in range(5):
            if z & (1 << j):
                unitary = gamma[j] @ unitary
        assert all(unitary[POINTS.index(p ^ z), i] in (-1, 1) for i, p in enumerate(POINTS))
        translations[z] = unitary
    for family, space in enumerate(spaces):
        visible = np.diag([int(p in space) for p in POINTS])
        for p in POINTS:
            for j in range(5):
                q = p ^ shift(j)
                if p > q:
                    continue
                edge = np.zeros((16, 16), dtype=int)
                i, k = POINTS.index(p), POINTS.index(q)
                edge[i, k] = edge[k, i] = gamma[j][i, k]
                receiver = visible @ edge @ visible
                complete = p in space and q in space
                for z, unitary in translations.items():
                    carried = unitary @ receiver @ unitary.T
                    commutator = face_shell @ carried - carried @ face_shell
                    squared = int(np.sum(commutator**2))
                    crosses = ((p ^ z).bit_count() == 2) != ((q ^ z).bit_count() == 2)
                    assert squared == 2 * int(complete and crosses)
                    # Both signs of the exchange eigenstate give the same
                    # shell distribution. The integer calculation below is
                    # four times its Born variance, with any invisible
                    # endpoint projected out before the relative shift.
                    available = [(u ^ z).bit_count() == 2 for u in (p, q) if u in space]
                    n, faces = len(available), sum(available)
                    if n:
                        assert squared*n*n == 8*faces*(n-faces)
                    if family == 1:
                        assert squared == 2 * int(complete and bool(z & (1 << j)))
    # The intrinsic right action translates both ends while commuting with
    # the signed left propagation, including the incoming-line scattering.
    heavy_bit = np.diag([(x >> A) & 1 for x in POINTS])
    for j in (A, B, C):
        right = gamma[j] @ np.diag([1-2*((x >> j) & 1) for x in POINTS])
        assert all(np.array_equal(right @ left, left @ right) for left in gamma)
        expected = heavy_bit if j == A else np.eye(16, dtype=int)-heavy_bit
        assert np.array_equal(right @ heavy_bit @ right.T, expected)
        def five_counts(point):
            occupied = 0
            for line in range(5):
                occupied += (point >> A) & 1
                point ^= shift(line)
            return occupied
        counts = (five_counts(FACE), five_counts(FACE ^ shift(j)))
        assert (counts[0] == counts[1]) == (j == A)
        assert j == A or set(counts) == {2, 3}


def middle_points(x, lines):
    """Distinct actual middle points on the responding edges through x."""
    out = set()
    for j in lines:
        y = x ^ shift(j)
        crossing = (x.bit_count() == 2) != (y.bit_count() == 2)
        assert crossing == bool(x & (1 << j))
        if crossing:
            out.add(x if x.bit_count() == 2 else y)
    return out


def middle_walks(strength):
    index = {f: i for i, f in enumerate(FLAGS)}
    walk = np.zeros((80, 80))
    for col, (x, t) in enumerate(FLAGS):
        for j in range(5):
            if j != t:
                walk[index[x ^ shift(j), j], col] = 1
    roots, rows = [], []
    for count in range(4):
        dirs = tuple(range(A, A + count))
        hits = [len(middle_points(x, dirs)) for x in POINTS]
        assert sum(hits) == 10 - comb(5-count, 2) + 4*count
        # Cross-check with the archived C_once, which counts a shared face once.
        for x, hit in zip(POINTS, hits):
            marks = sum((x >> j) & 1 for j in dirs)
            assert hit == marks - int(x.bit_count() == 2 and marks == 2)
        held = walk * np.exp(-strength*np.repeat(hits, 5))
        rho = max(np.linalg.eigvals(held).real)
        delta = log(4/rho)
        roots.append(delta)
        rows.append(dict(kind="colour walk", case=f"{count} received middle lines", end="s",
                         family=1, orbital_reading="distinct received middle points",
                         registered_log4_over_rho=delta, tested_log4_over_rho=delta,
                         source="R338 b22 colour_walk; FUSED middle face counted once"))
    np.testing.assert_allclose(roots, [0, .117281299468, .219239612428, .306066028985],
                               rtol=0, atol=6e-13)
    return roots, rows


def spectrum_receipts(spaces, colour_roots):
    model = run_path(str(HERE / "sixth_triples.py"))
    strengths, _, speeds, _, _ = model["native_inputs"]()
    held = strengths > 2*log(4/3)
    orbital = model["locked_with_rider"]
    output, other_terms = [], []
    with (HERE / "ground_spectrum.csv").open(encoding="utf-8", newline="") as stream:
        # Only composition, record and spin are used to select or predict anything.
        for row in csv.DictReader(stream):
            word, rec = row["content"], row["record"]
            ends = tuple(FLAVOURS.index(f) for f in word)
            common = dict(kind="spectrum position", composition=word, spin=row["spin"], record=rec)
            extension = "; conditional sixth-end continuation" if "t" in word else ""
            start = len(output)

            def receipt(key, end, text, old="", new=""):
                x, y, _, citation = RECEIPTS[key]
                info = edge_info(x, y, SHELL[end], spaces)
                output.append(dict(**common, case=key, end=FLAVOURS[end], **info,
                                   orbital_reading=text, registered_log4_over_rho=old,
                                   tested_log4_over_rho=new, source=citation+extension))

            if len(ends) == 2 and sum(held[e] for e in ends) == 1:
                rider, holder = sorted(ends, key=lambda e: held[e])
                if rec == "V":
                    old = orbital(strengths[holder]/2, strengths[rider])
                    receipt("T06/T07", rider, "native hold and turn; no full middle exchange", old, old)
                else:
                    receipt("T18", rider, "registered reversed hold or boundary; no full middle exchange")
            elif len(ends) == 3:
                e1, e2, rider = model["counted_pair"](ends, speeds, strengths)
                middle_count = (e1 == 2) + (e2 == 2)
                locked_rider = e1 == e2 and held[e1] and not held[rider]
                if locked_rider:
                    x, y, _, _ = RECEIPTS["T29"]
                    full = edge_info(x, y, SHELL[rider], spaces)["compressed_exchange_rank"] == 2
                    extra = strengths[rider] if full else 0.0
                    old = orbital(strengths[e1], strengths[rider])
                    new = orbital(strengths[e1]+extra/2, strengths[rider])
                    text = ("whole middle exchange and turn on same flag" if full else
                            "native turn; rider cannot carry both endpoints")
                    receipt("T29", rider, text, old, new)
                elif any(held[e] for e in ends) and middle_count and rec in ("a", "C"):
                    receipt("T24", 2, f"registered {middle_count}-line colour residue; no extra side event",
                            colour_roots[middle_count], colour_roots[middle_count])
                elif not any(held[e] for e in ends) and rec == "C":
                    m = ends.count(2)
                    output.append(dict(**common, case=f"{m} middle lines", family=1, end="s" if m else "",
                                       orbital_reading="whole colour root in the family base",
                                       registered_log4_over_rho=colour_roots[m],
                                       tested_log4_over_rho=colour_roots[m],
                                       source="R338 b22 three_of, Z; THE_TEN whole zero at C"))
                if any(held[e] for e in ends) and rec in ("a", "C"):
                    # The two-step clock and the spin cross entry were
                    # never one-member, one-step receipts (R282 sec. 107).
                    collective = []
                    if not locked_rider and SHELL[rider] == 2:
                        collective.append("T23")
                    if not locked_rider or rec == "C":
                        collective.append("T26/T27/T30")
                    for key in collective:
                        x, y, role, cite = RECEIPTS[key]
                        other_terms.append(dict(kind="collective source", composition=word,
                                                spin=row["spin"], record=rec, case=key,
                                                point_1=label(x), point_2=label(y),
                                                step="face " + label(x ^ y), orbital_reading=role,
                                                source=cite+extension))
            if len(output) == start:
                output.append(dict(**common, case="no one-end receipt in these source classes",
                                   orbital_reading="no additional orbital assignment",
                                   source="THE_TEN member receipt conditions; other terms use their own sources"+extension))
    assert len(output) == 168
    return output, other_terms


def main():
    spaces = reachable_spaces()
    geometry = edge_census(spaces)
    check_internal_circuits(spaces)
    catalogue = receipt_catalogue(spaces)
    check_carried_exchange(spaces)
    strength = run_path(str(HERE / "middle_return.py"))["inputs"]()[0][2]
    roots, colours = middle_walks(strength)
    positions, other_terms = spectrum_receipts(spaces, roots)
    changed = [r for r in positions if r.get("tested_log4_over_rho") != r.get("registered_log4_over_rho")]
    assert {(r["composition"], r["record"]) for r in changed} == {
        (word, rec) for word in ("scc", "sbb", "stt") for rec in ("a", "C")}
    with Path(__file__).with_suffix(".csv").open("w", encoding="utf-8", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=FIELDS)
        writer.writeheader()
        writer.writerows(geometry + catalogue + colours + positions + other_terms)
    print("Complete edges in the three reachable subspaces: 0, 15, 40 of 40.")
    print("Every directed middle edge has a genuine five-step first return. Internal root 2.")
    print("Middle colour walking roots log(4/rho):", *(f"{v:.12g}" for v in roots[1:]))
    print("168 positions by received comparison:", dict(Counter(r["case"] for r in positions)))
    for r in changed[::2]:
        print(r["composition"], r["registered_log4_over_rho"], "->", r["tested_log4_over_rho"])


if __name__ == "__main__":
    main()
