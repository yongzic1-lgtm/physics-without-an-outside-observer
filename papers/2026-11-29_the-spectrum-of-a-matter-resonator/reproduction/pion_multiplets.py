"""Charge partners of the archived baryon one-pion source, in units of M.

Run python -B pion_multiplets.py [--out FILE]. Requires registered_widths.py,
NumPy and SciPy. All masses, spin projectors, release factors and clocks are
the original CXJ5 functions in registered_widths.py. The table resolves the
22 historical width readings G092-G113 into exclusive charge channels, then
applies the same transition to their charge partners. For Xi'_Q the aligned,
spin-1/2 source uses the same ground Xi_Q receiver as the recorded spin-3/2
source. The archive already gives both parent mass records G044 and G047,
the spin-1/2 and spin-3/2 projectors, and the single-heavy emitter and clock.

Each group specifies the parent and daughter representation once. Charge
conservation, the operator and the positive two-body threshold select the
channels. The partial widths use the prescribed real-axis release at the
parent mass. A parent sum includes only the listed pion modes. A family sum
adds those numbers for distinct charged parents; neither sum includes other
possible products. Threshold-closed channels with a nonzero matrix element
are shown with zero width. Source: R345/CXJ5/RESULT.md sections "One opening"
and "Three ends releasing a lowest pair", and WIDTHS_ONE_WALK section
"Spin, momentum and colour". The original measured catalogue is not read.
"""

import argparse
import csv
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

import registered_widths as model
import numpy as np


@dataclass(frozen=True)
class Family:
    label: str
    sources: tuple
    receivers: tuple


def states(words, record):
    return tuple((word, record) for word in words)


def families():
    sigma_words = ("uus", "uds", "dds")
    xi_words = ("uss", "dss")
    result = [
        Family("Δ → Nπ", states(("uuu", "uud", "udd", "ddd"), "C"),
               states(("uud", "udd"), "a")),
        Family("Σ* → Λπ, Σπ", states(sigma_words, "C"),
               (("uds", "o"),) + states(sigma_words, "a")),
        Family("Ξ* → Ξπ", states(xi_words, "C"), states(xi_words, "a")),
    ]
    for q in "cb":
        sigma = ("uu"+q, "ud"+q, "dd"+q)
        xi = ("us"+q, "ds"+q)
        for record, suffix in (("a", ""), ("C", "*")):
            result.append(Family(f"Σ{q}{suffix} → Λ{q}π", states(sigma, record),
                                 (("ud"+q, "o"),)))
        for record, suffix in (("a", "′"), ("C", "*")):
            result.append(Family(f"Ξ{q}{suffix} → Ξ{q}π", states(xi, record),
                                 states(xi, "o")))
    return result


def charge(word):
    thirds = {"u": 2, "d": -1, "s": -1, "c": 2, "b": -1}
    total = sum(thirds[q] for q in word)
    assert total % 3 == 0
    return total // 3


def particle(word, record):
    suffix = {-1: "⁻", 0: "⁰", 1: "⁺", 2: "⁺⁺"}[charge(word)]
    heavy = next((q for q in word if q in "cb"), "")
    if not heavy:
        if "s" not in word:
            if record == "C":
                return "Δ"+suffix
            return {"uud": "p", "udd": "n"}[word]
        if word.count("s") == 2:
            return ("Ξ*" if record == "C" else "Ξ")+suffix
        if record == "o":
            return "Λ"
        return ("Σ*" if record == "C" else "Σ")+suffix
    if "s" in word:
        return "Ξ"+heavy+{"o": "", "a": "′", "C": "*"}[record]+suffix
    if record == "o":
        return "Λ"+heavy+suffix
    return "Σ"+heavy+("*" if record == "C" else "")+suffix


PIONS = {0: ("p0", "π⁰"), 1: ("p+", "π⁺"), -1: ("p+~", "π⁻")}
SPIN = {"o": "1/2", "a": "1/2", "C": "3/2"}


def labels_from_archive():
    labels = defaultdict(list)
    for i, (word, record, products) in model.BARYON_ROWS.items():
        for target, final_record, pion in products:
            labels[word, record, target, final_record, pion].append(i)
    return labels


def axial_strength(initial, final, pion):
    """Unpolarized transition strength; no laboratory direction is retained."""
    Ai = model.triple(*initial)
    Af = model.triple(*final)
    value = sum(np.linalg.norm(Af.conj().T @ op @ Ai)**2
                for op in model.baryon_emitter(pion)) / Ai.shape[1]
    exact = Fraction(float(value)).limit_denominator(192)
    assert abs(float(exact)-value) < 2e-13
    return exact


def check_inclusive_current():
    # Sum over all final states, including ones below threshold or at the
    # parent's own energy. This checks an internal strength, not a decay rate.
    plus = model.baryon_emitter("p+")
    minus = model.baryon_emitter("p+~")
    assert all(np.allclose(a.conj().T, b, atol=3e-14, rtol=0)
               for a,b in zip(plus, minus))
    difference = sum(a.conj().T @ a - b.conj().T @ b for a,b in zip(plus,minus))
    expected = [6*(sum(j//2 == 0 for j in state)-sum(j//2 == 1 for j in state))
                for state in model.fock]
    np.testing.assert_allclose(difference, np.diag(expected), atol=3e-13, rtol=0)


def make_table():
    check_inclusive_current()
    labels = labels_from_archive()
    reconstructed = defaultdict(float)
    rows = []
    forbidden = []
    for family in families():
        group = []
        for initial in family.sources:
            word, record = initial
            mi = model.baryon(*initial)
            if any(q in "cb" for q in word):
                clock = sum(model.ride(model.S[q]) for q in word if q not in "ud")
            else:
                clock = model.colour(word.count("s"))[0]
            parent_rows = []
            for final in family.receivers:
                other, final_record = final
                step_charge = charge(word)-charge(other)
                if step_charge not in PIONS:
                    continue
                pion, pname = PIONS[step_charge]
                x2 = axial_strength(initial, final, pion)
                if x2 == 0:
                    forbidden.append((initial,final,pion))
                    continue
                daughter, m_pi = model.baryon(*final), model.mass[pion]
                excess = mi-daughter-m_pi
                rate = model.line_width(mi, mi, m_pi, daughter, clock,
                                        [(m_pi, daughter, float(x2), model.load[pion])]).real
                momentum = model.k_of(mi, m_pi, daughter).real if excess > 0 else 0.
                assert (rate > 0 and momentum > 0) if excess > 0 else (rate == momentum == 0)
                register_ids = labels[word,record,other,final_record,pion]
                for exhibit in register_ids:
                    reconstructed[exhibit] += rate
                if register_ids:
                    origin = "term of registered pion width"
                elif record == "a" and "s" in word and any(q in "cb" for q in word):
                    mass_record = "G044" if "c" in word else "G047"
                    origin = f"new spin partner; parent mass family {mass_record}, same ground Ξ receiver"
                else:
                    origin = "charge partner of registered transition"
                mass_note = "sixth-order CXJ5 member masses"
                if final_record == "o" and "s" in other and any(q in "cb" for q in other):
                    mass_record = "G045" if "c" in other else "G048"
                    mass_note += f"; the two ground Ξ daughter charges share {mass_record}"
                parent_rows.append({
                    "family": family.label, "parent": particle(*initial),
                    "parent_word": word, "parent_record": record, "parent_J": SPIN[record],
                    "daughter": particle(*final), "daughter_word": other,
                    "daughter_record": final_record, "daughter_J": SPIN[final_record],
                    "pion": pname, "parent_m_over_M": mi, "daughter_m_over_M": daughter,
                    "pion_m_over_M": m_pi, "energy_above_threshold_over_M": excess,
                    "momentum_over_M": momentum, "X_squared": str(x2),
                    "partial_gamma_over_M": rate, "kinematics": "open" if excess > 0 else "closed",
                    "origin": origin, "mass_convention": mass_note,
                    "registered_width_ids": "|".join(f"G{i:03d}" for i in register_ids),
                })
            sum_width = sum(row["partial_gamma_over_M"] for row in parent_rows)
            sum_strength = sum(Fraction(row["X_squared"]) for row in parent_rows)
            for row in parent_rows:
                row["parent_pion_sum_gamma_over_M"] = sum_width
                row["parent_listed_X_squared_sum"] = str(sum_strength)
            group.extend(parent_rows)
        width_charge_sum = sum(row["partial_gamma_over_M"] for row in group)
        for row in group:
            row["sum_gamma_over_M_across_charge_states"] = width_charge_sum
        rows.extend(group)

    assert forbidden == [(("uds","C"),("uds","a"),"p0")]
    assert set(reconstructed) == set(range(92,114))
    for i, rate in reconstructed.items():
        np.testing.assert_allclose(rate, model.baryon_row(i), atol=0, rtol=3e-14)
        expected, unit = model.REGISTER_REFERENCE[i]
        in_M = float(expected)*model.REFERENCE_MEV_PER_UNIT[unit]/(model.REFERENCE_MEV_PER_BASE_STEP*model.Rp)
        np.testing.assert_allclose(rate, in_M, atol=0, rtol=3e-11)
    for row in rows:
        if row["parent"].startswith("Δ"):
            assert row["parent_listed_X_squared_sum"] == "8"
        if row["family"].startswith("Σc") or row["family"].startswith("Σb"):
            assert row["X_squared"] == "4"
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path(__file__).with_name("pion_multiplets.csv"))
    rows = make_table()
    with parser.parse_args().out.open("w", encoding="utf-8-sig", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=rows[0])
        writer.writeheader()
        for row in rows:
            writer.writerow({k: format(v, ".15g") if isinstance(v, (float, np.floating)) else v
                             for k,v in row.items()})
    print(f"{len(rows)} exclusive channels, {sum(r['kinematics']=='open' for r in rows)} open; "
          "all 22 historical baryon pion widths recovered, inclusive current checked on 220 states.")


if __name__ == "__main__":
    main()
