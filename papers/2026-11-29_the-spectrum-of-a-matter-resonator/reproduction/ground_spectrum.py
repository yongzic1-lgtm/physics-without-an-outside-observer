"""Assemble all ground configurations with their defined observables.

Run after regenerating the component CSVs. Mass-source and current-eigenvalue
columns refer to independent operators. A current block is repeated on both
mass records when their common spin/flavour block is two-dimensional.
"""
import csv
from collections import Counter, defaultdict
from pathlib import Path


HERE = Path(__file__).resolve().parent
TAGS = ("k0", "h0", "h1", "k1", "h2", "k2")
LETTER = dict(zip(TAGS, "udscbt"))
ORDER = {tag: i for i,tag in enumerate(TAGS)}
FIELDS = ("content", "end_labels", "relative_roles", "spin", "record",
          "charge_e", "conjugate_charge_e", "baseline_source_m_over_M",
          "baseline_observable", "shared_middle_source_m_over_M",
          "transverse_middle_source_m_over_M", "current_time_block_eigenvalues",
          "magnetic_degeneracy", "detail_table")


def read(name):
    with (HERE / name).open(encoding="utf-8-sig", newline="") as src:
        return list(csv.DictReader(src))


def make_row(labels, spin, record, charge, baseline, meaning, detail):
    tags = labels.split()
    assert sorted(tags, key=ORDER.get) == tags
    return dict(content="".join(LETTER[t] for t in tags), end_labels=labels,
                relative_roles="end and conjugate" if len(tags) == 2 else "three ends",
                spin=spin, record=record, charge_e=charge, conjugate_charge_e=-int(charge),
                baseline_source_m_over_M=baseline, baseline_observable=meaning,
                shared_middle_source_m_over_M="", transverse_middle_source_m_over_M="",
                current_time_block_eigenvalues="", magnetic_degeneracy={"0":1,"1":3,"1/2":2,"3/2":4}[spin],
                detail_table=detail)


def main():
    rows = [make_row(r["end_labels"],r["J"],r["record"],r["Q"],r["reading_m_p"],
                     r["reading"],"configurations.csv") for r in read("configurations.csv")]
    for r in read("sixth_pairs.csv"):
        record = {"0":"P","1":"V"}[r["J"]]
        rows.append(make_row(r["end"]+" "+r["conjugated_end"],r["J"],record,r["charge"],
                             r["closed_energy_over_M_highest_grade"],
                             "sixth-end conditional closed source, "+r["reading"],"sixth_pairs.csv"))
    for r in read("sixth_triples.csv"):
        rows.append(make_row(r["word"],r["spin"],r["record"],r["electric_weight"],
                             r["retained_shared_m_over_M"],
                             "sixth-end shared-history static source with retained spin pair",
                             "sixth_triples.csv"))
    assert len(rows) == 168 and Counter(r["spin"] for r in rows) == {"0":21,"1":21,"1/2":70,"3/2":56}

    currents = defaultdict(list)
    for r in read("sixth_current_source.csv"):
        currents[r["endpoint_labels"],r["J"]].append(r["time_current_eigenvalue"])
    assert sum(map(len,currents.values())) == 63
    index = {(r["end_labels"],r["record"]): r for r in rows}
    assert len(index) == 168
    for r in rows:
        if "k2" in r["end_labels"].split():
            values = currents[r["end_labels"],r["spin"]]
            assert values
            r["current_time_block_eigenvalues"] = " | ".join(sorted(values,key=float))

    def record_middle(labels,spin_record,base,parallel,transverse):
        r = index[labels,spin_record]
        assert abs(float(r["baseline_source_m_over_M"])-float(base)) < 2e-10
        assert float(parallel) < float(transverse)
        r.update(shared_middle_source_m_over_M=parallel,transverse_middle_source_m_over_M=transverse)

    for r in read("middle_return.csv"):
        if r["rider"] == "h1":
            labels = " ".join(sorted(r["held_pair"].split()+[r["rider"]],key=ORDER.get))
            record_middle(labels,r["record"],r["registered_m_over_M"],
                          r["parallel_m_over_M"],r["transverse_m_over_M"])
    for r in read("top_middle.csv"):
        record_middle(r["word"],r["record"],r["baseline_m_over_M"],
                      r["parallel_m_over_M"],r["transverse_m_over_M"])
    assert sum(bool(r["shared_middle_source_m_over_M"]) for r in rows) == 6
    rows.sort(key=lambda r:(len(r["end_labels"].split()),[ORDER[t] for t in r["end_labels"].split()],
                            ("P","V","o","a","C").index(r["record"])))
    with (HERE/"ground_spectrum.csv").open("w",encoding="utf-8",newline="") as out:
        writer = csv.DictWriter(out,fieldnames=FIELDS,lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    print("Wrote 168 ground configurations, 63 sixth-end current records and six middle-level tests.")


if __name__ == "__main__":
    main()
