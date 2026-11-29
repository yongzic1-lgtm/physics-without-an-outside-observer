"""Recompute the registered spectrum, five-label ground readings and doubly charmed triplet."""

import argparse
import csv
import json
import math
import os
from collections import Counter, defaultdict
from pathlib import Path

for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[name] = "1"

import numpy as np
from scipy.optimize import brentq

import b22_equations as basis
import mass_solver
from mass_channels import open_readings
from mass_register import full_ratio, heavy_partners, locked_shift, occupations, register_id, spectrum_entries


HERE = Path(__file__).resolve().parent
RECORD = {basis.RV: "P", basis.AL: "V", basis.AA: "a", basis.OO: "o", basis.CC: "C"}
SPIN = {"P":"0", "V":"1", "a":"1/2", "o":"1/2", "C":"3/2"}
LETTERS = dict(zip(basis.LAB_, "udscbt"))


def state_key(state):
    ends, record = state
    return "".join(LETTERS[e] for e in ends) + "/" + RECORD[record]


def format_value(value):
    return "" if value is None else format(float(value), ".16g")


def save_table(path, rows):
    with path.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


def mapping_tables():
    linked = defaultdict(list)
    mapped = {}
    for key, (indexes, record) in basis.ROW_THING_.items():
        gid = register_id(key)
        mapped[gid] = [(tuple(basis.LAB_[i] for i in ix), record) for ix in indexes]
        for state in mapped[gid]:
            linked[state].append(gid)
    assert len(linked) == 91
    return mapped, linked


def resolved_members(triple, aligned, values):
    resolved = {}
    for i, q in enumerate("ud"):
        resolved[q+"b/V"] = ("G010", aligned["one_holder"](4, i))
        for heavy, lo, hi in (("c","x044","x043"), ("b","x047","x046")):
            for record, key in (("a",lo), ("C",hi)):
                gid = register_id(key)
                pair = triple["components"][key]
                assert abs(sum(pair)/2 - values[gid]) < 1e-12
                resolved[q+"s"+heavy+"/"+record] = (gid, pair[i])
    assert abs((resolved["ub/V"][1]+resolved["db/V"][1])/2-values["G010"]) < 1e-12
    for center, gaps, words in (("G032",["G090","G089"],["uus","uds","dds"]), ("G041",["G091"],["uss","dss"])):
        differences = [0]+[values[g] for g in gaps]
        mid = values[center]
        def residual(low):
            return sum(math.log((low+d)/mid) for d in differences)
        low = brentq(residual, mid-max(differences), mid-min(differences), xtol=5e-15)
        assert abs(residual(low)) < 1e-13
        for word, diff in zip(words, differences):
            resolved[word+"/C"] = (center, low+diff)
    for heavy, g in (("c","G035"), ("b","G038")):
        resolved["ud"+heavy+"/C"] = (g, values[g])
    assert len(resolved) == 17
    return resolved


def charge_family(words, target, step, contact):
    """Charge-member zeros whose arithmetic mean is the specified family reading."""
    same = [math.comb(w.count("u"), 2)+math.comb(3-w.count("u"), 2) for w in words]
    def levels(base):
        return [math.sqrt(base**2*math.exp(2*k*step)+(n-same[0])*contact) for k,n in enumerate(same)]
    middle = lambda base: sum(levels(base))/len(words)
    base = brentq(lambda b: middle(b)-target, target/2, 3*target/2, xtol=5e-15)
    assert abs(middle(base)-target) < 2e-14
    return levels(base)


def extra_readings(triple, values, external):
    """Evaluate the separately specified historical member/charge and channel functions."""
    readings = {}
    for key, g in (("uu/P","G001"),("dd/P","G016"),("ss/P","G057"),("uu/V","G003"),("dd/V","G056")):
        meaning = "coupled-sector mode in the historical ordering"
        if g == "G003":
            meaning = "neutral vector face parameter sqrt(Re(z^2)) in the opening convention"
        readings[key] = (values[g], meaning, g)
    for key, g in (("ud/V","G004"),("dc/V","G014"),("cc/V","G023"),("bb/V","G027")):
        readings[key] = (external[g], "charged Breit-Wigner count" if g=="G004" else "real part of open-channel pole", "FORM_B "+g)
    for i, q in enumerate("ud"):
        for h, index, g in (("c",3,"G045"),("b",4,"G048")):
            readings[q+"s"+h+"/o"] = (values[g], "common value for two charge words", g)
            common = triple["U"](triple["n119"], index) + (triple["bR"] if index==4 else 0)
            departure, arrival = triple["spin"](i, i, index)
            low = common - 2*departure
            readings[q+q+h+"/a"] = (low, "charge member of specified spin relation", "three_of and THE_TEN cell X")
            readings[q+q+h+"/C"] = (low+3*arrival, "charge member of specified spin relation", "three_of and THE_TEN cell X")
    # THE_TEN and FORM_B constrain the arithmetic mean in this charge quartet.
    # The b22 family with one or two s labels above has its own geometric-mean equations.
    words = ("uuu","uud","udd","ddd")
    members = charge_family(words, values["G028"], triple["dt"], triple["D_odd"])
    for word, level in zip(words, members):
        readings[word+"/C"] = (level, "charge member at fixed family arithmetic mean", "THE_TEN decuplet_family")
    assert len(readings)==25
    return readings


def historical_conventions(model, terms, aligned, held, values):
    """Evaluate the earlier constructor's different holding, family and closed-pair conventions."""
    adjusted = {}
    for ns, words in ((1, ("uus","uds","dds")), (2, ("uss","dss"))):
        # Earlier light spin-1/2 equations fix the mean over the levels prior to the charge shifts.
        shifts = np.array([terms["r"]**((ns+1)*k) for k in range(len(words))])
        same = [math.comb(w.count("u"), 2)+math.comb(3-w.count("u"), 2) for w in words]
        electric = terms["eF"] * (np.array(same)-same[0])
        levels = terms["lev1"] if ns==1 else terms["lev2"]
        base = (np.mean(levels)-np.mean(electric))/np.mean(shifts)
        for word, v in zip(words, base*shifts+electric):
            adjusted[word+"/a"] = (v, "arithmetic family condition")
        members = charge_family(words, terms["Z"][ns], terms["dt"], terms["D_odd"])
        for word, v in zip(words, members):
            adjusted[word+"/C"] = (v, "arithmetic family condition")
    # R282 positions.tsv used the real closed zeros for these rows, prior to the pole calculation.
    # The charged rho entry used its explicit Breit-Wigner count instead.
    thresholds = {
        "dc/V":aligned["one_holder"](3,1),
        "cc/V":aligned["two_holders"](3,3),
        "bb/V":aligned["two_holders"](4,4),
        "cc/P":held["C0"] + model["hold_zero"](2*held["S"][3]),
        "bb/P":held["C0"] + model["kept_zero"](2*held["S"][4],held["jm"]),
    }
    for key, v in thresholds.items():
        adjusted[key] = (v, "closed two-end zero")
    S = held["S"]
    shift = lambda s,t: model["hold_zero"](s)+model["hold_zero"](t)-model["hold_zero"](s+t)
    for prefix, gids in (("ucb",("C K76","C K77","C K78")), ("scb",("C K79","C K80","C K81"))):
        for record, gid in zip("oaC", gids):
            adjusted[prefix+"/"+record] = (values[gid]+shift(S[3],S[4]), "separate heavy-end returns")
    for word, i, j, ids in (("ccc",3,3,("C K62",)), ("bbb",4,4,("C K75",)),
                            ("ccb",3,4,("C K82","C K83")), ("cbb",4,3,("C K84","C K85"))):
        records = "C" if len(ids)==1 else "aC"
        for record,gid in zip(records, ids):
            adjusted[word+"/"+record] = (values[gid]+shift(2*S[i],S[j]), "locked pair and spectator returned separately")
    return adjusted


def compute(output):
    model = basis.two_systems(0, 1, 1j, joint=True)
    fixed = mass_solver.upstream(model)
    sixth, full = full_ratio(model, fixed[1])
    vec0, res0, _, _ = mass_solver.evaluate(model, fixed, fixed[1][6])
    vec, res, _, _ = mass_solver.evaluate(model, fixed, float(full))
    mass_row = 11 + len(model["shared"])*(1+len(model["cand"])) + 4+3+len(model["passes_"])+6
    other = max(abs(np.delete(res, mass_row)))
    assert (len(vec),len(res))==(254,265) and max(abs(res0))<1e-11 and other<1e-11
    assert abs(res[mass_row]-(float(full)-fixed[1][6]))<5e-13
    original,_ = spectrum_entries(model, vec0, float(sixth))
    registered, values = spectrum_entries(model, vec, float(full))
    idx = sum(model["n_"+k] for k in ("two","matter","weak","neutral","five"))
    base_idx = idx+model["n_held"]+model["n_aligned"]
    matter = vec[model["n_two"]:]
    held = model["held_of"](*vec[idx:idx+2], fixed[-1], model["f"], matter)
    triple = model["three_of"](held, vec[base_idx:base_idx+4], matter[8], matter[1], return_terms=True)
    aligned = model["aligned_of"](held, fixed[4][1], return_terms=True)
    components = resolved_members(triple, aligned, values)
    partners = {state_key(k):v for k,v in heavy_partners(triple, values, model["hold_zero"]).items()}
    external = open_readings(model, basis, matter, aligned, held, values)
    additional = extra_readings(triple, values, external)
    earlier = historical_conventions(model, triple, aligned, held, values)
    mapped, linked = mapping_tables()

    # This manifest contains only names / kinds. It is opened after all numerical evaluation.
    labels = json.loads((HERE/"mass_labels.json").read_text(encoding="utf-8"))
    outputs = []
    for gid, (variable, v) in registered.items():
        old = original[gid][1]
        desc = labels["register"][gid]
        outputs.append(dict(register_id=gid, variable=variable, kind=desc["kind"], quantity=desc["quantity"],
                            sixth_m_p=format_value(old), full_m_p=format_value(v), sixth_m_e=format_value(old*float(sixth)),
                            full_m_e=format_value(v*float(full)), mapped_configurations="|".join(map(state_key,mapped.get(gid,[])))))
    assert Counter(x["kind"] for x in outputs)=={"meson rest energy":23,"baryon rest energy":25,"hadron mass difference":29,
                                                  "three-end baryon forecast":20,"excited heavy-pair mass":20}
    rows=[]
    for state in occupations(basis.LAB_[:5]):
        ends,rec=state
        key=state_key(state)
        word,record=key.split("/")
        sources = linked[state]
        pure = pole = other_branch = None
        q3 = [2 if e.startswith("k") else -1 for e in ends]
        numerator = q3[0]-q3[1] if len(ends)==2 else sum(q3)
        assert numerator % 3 == 0
        if key in components:
            gid, v = components[key]
            assert gid in sources
            grade, meaning, method, pure = "component or simultaneous differences", "resolved rest level", gid, v
        elif len(sources)==1 and len(mapped[sources[0]])==1:
            method=sources[0]
            v=values[method]
            if method in {"G022","G026"}:
                grade, meaning, pole = "specified open pole", "real part of open-channel pole", v
            else:
                grade, meaning, pure = "one-to-one register", "rest level", v
        else:
            grade = "shared or mixed register" if sources else "no original b22 rest register"
            if key in partners:
                v,diff,control=partners[key]
                meaning, method = "three-end member with shared holding", "three_of, control "+control
                other_branch = v+diff
            else:
                v,meaning,method = additional[key]
        assert v > 0
        previous,previous_rule = earlier.get(key, (v,"same reading"))
        if other_branch is not None:
            previous, previous_rule = other_branch, "earlier holding evaluated on previously absent word"
        rows.append(dict(word=word, end_labels=" ".join(ends), record=record, J=SPIN[record], Q=numerator//3,
                         conjugate_Q=-numerator//3, display_name=labels["configurations"][key],
                         original_b22_status=grade, original_b22_links="|".join(sources),
                         reading=meaning, reading_source=method, reading_m_p=format_value(v),
                         reading_m_e=format_value(v*float(full)),
                         b22_resolved_rest_m_p=format_value(pure), b22_open_real_m_p=format_value(pole),
                         separate_holding_m_p=format_value(other_branch), earlier_reading_m_p=format_value(previous),
                         earlier_rule=previous_rule, originally_tabulated="no" if key in partners else "yes"))
    grades = Counter(x["original_b22_status"] for x in rows)
    assert grades=={"one-to-one register":54, "component or simultaneous differences":17, "specified open pole":2,
                    "shared or mixed register":18, "no original b22 rest register":14}
    assert len(rows)==len(set((row["word"],row["record"]) for row in rows))==105
    assert sum(x["separate_holding_m_p"]!="" for x in rows)==len(partners)==7
    assert len([r for r in rows if len(r["word"])==2])==30
    by_key = {r["word"]+"/"+r["record"]:r for r in rows}
    charm = []
    for heavy in (3,4):
        for light in (0,1,2):
            quotient = locked_shift(triple["S"][heavy], triple["S"][light])
            direct = model["pair_held_one_turns"](triple["S"][heavy], triple["S"][light])
            assert abs(quotient-direct) < 2e-12
            entry = triple["P"](triple["n119"])+quotient+model["r_net"]*triple["In"][light]
            assert abs(entry-triple["Lmix"](heavy,light)) < 2e-12
    for i, light in enumerate("uds"):
        lo = triple["Lmix"](3,i)
        delta = 3*triple["spin"](3,3,i)[0]
        gid = (("G049","C K59"),("",""),("C K60","C K61"))[i]
        for rec, val, check in zip("aC", (lo,lo+delta), gid):
            assert abs(val-float(by_key[light+"cc/"+rec]["reading_m_p"])) < 4e-14
            if check:
                assert abs(val-values[check]) < 1e-13
            charm.append(dict(word=light+"cc", record=rec, J=SPIN[rec], Q=by_key[light+"cc/"+rec]["Q"], b22_register=check,
                              mass_m_p=format_value(val), mass_m_e=format_value(val*float(full)), split_m_p=format_value(delta)))
    output.mkdir(parents=True, exist_ok=True)
    save_table(output/"registered.csv", outputs)
    save_table(output/"configurations.csv", rows)
    save_table(output/"doubly_charmed.csv", charm)
    print(f"Sixth-order m_p/m_e = {sixth}\nAll-orders m_p/m_e  = {full}")
    print(f"254 variables, 265 residuals. Original maximum {max(abs(res0)):.3g}. Replaced ratio row {mass_row+1}, other maximum {other:.3g}.")
    print(f"{len(outputs)} registered quantities; {len(rows)} five-label readings; {len(partners)} additional shared/separate-holding comparisons; {len(charm)} doubly charmed levels.")
    return outputs, rows, charm


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path,default=HERE,help="output directory (default: this script's directory)")
    compute(parser.parse_args().out)
