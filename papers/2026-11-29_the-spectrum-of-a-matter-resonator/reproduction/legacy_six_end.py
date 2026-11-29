"""The six-label HELD17/HELD20 main-line member equations, in units of the proton mass.

Run with Python and NumPy. No comparison table, archived spectrum, or external constants are inputs.
"""

import argparse
import csv
from itertools import combinations, combinations_with_replacement, product
from math import exp, log, pi, sqrt
from pathlib import Path

import numpy as np


LABELS = "udcstb"  # order of the six rows and of the retained family rays in HELD17
FAMILY = {label:index//2 for index,label in enumerate(LABELS)}
Q3 = {label:(2 if index%2==0 else -1) for index,label in enumerate(LABELS)}
ODD = sqrt(629)/24


def article_quantities():
    """The closed article formulas used in HELD17, evaluated directly in one proton unit."""
    first = lambda z: z**4*(1+z)/(16-8*z-3*z*z-3*z**3)
    signed = lambda z: -z**4/(16+3*z*z)
    gaps = [abs(x-y)/4 for x,y in combinations((0,1,2,3,19),2)]
    mean = lambda s: sum(exp(-s*g) for g in gaps)/len(gaps)
    f = 9/250
    nu = f/16
    overlap = (mean(nu)*mean(-nu))**(-1.5)
    returns = []
    for k in range(1,60):
        z = 4*(1j/4)**k
        returns.append(((-signed(z) if k%2 else first(z))*overlap**k).real)
    a, b, share = 5/38, 7/16, 15/74
    alpha = share*f/(1-nu*overlap/(297+sum(returns)))
    ratio = 1836 + log(5/2)/6 - a**5 - b*a**6
    neutron = (5/2)**(5*a**4 + 4*a**10 + 10*share*b*a**6)
    pion_sq = 38*overlap/ratio
    em = pi*alpha/(16*(1+alpha*b/13))
    vector_sq = 6*log((sqrt(313)-11)/6)
    # Both odd-level factors have P=-1, epsilon=0 and psi=1/2.
    p = exp(5*log(3) - 2*10/8 + log(mean(-nu))/6)
    q = exp(2.5*log(3) + 2*5/8 - 5*nu*(sum(gaps)/len(gaps))/4)
    eta = 295/296
    down = 3**1.5 * np.array([1/eta, p/eta, p*q])
    up = (17/37)*down*np.array([1, (3/2)**8, (3/2)**12])
    native = dict(zip(LABELS, (up[0],down[0],up[1],down[1],up[2],down[2])))
    excess = {t:native[t]*(eta if FAMILY[t]<=1 else 1)-native[LABELS[LABELS.index(t)%2]]*eta for t in LABELS}
    k_b = (3*b-1)/(3*(1+ODD))
    k_m = (vector_sq-pion_sq)/(1+3*ODD)
    return dict(ratio=ratio, neutron=neutron, pion_sq=pion_sq, em=em, vector_sq=vector_sq,
                k_b=k_b, k_m=k_m, meson_base=vector_sq-k_m, excess=excess)


def convert(x, count, departures, ratio):
    power = departures/320
    return 2/ratio * count**power * x**(1-power)


def meson_vector(q, r, inputs):
    X = [inputs["excess"][x] for x in (q,r)]
    families = [FAMILY[q],FAMILY[r]]
    ratio = inputs["ratio"]
    if sum(X):
        portions = [x/2 if f==2 else x for x,f in zip(X,families)]
        weights = [0.5 if f==2 else 1 for f in families]
        total = sum(portions)
        shared = 1800 * exp(sum(p*log(w) for p,w in zip(portions,weights))/total)
        amount = convert(total, shared, 60, ratio)
        amount += sum(convert(x/2,900,60,ratio) for x,f in zip(X,families) if f==2)
        assigned = [amount*x/sum(X) for x in X]
    else:
        amount, assigned = 0, [0,0]
    s = sqrt(inputs["meson_base"]/2)
    p1,p2 = [(s/(s+v))**2 for v in assigned]
    return amount+sqrt(inputs["meson_base"]+inputs["k_m"]*(p1*p2+(1-p1)*(1-p2)))


def baryon_terms(word, inputs):
    active = sorted((i for i,q in enumerate(word) if FAMILY[q]),
                    key=lambda i:(-FAMILY[word[i]], LABELS.index(word[i]), i))
    X = inputs["excess"]
    ratio = inputs["ratio"]
    allocated = np.zeros(3)
    n = len(active)
    for j,i in enumerate(active):
        clock, departures = (75/74,60) if j==0 else (295/296,59)
        allocated[i] = (1-(n-1)/2)*convert(X[word[i]]*clock,1836,departures,ratio)
    for i,j in combinations(active,2):
        total = X[word[i]]+X[word[j]]
        pair = convert(total*(75/74),1836,60,ratio)/2
        allocated[i] += pair*X[word[i]]/total
        allocated[j] += pair*X[word[j]]/total
    common = (1 if sum(Q3[q] for q in word) else inputs["neutron"])+3*inputs["k_b"]
    presence = (common/3)/(common/3+allocated)
    return common, allocated, presence


def baryon_levels(word, cell, inputs):
    common, held, presence = baryon_terms(word,inputs)
    strength=inputs["k_b"]
    pairs=list(combinations(range(3),2))
    if cell=="B56":
        spins=[strength*ODD*sum(sqrt(presence[i]*presence[j]) for i,j in pairs)]
    else:
        coeff={ij:strength*presence[ij[0]]*presence[ij[1]] for ij in pairs}
        amount=sum(coeff.values())
        if len(set(word))==3:
            # The two spin-1/2 eigenvalues of sum c_ij sigma_i.sigma_j, with magnetic multiplicities removed.
            a,b,c=coeff.values()
            offset=2*sqrt(((a-b)**2+(a-c)**2+(b-c)**2)/2)
            spins=[-amount-offset,-amount+offset]
        else:
            same=next((i,j) for i,j in pairs if word[i]==word[j])
            spins=[3*coeff[same]-2*amount]
    return [(common+sum(held)+spin,common,sum(held),spin) for spin in spins]


def tables():
    inputs = article_quantities()
    positions=[]
    diagonal={}
    def record(cell,word,member,value,kind):
        return dict(cell=cell,word=word,member=member,reading=kind,mass_m_p=f"{value:.15g}",
                    mass_m_e=f"{value*inputs['ratio']:.15g}")
    for q,r in product(LABELS,repeat=2):
        vector=meson_vector(q,r,inputs)
        squared=inputs["pion_sq"]+(inputs["em"] if Q3[q]!=Q3[r] else 0)+vector**2-inputs["vector_sq"]
        positions.append(record("PS",q+r,"single",sqrt(squared),"neutral diagonal before mixing" if q==r else "directed pair"))
        positions.append(record("V",q+r,"single",vector,"directed pair"))
        if q==r:
            diagonal[q]=squared
    # Original Young-tableau ordering. The two tableaux of a three-distinct word select its two levels.
    seen=set()
    for a in range(6):
        for b in range(a,6):
            for c in range(a+1,6):
                word=LABELS[a]+LABELS[b]+LABELS[c]
                multiset="".join(sorted(word))
                second=multiset in seen
                seen.add(multiset)
                levels=baryon_levels(word,"B70",inputs)
                tag=("upper" if second else "lower") if len(levels)==2 else "single"
                positions.append(record("B70",word,tag,levels[int(second)][0],"spin-1/2 branch"))
    for triple in combinations_with_replacement(LABELS,3):
        word="".join(triple)
        positions.append(record("B56",word,"single",baryon_levels(word,"B56",inputs)[0][0],"spin-3/2 branch"))
    # Replace the six diagonal PS entries by these modes when listing channel energies.
    landing=np.array([1/sqrt((1,11,16)[FAMILY[q]]) for q in LABELS])
    neutral_matrix=np.diag([diagonal[q] for q in LABELS])+3*inputs["k_m"]*ODD*np.outer(landing,landing)
    vals,vec=np.linalg.eigh(neutral_matrix)
    assert np.allclose(neutral_matrix@vec,vec*vals,atol=1e-10)
    neutral=[]
    for i,v in enumerate(vals):
        mass=sqrt(v)
        row=dict(mode=i+1,mass_m_p=f"{mass:.15g}",mass_m_e=f"{mass*inputs['ratio']:.15g}")
        row.update({f"weight_{q}":f"{p:.12g}" for q,p in zip(LABELS,np.abs(vec[:,i])**2)})
        neutral.append(row)
    charm=[]
    for q in "uds":
        for cell in ("B70","B56"):
            value,common,held,spin=baryon_levels(q+"cc",cell,inputs)[0]
            charm.append(dict(word=q+"cc",cell=cell,spin="1/2" if cell=="B70" else "3/2",
                              common_m_p=f"{common:.15g}",held_m_p=f"{held:.15g}",spin_term_m_p=f"{spin:.15g}",
                              mass_m_p=f"{value:.15g}",mass_m_e=f"{value*inputs['ratio']:.15g}"))
    assert [sum(r["cell"]==x for r in positions) for x in ("PS","V","B70","B56")]==[36,36,70,56]
    assert len(neutral)==6 and len(charm)==6
    return positions,neutral,charm


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path,default=Path(__file__).resolve().parent)
    out=parser.parse_args().out
    out.mkdir(parents=True, exist_ok=True)
    for group,rows in zip(("positions","neutral","charm"),tables()):
        with (out/f"legacy_six_end_{group}.csv").open("w",newline="",encoding="utf-8") as stream:
            writer=csv.DictWriter(stream,fieldnames=list(rows[0]))
            writer.writeheader()
            writer.writerows(rows)
        print(f"{len(rows):3d} {group}")
