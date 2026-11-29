"""The charge-resolved one-body currents on all ground spin/flavour multiplets.

S- and S+ sum the four specified Pauli components, all represented daughters,
and the nine resolved up/down end changes. The time and space components have
equal weight here. Phase space, orbital form factors and radiative dressing
are not part of this algebraic strength. Pair rows are oriented q qbar.
"""

import csv
from collections import Counter
from itertools import combinations_with_replacement
from math import sqrt
from pathlib import Path

import numpy as np
from scipy import sparse

from neutral_returns import LABELS as NEUTRAL_ORDER, native_operator
from mpmath import mp
from sixth_current import WORDS, INDEX, FLAVOURS, ckm_matrix

ORDER = "udscbt"
PAULI = (np.eye(2), np.array([[0,1],[1,0]]),
         np.array([[0,-1j],[1j,0]]), np.diag([1,-1]))
MIXING = ckm_matrix()
WEIGHTS = {(u,d):abs(MIXING[i,j])**2 for i,u in enumerate("uct") for j,d in enumerate("dsb")}
HERE = Path(__file__).resolve().parent


def many_body_current(src, dst, spin):
    src_idx,dst_idx = ORDER.index(src),ORDER.index(dst)
    rows,cols,values = [],[],[]
    for k,word in enumerate(WORDS):
        count=Counter(word)
        for incoming in range(2):
            old=2*src_idx+incoming
            if count[old]==0:
                continue
            for outgoing in range(2):
                if spin[outgoing,incoming]==0:
                    continue
                new=2*dst_idx+outgoing
                altered=list(word)
                altered.remove(old)
                altered.append(new)
                rows.append(INDEX[tuple(sorted(altered))])
                cols.append(k)
                values.append(spin[outgoing,incoming]*sqrt(count[old]*(count[new]+1)))
    return sparse.csr_matrix((values,(rows,cols)),shape=(len(WORDS),len(WORDS)))


def maxentry(matrix):
    return abs(matrix.data).max(initial=0)


def check_triples():
    delta = sparse.csr_matrix((len(WORDS),len(WORDS)),dtype=complex)
    for (u,d),prob in WEIGHTS.items():
        gram=[sparse.csr_matrix(delta.shape,dtype=complex) for _ in range(2)]
        for spin in PAULI:
            current=many_body_current(u,d,spin)
            gram[0] += current.getH() @ current
            gram[1] += current @ current.getH()
        n,m=(np.sum(FLAVOURS==ORDER.index(f),axis=1) for f in (u,d))
        assert maxentry(gram[0]-sparse.diags(2*n*(m+2),dtype=float))<2e-13
        assert maxentry(gram[1]-sparse.diags(2*m*(n+2),dtype=float))<2e-13
        delta += prob*(gram[0]-gram[1])
    nup=np.isin(FLAVOURS,[ORDER.index(f) for f in "uct"]).sum(axis=1)
    assert maxentry(delta-sparse.diags(4*(2*nup-3),dtype=float))<2e-13


def elementary(src,dst,spin):
    mat=np.zeros((6,6))
    mat[ORDER.index(dst),ORDER.index(src)]=1
    return np.kron(mat,spin)


def check_pair_maps():
    # Row-major ordering represents [A,X] as A ⊗ I - I ⊗ A^T.
    eye=sparse.eye(12,format="csr")
    z=sparse.csr_matrix((144,144),dtype=complex)
    delta=z.copy()
    for (u,d),prob in WEIGHTS.items():
        for spin in PAULI:
            a=sparse.csr_matrix(elementary(u,d,spin))
            current=sparse.kron(a,eye,format="csr")-sparse.kron(eye,a.T,format="csr")
            delta += prob*(current.getH()@current-current@current.getH())
    diag=np.repeat([1 if t in "uct" else -1 for t in ORDER],2)
    assert maxentry(delta-sparse.diags(4*(diag[:,None]-diag[None,:]).ravel(),dtype=float)) < 2e-13


def pair_strength(mat,src,dst):
    norms=[]
    for spin in PAULI:
        a=elementary(src,dst,spin)
        transformed=a@mat-mat@a
        norms.append(float(np.vdot(transformed,transformed).real))
    return norms[0],sum(norms)


def rowbase(content,record):
    baryon=len(content)==3
    q3=[2 if v in "uct" else -1 for v in content]
    q=(sum(q3) if baryon else q3[0]-q3[1])//3
    return dict(content=content,record=record,charge=q,baryon_number=int(baryon))


def add_totals(row,minus,plus):
    row.update(total_lower_4=minus,total_raise_4=plus,difference_4=minus-plus,
               exact_difference=4*(2*row["charge"]-row["baryon_number"]))
    assert abs(minus-plus-row["exact_difference"])<3e-13
    return row


def fixed_row(content,record):
    baryon=len(content)==3
    row=rowbase(content,record)
    counts=Counter(content)
    minus,plus=0,0
    if not baryon:
        mat=elementary(content[1],content[0],PAULI[0 if record=="P" else 3])/sqrt(2)
    for (u,d),prob in WEIGHTS.items():
        if baryon:
            f,r=2*counts[u]*(counts[d]+2),2*counts[d]*(counts[u]+2)
        else:
            q,qbar=content
            f,r=4*((q==u)+(qbar==d)),4*((q==d)+(qbar==u))
            for a,b,target in ((u,d,f),(d,u,r)):
                time,total=pair_strength(mat,a,b)
                assert abs(total-target)<1e-13 and abs(4*time-target)<1e-13
        row[u+"_to_"+d],row[d+"_to_"+u]=prob*f,prob*r
        minus+=prob*f
        plus+=prob*r
    return add_totals(row,minus,plus)


def neutral_norms():
    out=[]
    with mp.workdps(70):
        h,*_=native_operator()
        vals,vec=mp.eigsy(h)
        for k in range(6):
            c=np.array([float(vec[NEUTRAL_ORDER.index(f),k]) for f in ORDER])
            c=c*np.sign(c[np.argmax(abs(c))])
            mat=np.kron(np.diag(c),PAULI[0]/sqrt(2))
            row=dict(mode=k+1,neutral_spin=0,mass_over_M=float(mp.sqrt(vals[k])))
            for (u,d),prob in WEIGHTS.items():
                target=(c[ORDER.index(u)]-c[ORDER.index(d)])**2
                tm,full=pair_strength(mat,u,d)
                rev,back=pair_strength(mat,d,u)
                assert max(abs(tm-target),abs(rev-target),abs(full-4*target),abs(back-full))<1e-13
                row["time_"+u+d]=prob*tm
                row["four_"+u+d]=prob*full
            if k==0:
                assert abs(row["time_ud"]-2*WEIGHTS["u","d"])<1e-14
            else:
                assert row["time_ud"]<1e-28
            out.append(row)
    return out


def write(name,rows):
    with (HERE/name).open("w",encoding="utf-8",newline="") as stream:
        writer=csv.DictWriter(stream,fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


def main():
    check_triples()
    check_pair_maps()
    rows=[]
    for pair in combinations_with_replacement(ORDER,2):
        rows.extend(fixed_row("".join(pair),record) for record in ("P","V"))
    for triple in combinations_with_replacement(ORDER,3):
        tags={1:("C",),2:("a","C"),3:("o","a","C")}[len(set(triple))]
        rows.extend(fixed_row("".join(triple),record) for record in tags)
    assert len(rows)==168
    write("ground_weak_strengths.csv",rows)
    modes=neutral_norms()
    write("weak_neutral_modes.csv",modes)
    print("168 configurations, 18 flavour-resolved strengths per configuration; all 364 and 144 states verified")
    print("six neutral modes; pure light time strength",modes[0]["time_ud"])


if __name__=="__main__":
    main()

