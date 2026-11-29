"""Recover the complete neutral spin-zero spectrum from charged endpoint returns.

The input mass-squared law and the elementary strengths are those of the
six-end source prescription in legacy_six_end. No tabulated mass or residue
is read. A channel is a definite internal end conversion, with its known
flavour matrix element divided out. Amplitudes are in units of the whole.
"""
import csv
from pathlib import Path

from mpmath import mp

import legacy_six_end as source


LABELS = source.LABELS
CHANNELS = [(i,j) for i in "uct" for j in "dsb"]
HERE = Path(__file__).resolve().parent


def column(label):
    e = mp.matrix(6, 1)
    e[LABELS.index(label)] = 1
    return e


def dot(a, b):
    return (a.T * b)[0]


def native_operator():
    inputs = source.article_quantities()
    decimal = lambda x: mp.mpf(str(x))
    baseline = decimal(inputs["pion_sq"])
    # The source vector subtraction vanishes identically for first-family ends.
    d = [baseline if source.FAMILY[t] == 0 else baseline +
         decimal(source.meson_vector(t, t, inputs))**2 - decimal(inputs["vector_sq"])
         for t in LABELS]
    v = mp.matrix([1/mp.sqrt((1,11,16)[source.FAMILY[t]]) for t in LABELS])
    strength = 3*decimal(inputs["k_m"])*mp.sqrt(629)/24
    return mp.diag(d)+strength*v*v.T, d, v, strength


def moment_sequence(h, source_vector, last):
    current = source_vector.copy()
    result = []
    for n in range(last+1):
        result.append(dot(source_vector, current))
        if n < last:
            current = h*current
    return result


def recover(moments, size):
    g = mp.matrix([[moments[i+j] for j in range(size)] for i in range(size)])
    s = mp.matrix([[moments[i+j+1] for j in range(size)] for i in range(size)])
    # The rows and columns of these two real moment matrices use the same units.
    l = mp.cholesky(g)
    inv = l**-1
    eigenvalues, modes = mp.eigsy(inv*s*inv.T)
    # The source itself is the first Krylov column; its norm is sqrt(m0).
    residues = [moments[0]*modes[0,i]**2 for i in range(size)]
    return list(eigenvalues), residues, min(l[i,i] for i in range(size))


def moment_rank(moments):
    for size in range(2,8):
        scaled = mp.matrix([[moments[i+j]/mp.sqrt(moments[2*i]*moments[2*j])
                             for j in range(size)] for i in range(size)])
        if min(mp.eigsy(scaled,eigvals_only=True)) < mp.mpf('1e-145'):
            return size-1
    raise ArithmeticError('A six-dimensional internal source cannot have seven poles')


def check_all_edges(h):
    tree = [("u","d"),("u","s"),("u","b"),("c","d"),("t","d")]
    t = mp.matrix(6,5)
    for i,(a,b) in enumerate(tree):
        t[:,i] = column(b)-column(a)
    _, r = mp.qr(t,mode="skinny")
    c0 = r**-1
    block = [c0.T*(t.T*h**k*t)*c0 for k in range(4)]
    a = block[1]
    bb = block[2]-a*a
    lam, modes = mp.eigsy(bb)
    assert lam[4] > 0 and max(abs(x) for x in lam[:4]) < mp.mpf("1e-140")
    b = mp.sqrt(lam[4])*modes[:,4]
    residual = block[3]-a**3-a*bb-bb*a
    c = dot(b,residual*b)/dot(b,b)**2
    assert mp.norm(residual-c*bb) < mp.mpf("1e-135")
    rebuilt = mp.matrix(6,6)
    rebuilt[:5,:5], rebuilt[:5,5], rebuilt[5,:5], rebuilt[5,5] = a,b,b.T,c
    return list(mp.eigsy(rebuilt,eigvals_only=True)),mp.sqrt(lam[4]),c


def evaluate():
    h,d,v,strength = native_operator()
    direct, vectors = mp.eigsy(h)
    pure = (column("d")-column("u"))/mp.sqrt(2)
    assert mp.norm(h*pure-d[0]*pure)<mp.eps*10
    blocks, coupling, last = check_all_edges(h)
    assert max(abs(x-y) for x,y in zip(blocks,direct)) < mp.mpf("1e-125")
    spectrum = []
    for i,value in enumerate(direct):
        spectrum.append(dict(mode=i+1,mass_over_M=mp.nstr(mp.sqrt(value),22),
                             mass_squared=mp.nstr(value,22)))
    channels = []
    for up,down in CHANNELS:
        b=column(down)-column(up)
        which=[i for i in range(6) if abs(dot(vectors[:,i],b))>mp.mpf("1e-90")]
        moments=moment_sequence(h,b,13)
        count=moment_rank(moments)
        assert count==len(which)
        recovered,residues,pivot=recover(moments,count)
        for i,idx in enumerate(which):
            delta=abs(direct[idx]-recovered[i])
            exact=dot(vectors[:,idx],b)**2
            assert delta<mp.mpf("1e-85") and abs(residues[i]-exact)<mp.mpf("1e-80")
        for n in (2*count,2*count+1):
            assert mp.almosteq(sum(w*x**n for w,x in zip(residues,recovered)),moments[n],
                               rel_eps=mp.mpf("1e-85"))
        strength_by_index=dict(zip(which,residues))
        for i,row in enumerate(spectrum):
            row["time_residue_"+up+down]=mp.nstr(strength_by_index.get(i,0),18)
            if (up,down)==("u","s"):
                row["mass_from_us_over_M"]=mp.nstr(mp.sqrt(recovered[i]),22)
        channels.append((up+down,count,mp.nstr(min(residues),9),mp.nstr(pivot,7)))
    assert dict((x[0],x[1]) for x in channels)=={
        "ud":1,"us":6,"ub":6,"cd":6,"cs":5,"cb":5,"td":6,"ts":5,"tb":5}
    # A cancellation away from the four protected isovector zeros would have
    # to occur at this single point for the u-s current (rank-one secular law).
    i,j=LABELS.index("u"),LABELS.index("s")
    x=(v[i]*d[j]-v[j]*d[i])/(v[i]-v[j])
    secular=1+strength*sum(v[k]**2/(d[k]-x) for k in range(6))
    assert abs(secular)>mp.mpf("0.05")
    return spectrum,channels,coupling,last,x,secular


def main():
    with mp.workdps(190):
        rows,channels,coupling,last,x,secular=evaluate()
        with (HERE/"neutral_returns.csv").open("w",encoding="utf-8",newline="") as stream:
            writer=csv.DictWriter(stream,fieldnames=list(rows[0]))
            writer.writeheader()
            writer.writerows(rows)
        for entry in channels:
            print(*entry)
        print("missing-direction coupling and diagonal",mp.nstr(coupling,13),mp.nstr(last,13))
        print("possible u-s zero, secular determinant factor",mp.nstr(x,14),mp.nstr(secular,14))
        for row in rows:
            print(row["mode"],row["mass_from_us_over_M"],row["time_residue_us"])


if __name__=="__main__":
    main()

