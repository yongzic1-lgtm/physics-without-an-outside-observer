"""Recover six neutral energies using only a single internal return probability.

Positive frequencies solve the normalized second-order rest equation. The
probability derivatives are calculated as commutators before finding any gap.
The final absolute shift uses one rest value specified by the same model.
"""
import csv
from pathlib import Path

from mpmath import mp

from neutral_returns import column, native_operator, recover


HERE=Path(__file__).resolve().parent


def return_moments(h, nmax):
    energy=mp.sqrtm(h)
    assert mp.norm(energy*energy-h)<mp.mpf("1e-280")
    assert max(abs(mp.im(x)) for x in energy)<mp.mpf('1e-290')
    energy=energy.apply(mp.re)
    energy=(energy+energy.T)/2
    b=(column("s")-column("u"))/mp.sqrt(2)
    y=b*b.T
    cur=y.copy()
    result=[]
    for n in range(nmax+1):
        result.append(mp.fsum(y[i,j]*cur[j,i] for i in range(6) for j in range(6)))
        if n<nmax:
            derivative=energy*cur-cur*energy
            cur=energy*derivative-derivative*energy
    return result


def ordered_positions(gaps, tolerance):
    diameter=max(gaps)
    remainder=gaps.copy()
    remainder.remove(diameter)
    solutions=[]
    def place(placed,free):
        if not free:
            solution=sorted(placed)
            if len(solution)==6 and not any(max(abs(a-b) for a,b in zip(solution,x))<tolerance
                                            for x in solutions):
                solutions.append(solution)
            return
        longest=max(free)
        for new in (longest,diameter-longest):
            residual=free.copy()
            for old in placed:
                distance=abs(new-old)
                match=next((i for i,entry in enumerate(residual) if abs(entry-distance)<tolerance),None)
                if match is None:
                    break
                residual.pop(match)
            else:
                place(placed+[new],residual)
    place([mp.mpf(0),diameter],remainder)
    return solutions


def from_probability(moments,reference):
    # Six poles give at most fifteen positive gaps and one zero.
    values,weights,pivot=recover(moments,16)
    assert abs(values[0])<mp.mpf("1e-145") and pivot>0
    assert abs(sum(w*x**32 for w,x in zip(weights,values))/moments[32]-1)<mp.mpf("1e-140")
    roots=[mp.sqrt(x) for x in values[1:]]
    assert min(roots[i+1]-roots[i] for i in range(14))>mp.mpf("0.001")
    sol=ordered_positions(roots,mp.mpf("1e-40"))
    distances=lambda x,i,j: min(range(15),key=lambda k:abs(abs(x[i]-x[j])-roots[k]))
    acceptable=[]
    for x in sol:
        def coefficient(i,j):
            return weights[1+distances(x,i,j)]
        p0=mp.sqrt(coefficient(0,1)*coefficient(0,2)/(2*coefficient(1,2)))
        p=[p0]+[coefficient(0,i)/(2*p0) for i in range(1,6)]
        assert abs(sum(p)-1)<mp.mpf("1e-85")
        assert abs(sum(a*a for a in p)-weights[0])<mp.mpf("1e-85")
        assert max(abs(2*p[i]*p[j]-coefficient(i,j)) for i in range(6) for j in range(i))<mp.mpf("1e-85")
        # The light protected eigenvector has overlap +/-1/2 with the charged source.
        marked=[i for i in range(6) if abs(p[i]-mp.mpf("0.25"))<mp.mpf("1e-50")]
        assert len(marked)==1
        shifted=[reference + point-x[marked[0]] for point in x]
        if min(shifted)>0:
            acceptable.append((shifted,p))
    assert len(sol)==2 and len(acceptable)==1
    return roots,weights,acceptable[0],len(sol)


def main():
    with mp.workdps(320):
        h,d,*_=native_operator()
        moments=return_moments(h,32)
        # Anchor is the native light diagonal, measured in whole/turn units.
        roots,weights,(energies,p),orientations=from_probability(moments,mp.sqrt(d[0]))
        direct,basis=mp.eigsy(h)
        assert max(abs(e-mp.sqrt(x)) for e,x in zip(energies,direct))<mp.mpf("1e-110")
        ids=[]
        for k,gap in enumerate(roots):
            ij=min(((i,j) for i in range(6) for j in range(i+1,6)),
                   key=lambda pair:abs(energies[pair[1]]-energies[pair[0]]-gap))
            ids.append(dict(mode_i=ij[0]+1,mode_j=ij[1]+1,positive_gap_M=mp.nstr(gap,20),
                            cos_coefficient=mp.nstr(weights[k+1],20)))
        with (HERE/"neutral_return_probability.csv").open("w",encoding="utf-8",newline="") as stream:
            writer=csv.DictWriter(stream,fieldnames=list(ids[0]))
            writer.writeheader()
            writer.writerows(ids)
        print("constant term",mp.nstr(weights[0],15),"minimum gap separation",
              mp.nstr(min(b-a for a,b in zip(roots,roots[1:])),15),"orientation candidates",orientations)
        print("smallest nonzero cosine coefficient",mp.nstr(min(weights[1:]),15))
        for a,b in zip(energies,p):
            print(mp.nstr(a,17),mp.nstr(b,12))


if __name__=="__main__":
    main()

