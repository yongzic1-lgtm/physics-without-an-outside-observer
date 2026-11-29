"""Ground-state charged-current thresholds for all 63 states containing k2.

Run python -B sixth_thresholds.py beside ground_spectrum.csv, elementary_returns.csv
and sixth_triples.py (NumPy/SciPy). Units are the common rest scale M throughout.
The transition is one quark-current insertion, including insertions on a spectator.
The emitted W, a charged lepton and light neutrino, or a charged ground meson
balances the change of charge. Meson product columns are purely kinematic: the
vacuum-to-meson matrix elements are not specified by the thresholds. Rows treat
parent and remnant as mass shells at their listed
closed-source readings; intrinsic line widths, off-shell tails and rates are absent.
The exact band classification is conditional on E_i^2=m_i^2-6 log T on a common
static covering for all daughters. The file also reports the unbounded chart.

The step T=(A+sqrt(A^2-16))/8 with A=|sum exp(i theta_j)| for five phases,
theta_h=0 and sum theta_j=0. Two opposite phase vectors achieve the whole band.
For three products theta(e1-e2),theta(e2-e3),theta(e3-e1), with e1,e2,e3 in the
four non-h coordinates, sum to zero. All have A=3+2 cos(theta); 0<=theta<=pi/3
attains every common kappa from 0 to sqrt(6 log 2), so the sums of individual
minimum and maximum energies are simultaneously attained. Including the second
real Bass root conditionally extends the envelope to sqrt(12 log 2), returning
from the fold to zero phases on that root. It is not the retained transfer.
Every N>=2 is a sum of twos and threes, so juxtaposing these momentum-balanced
paths also attains the full energy interval for any N products. The last
columns count the least number of additional massless neutral quanta which
makes the indicated final state kinematically possible. They assert no emission
matrix element.

Internal norms are squared charged-current time and three spin-current components
averaged over initial spin projections and summed over final spin projections,
prior to the mixing factor, in the indicated retained-pair basis; no orbital
matrix element is assumed. For the two neutral light vector entries only the
kinematic positions are known here: use their shared unresolved subspace.
For the twin-t spectator family alone, the last field gives the electron
allowed-beta phase integral in the no-recoil limit with one massless neutrino,
without Coulomb or radiative corrections. Separating this integral from the
two spin columns keeps the reduced vector and axial amplitudes free.
"""

import csv
import math
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path

import numpy as np
from scipy.integrate import quad

from sixth_triples import counted_pair, native_inputs

HERE = Path(__file__).resolve().parent
FLAVOURS = "udscbt"
UP, DOWN = "uct", "dsb"
LIMITS = {"cover": math.sqrt(6*math.log(2)), "both_real": math.sqrt(12*math.log(2))}
LEPTONS = ("electron","muon","tau")


def read(name):
    with (HERE/name).open(encoding="utf-8-sig",newline="") as src:
        return list(csv.DictReader(src))


def canonical(word):
    return "".join(sorted(word,key=FLAVOURS.index))


def weak_entries():
    def rotation(i,j,sine,phase=0.):
        r = np.eye(3,dtype=complex)
        z = sine*np.exp(1j*phase)
        r[np.ix_((i,j),(i,j))] = [[math.sqrt(1-sine*sine), z.conjugate()],[-z,math.sqrt(1-sine*sine)]]
        return r
    ckm = rotation(1,2,1/24) @ rotation(0,2,3/800,np.angle(7+16j)) @ rotation(0,1,9/40)
    assert np.allclose(ckm.conj().T@ckm,np.eye(3))
    return {(f,g):float(abs(ckm[i,j])**2) for i,u in enumerate(UP) for j,d in enumerate(DOWN)
            for f,g in ((u,d),(d,u))}


def normal(values):
    norm = math.sqrt(sum(abs(v)**2 for v in values.values()))
    assert norm>1e-12
    return {k:v/norm for k,v in values.items() if abs(v)>1e-13}


def spin_actions(ket, flavour, target, position=None):
    """I, sigma_z, sigma_x, sigma_y in either symmetric three-end or oriented pair space."""
    maps = [defaultdict(complex) for _ in range(4)]
    for w,amp in ket.items():
        for i,(f,s) in enumerate(w):
            if f!=flavour or (position is not None and i!=position):
                continue
            if len(w)==3 and (f,s) in w[:i]:
                continue
            for flip in (False,True):
                to = (target,1-s if flip else s)
                norm = math.sqrt(w.count((f,s))*(w.count(to)+1)) if len(w)==3 else 1.
                moved = list(w)
                moved[i]=to
                key = tuple(sorted(moved) if len(w)==3 else moved)
                if flip:
                    maps[2][key]+=amp*norm
                    maps[3][key]+=amp*norm*(1j if s==0 else -1j)
                else:
                    maps[0][key]+=amp*norm
                    maps[1][key]+=amp*norm*(1 if s==0 else -1)
    return maps


def spins_for(strengths,speeds):
    @lru_cache(None)
    def multiplet(word,record):
        if len(word)==2:
            raw = {(0,1):1,(1,0):-1} if record=="P" else {(0,0):1}
            order=word
        else:
            ix=tuple(FLAVOURS.index(q) for q in word)
            p=counted_pair(ix,speeds,strengths)
            order="".join(FLAVOURS[i] for i in p)
            raw={"C":{(0,0,0):1},"a":{(0,0,1):2,(0,1,0):-1,(1,0,0):-1},
                 "o":{(0,1,0):1,(1,0,0):-1}}[record]
        state=defaultdict(float)
        for bits,c in raw.items():
            w=tuple(zip(order,bits))
            if len(w)==3:
                w=tuple(sorted(w))
                c*=math.sqrt(math.prod(math.factorial(v) for v in Counter(w).values()))
            state[w]+=c
        state=normal(state)
        out=[state]
        dimension={"C":4,"a":2,"o":2,"V":3,"P":1}[record]
        for _ in range(dimension-1):
            nxt=defaultdict(float)
            for w,v in state.items():
                for i,(f,s) in enumerate(w):
                    if s or (len(w)==3 and (f,s) in w[:i]):
                        continue
                    ws=list(w)
                    ws[i]=(f,1)
                    factor=math.sqrt(w.count((f,0))*(1+w.count((f,1)))) if len(w)==3 else 1
                    nxt[tuple(sorted(ws) if len(w)==3 else ws)]+=v*factor
            state=normal(nxt)
            out.append(state)
        return tuple(out)
    return multiplet


def strip_band(mother,products,cap):
    low=sum(products)
    if mother<=low:
        return "below"
    if cap is not None and mother>=sum(math.hypot(m,cap) for m in products):
        return "above"
    return "open"


def extra_massless(mother,products,cap):
    if mother<=sum(products):
        return ""
    upper=sum(math.hypot(m,cap) for m in products)
    extra=max(0,math.floor((mother-upper)/cap)+1)
    assert mother<upper+extra*cap and (extra==0 or mother>=upper+(extra-1)*cap)
    return extra


def allowed_beta_phase(release,lepton):
    if release<=lepton:
        return 0.
    ratio=lepton/release
    integral=quad(lambda x:x*math.sqrt((x-ratio)*(x+ratio))*(1-x)**2,
                  ratio,1.,epsabs=2e-16,epsrel=3e-13)[0]
    return release**5*integral


def projected_spin_norms(currents,multiplet,word,records):
    """The multiplets must exhaust each reachable one-current spin ket."""
    result={}
    for rec in records:
        projected=np.zeros(4)
        for c in currents:
            for k,channel in enumerate(c):
                for ket in multiplet(word,rec):
                    amplitude=sum(v.conjugate()*channel.get(key,0.) for key,v in ket.items())
                    projected[k]+=abs(amplitude)**2
        result[rec]=projected/len(currents)
    direct=sum((np.array([sum(abs(v)**2 for v in channel.values()) for channel in c])
                for c in currents),np.zeros(4))/len(currents)
    assert np.allclose(sum(result.values()),direct,atol=1e-10,rtol=1e-12),(word,records,direct,result)
    return result


def check_common_shell():
    """Closed, momentum-balanced two- and three-product paths reach the upper endpoints."""
    unit=np.eye(5)
    for triple in (False,True):
        cycle=(0,1,2,0) if triple else (0,1,0)
        transfers=[]
        for theta in np.linspace(0.,math.pi/3,65):
            angles=np.array([theta*(unit[i]-unit[j]) for i,j in zip(cycle,cycle[1:])])
            assert np.allclose(angles.sum(axis=0),0.)
            A=np.abs(np.exp(1j*angles).sum(axis=1))
            assert np.allclose(A,3+2*math.cos(theta)) and min(A)>=4-1e-12
            a=A[0]
            discr=math.sqrt(max(0.,(a-4)*(a+4)))
            transfers.append(np.sqrt(-6*np.log(np.array([(a+discr)/8,(a-discr)/8]))))
        root=np.array(transfers)
        assert np.allclose(root[0],[0.,LIMITS['both_real']])
        assert np.allclose(root[-1],[LIMITS['cover']]*2,atol=6e-8)
        assert np.all(np.diff(root[:,0])>0) and np.all(np.diff(root[:,1])<0)


def process():
    states=read("ground_spectrum.csv")
    e=read("elementary_returns.csv")
    properties={(r["sector"],r["observable"]):float(r["value_in_m_p_units"]) for r in e if r["value_in_m_p_units"]}
    mw=properties["weak contact","W pair"]
    nl=[properties["neutral two-point","light "+str(j)] for j in (1,2,3)]
    leptons={name:properties["charged lepton",name] for name in LEPTONS}
    weights=weak_entries()
    strengths,_,speeds,_,_=native_inputs()
    multiplet=spins_for(strengths,speeds)
    grouped=defaultdict(list)
    for r in states:
        grouped[r["content"]].append(r)
    parents=[r for r in states if "t" in r["content"]]
    assert len(parents)==63
    charged_mesons={1:[], -1:[]}
    for u in UP:
        for d in DOWN:
            for row in grouped[canonical(u+d)]:
                assert abs(float(row['charge_e']))==1
                m=float(row['baseline_source_m_over_M'])
                for sign,(q,anti) in ((1,(u,d)),(-1,(d,u))):
                    charged_mesons[sign].append((q+' anti-'+anti+'/'+row['record'],m))
    assert len(charged_mesons[1])==len(charged_mesons[-1])==18
    neutral={}
    for row in e:
        if row["sector"]=="neutral two-end meson":
            mode=min((g for g in states if g["content"] in ("uu","dd","ss") and g["record"]=="P"),
                     key=lambda g:abs(float(g["baseline_source_m_over_M"])-float(row["value_in_m_p_units"])))
            for term in row["squared_mode_components"].split(" | "):
                axis,w=term.split("=")
                q={"k0":"u","h0":"d","h1":"s"}[axis.split("-")[0]]
                neutral[q,mode["content"]]=float(w) if float(w)>1e-14 else 0.
    results=[]
    for parent in parents:
        word,rec=parent["content"],parent["record"]
        mass=float(parent["baseline_source_m_over_M"])
        initial=multiplet(word,rec)
        active=enumerate(word) if len(word)==2 else ((None,f) for f in sorted(set(word)))
        for pos,f in active:
            for target in (DOWN if f in UP else UP):
                new=list(word); new[word.index(f) if pos is None else pos]=target
                finalword="".join(new); composition=canonical(finalword)
                chosen=list(grouped[composition])
                if len(word)==2 and finalword[0]==finalword[1] and finalword[0] in "uds":
                    q=finalword[0]
                    chosen=[row for row in chosen if row["record"]!="P"]
                    chosen += [row for wn in ("uu","dd","ss") for row in grouped[wn]
                               if row["record"]=="P" and neutral[q,wn]>0.]
                    if q in "ud":
                        chosen += [row for wn in ("uu","dd") if wn!=composition for row in grouped[wn] if row["record"]=="V"]
                currents=[spin_actions(ket,f,target,pos) for ket in initial]
                multiplets={r['record'] for r in grouped[composition]}
                norms=projected_spin_norms(currents,multiplet,finalword if len(word)==2 else composition,multiplets)
                for final in chosen:
                    outrec=final["record"]
                    power=norms[outrec]
                    charge,spin=float(power[0]),float(power[1:].sum())
                    projection=1.; scope="retained spin and flavour"
                    if len(word)==2 and len(set(finalword))==1 and finalword[0] in "uds":
                        if outrec=="P":
                            projection=neutral[finalword[0],final["content"]]
                            scope="coupled three-light neutral mode"
                        elif finalword[0] in "ud":
                            projection=None; scope="neutral-vector flavour projection unresolved"
                    if projection is not None:
                        charge*=projection;spin*=projection
                    if charge+spin<1e-11:
                        continue
                    emsign=(1 if f in UP else -1)*(-1 if pos==1 else 1)
                    orientation="q q q" if pos is None else ("as table" if finalword==composition else "conjugate")
                    if len(word)==2 and finalword[0]==finalword[1]:
                        orientation="neutral"
                    dm=float(final["baseline_source_m_over_M"]); release=mass-dm
                    role=("quark" if pos==0 else "antiquark") if len(word)==2 else "symmetric sum"
                    r=dict(parent=word,parent_record=rec,active_end=f,changed_to=target,active_role=role,
                           t_change=finalword.count("t")-word.count("t"),emitted_charge_e=emsign,
                           daughter=final["content"],daughter_record=outrec,daughter_orientation=orientation,
                           daughter_flavour_component=finalword,internal_scope=scope,CKM_squared=weights[f,target],
                           time_spin_norm=charge if projection is not None else "",axial_spin_norm=spin if projection is not None else "",
                           parent_mass_over_M=mass,daughter_mass_over_M=dm,Q_over_M=release,W_rest_surplus_over_M=release-mw)
                    if mass>mw+dm:
                        r["unbounded_W_recoil_over_M"]=math.sqrt((mass-dm-mw)*(mass+dm+mw)*(mass-dm+mw)*(mass+dm-mw))/(2*mass)
                    else:
                        r["unbounded_W_recoil_over_M"]=""
                    for name,cap in (("unbounded",None),*LIMITS.items()):
                        r[name+"_W"]=strip_band(mass,(dm,mw),cap)
                        for label,ml in leptons.items():
                            classes={strip_band(mass,(dm,ml,mnu),cap) for mnu in nl}
                            assert len(classes)==1, (word,composition,classes)
                            r[name+"_"+label]=classes.pop()
                        r[name+'_charged_ground_mesons']=' | '.join(
                            emitted for emitted,m in charged_mesons[emsign] if strip_band(mass,(dm,m),cap)=='open')
                    for name,cap in LIMITS.items():
                        r[name+'_extra_neutrals_W']=extra_massless(mass,(dm,mw),cap)
                        for label,ml in leptons.items():
                            counts={extra_massless(mass,(dm,ml,mnu),cap) for mnu in nl}
                            assert len(counts)==1
                            r[name+'_extra_neutrals_'+label]=counts.pop()
                    r['twin_t_rider_e_allowed_phase_over_M5']=''
                    if len(word)==3 and word.count('t')==finalword.count('t')==2:
                        r['twin_t_rider_e_allowed_phase_over_M5']=allowed_beta_phase(release,leptons['electron'])
                    results.append(r)
    return results


def main():
    check_common_shell()
    rows=process()
    with (HERE/"sixth_thresholds.csv").open("w",encoding="utf-8",newline="") as out:
        writer=csv.DictWriter(out,fieldnames=rows[0],lineterminator="\n")
        writer.writeheader(); writer.writerows(rows)
    key=lambda r:(r["parent"],r["parent_record"])
    assert len({key(r) for r in rows})==63
    for change in (-1,0,1):
        part=[r for r in rows if r["t_change"]==change]
        print("Change in sixth-end count",change,"channels",len(part),"parents",len({key(x) for x in part}))
        if not part:continue
        print("  release range",min(r["Q_over_M"] for r in part),max(r["Q_over_M"] for r in part))
        for name in ("unbounded","cover","both_real"):
            print(" ",name,[(f,sum(r[name+"_"+f]=="open" for r in part),len({key(r) for r in part if r[name+"_"+f]=="open"})) for f in ("W",*LEPTONS)])
            emitted=[(r,p) for r in part for p in r[name+'_charged_ground_mesons'].split(' | ') if p]
            print('    charged ground meson opportunities',len(emitted),'parents',len({key(r) for r,p in emitted}))
    for f in ('d','s'):
        fam={r['parent_record']+r['daughter_record']:r for r in rows if r['parent']==f+'tt' and r['daughter']=='utt'}
        phase={k:r['twin_t_rider_e_allowed_phase_over_M5'] for k,r in fam.items()}
        assert np.allclose([fam[k]['time_spin_norm'] for k in ('aa','aC','Ca','CC')],[1,0,0,1])
        assert np.allclose([fam[k]['axial_spin_norm'] for k in ('aa','aC','Ca','CC')],[1/3,8/3,4/3,5/3])
        if f=='d':
            assert phase['aC']==0.
            print('  dtt electron family common-form-factor leading width-ratio bounds (C/a)',
                  phase['CC']/phase['aa'],(4*phase['Ca']+5*phase['CC'])/phase['aa'])
        else:
            print('  stt electron family common axial leading ratio (aC/Ca)',2*phase['aC']/phase['Ca'])


if __name__=="__main__":
    main()

