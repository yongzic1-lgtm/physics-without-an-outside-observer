"""Single-end coordinates, weak-contact masses and neutral returns of the finite model.

Run python -B elementary_returns.py [--out DIR] using the adjacent b22_equations,
mass_solver and mass_register modules. The final five rows evaluate the earlier
article's specified three-flavour rotation; the source column identifies it.
"""

import argparse
import csv
import math
import os
from pathlib import Path

for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[name] = "1"

import numpy as np

import b22_equations as basis
import mass_solver as solver
from mass_register import full_ratio


def lepton_angles(model):
    """Prescribed relative flavour rotation from main_line_formulas.py, section 9."""
    def rotation(i,j,sine,phase=0.):
        a=np.eye(3,dtype=complex)
        a[i,i]=a[j,j]=math.sqrt(1-sine*sine)
        a[i,j]=sine*np.exp(-1j*phase)
        a[j,i]=-a[i,j].conjugate()
        return a
    cov=model["cov_v"]
    # (84 - 30^2/12)/(16 * 5/2), formed here from the solved excursion.
    s12=(cov[0,0]-cov[0,1]**2/cov[1,1])/(model["N"]/model["detF0"])
    b=model["g7"]
    phase=math.atan2(1.0,b)
    U=(rotation(0,1,math.sqrt(2*b)*s12,math.pi/2-phase).conj().T
       @ rotation(1,2,1/math.sqrt(2)) @ rotation(0,1,math.sqrt(b)))
    assert np.allclose(U.conj().T@U,np.eye(3),rtol=0,atol=1e-13)
    S13=abs(U[0,2])**2
    S12,S23=abs(U[0,1])**2/(1-S13),abs(U[1,2])**2/(1-S13)
    J=(U[0,0]*U[1,1]*U[0,1].conjugate()*U[1,0].conjugate()).imag
    norm=math.sqrt(S12*(1-S12)*S23*(1-S23)*S13)
    sinu=J/((1-S13)*norm)
    cosu=(abs(U[1,0])**2-S12*(1-S23)-(1-S12)*S23*S13)/(2*norm)
    assert abs(sinu*sinu+cosu*cosu-1)<5e-13
    return S12,S13,S23,J,math.degrees(math.atan2(sinu,cosu))%360


def returns():
    c=basis.two_systems(0,1,1j,joint=True)
    fixed=solver.upstream(c)
    _,ratio_dec=full_ratio(c,fixed[1])
    ratio=float(ratio_dec)
    vec,residual,_,_=solver.evaluate(c,fixed,ratio)
    _,_,weak,neutral,five,law=fixed
    offset=c["n_two"]
    matter=vec[offset:offset+c["n_matter"]]
    mass_row=11+len(c["shared"])*(1+len(c["cand"]))+4+3+len(c["passes_"])+6
    assert max(abs(np.delete(residual,mass_row)))<1e-11
    assert max(abs(np.asarray(c["without_colour_or_charge"](neutral,law,weak[7]))))<3e-13
    rows=[]
    fmt=lambda v: "" if v is None else format(float(v),".16g")

    def add(sector,obs,source,reading,*,mp=None,mass_power=1,number=None,
            number_unit="",heavy_offset=None,weights=""):
        rows.append(dict(sector=sector,observable=obs,source=source,reading=reading,
                         mass_power=mass_power if mp is not None else "",
                         value_in_m_p_units=fmt(mp),value_in_m_e_units=fmt(None if mp is None else mp*ratio**mass_power),
                         value=fmt(number),unit=number_unit,offset_above_M_R_in_m_p=fmt(heavy_offset),
                         squared_mode_components=weights))
    w1,w2=np.exp(matter[15:23].reshape(2,4)[:,c["d_one"]])
    for nm,v in (("electron",1.),("muon",w1),("tau",w1*w2)):
        add("charged lepton",nm,"b22 with_itself","charged unit" if nm=="electron" else "successive return ratio",mp=v/ratio)
    for nm,val in (("proton",1.),("neutron",np.exp(matter[8]))):
        add("nucleon",nm,"b22 with_itself and mass resolvent","whole-system rest coordinate",mp=val)
    for nm,val in zip(("d","s","b","u","c","t"),np.exp(matter[27:33])):
        add("coloured single end",nm,"b22 with_itself","native input coordinate of a composite return",mp=val/ratio)
    for nm,inv,scale in zip(("W pair","Z","Higgs","top contact"),weak[3:7],(weak[8],weak[8],weak[8],weak[7])):
        add("weak contact",nm,"b22 turns_with_a_mass","long-wavelength contact mass coordinate",mp=np.exp(scale)/math.sqrt(inv))
    add("weak contact","v","b22 turns_with_a_mass","contact scale",mp=np.exp(weak[7]))
    add("weak contact","sin^2 theta_W","b22 turns_with_a_mass","return mixture",number=weak[2],number_unit="1")
    add("weak contact","1 - M_W^2/M_Z^2","b22 turns_with_a_mass","on-shell mass-ratio observable",
        number=1-weak[4]/weak[3],number_unit="1")
    light=np.array([0.,np.exp(neutral[3]),np.exp(neutral[2])])
    heavy,ymax=np.exp(neutral[:2])
    entries=ymax*np.array([0,math.sqrt(c["rho_q"]),1])
    add("neutral two-point","M_R","b22 without_colour_or_charge","common diagonal scale",mp=heavy)
    add("neutral two-point","D","b22 without_colour_or_charge","largest off-diagonal entry",mp=ymax)
    add("neutral two-point","(D_2/D_3)^2","b22 without_colour_or_charge","squared quadrature ratio",number=c["rho_q"],number_unit="1")
    for i,(y,m) in enumerate(zip(entries,light),1):
        # Positive light root of m(M_R+m)=y^2. The conjugate root of the same secular quadratic is -(M_R+m).
        rationalized=2*y*y/(heavy+math.hypot(heavy,2*y))
        assert math.isclose(m,rationalized,rel_tol=2e-13,abs_tol=0.)
        add("neutral two-point",f"light {i}","b22 without_colour_or_charge","light rest coordinate",mp=m)
        add("neutral two-point",f"heavy companion {i}","same two-point quadratic",
            "positive magnitude M_R + light; tiny offset in its own column",mp=heavy+m,heavy_offset=m)
        # Normalized overlap of the opposite unperturbed role in this light state.
        weight=m/(heavy+2*m)
        assert math.isclose(weight, (2*y*y)/(math.hypot(heavy,2*y)*(heavy+math.hypot(heavy,2*y))),
                            rel_tol=2e-13,abs_tol=0.)
        add("neutral two-point",f"role admixture {i}","same two-point quadratic",
            "opposite-role weight in this two-point eigenmode",number=weight,number_unit="1")
    for nm,a,b in (("Delta m21^2",1,0),("Delta m32^2",2,1),("Delta m31^2",2,0)):
        add("neutral two-point",nm,"differences of b22 light roots","squared-mass difference",
            mp=light[a]**2-light[b]**2,mass_power=2)
    add("neutral two-point","sum light masses","sum of b22 light roots","light mass sum",mp=sum(light))

    # The b22 neutral meson block uses three pair labels. Kept separate from the neutrino roles
    # and from the alternative HELD six-pair completion.
    idx=sum(c["n_"+k] for k in ("two","matter","weak","neutral","five"))
    held=c["held_of"](*vec[idx:idx+2],law,c["f"],matter)
    S=held["S"]
    length,g_free,g_face=c["joined"](S[2])
    common=abs(np.exp(-length)*g_free)+1e-300
    diagonal=c["L_ans"][0]*c["together"](S[2],S[2])*np.exp(length)*g_face
    ray=np.array([math.sqrt(common),math.sqrt(common),math.sqrt(c["mu_"]/common)])
    H=np.diag([held["x1q"],held["x1q"],diagonal])+c["L_ans"][0]*c["g7"]/c["n8"]*np.outer(ray,ray)
    z,U=np.linalg.eigh(H)
    assert np.allclose(z,[held["x1q"],held["q016"],held["q057"]],atol=1e-13)
    for i,(nm,v) in enumerate(zip(("G001","G016","G057"),z)):
        weights=" | ".join(f"{key}={p:.12g}" for key,p in zip(("k0-k0","h0-h0","h1-h1"),abs(U[:,i])**2))
        add("neutral two-end meson",nm,"b22 held_of","coupled eigenmode",mp=math.sqrt(v),weights=weights)
    add("nuclear binding","deuteron binding","b22 five_things","binding energy",mp=five[4])
    add("nuclear mass","deuteron","p+n minus b22 binding","composite rest energy",mp=1+np.exp(matter[8])-five[4])
    for name,n in zip(("sin^2 theta12","sin^2 theta13","sin^2 theta23","J_CP","delta_CP"),lepton_angles(c)):
        add("three-flavour lepton rotation",name,"earlier article section 9 (additional rotation prescription)",
            "relative charged/neutral flavour rotation",number=n,number_unit="degree" if name=="delta_CP" else "1")
    return rows


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path,default=Path(__file__).resolve().parent)
    output=parser.parse_args().out
    output.mkdir(parents=True,exist_ok=True)
    table=returns()
    with (output/"elementary_returns.csv").open("w",encoding="utf-8",newline="") as stream:
        writer=csv.DictWriter(stream,fieldnames=list(table[0]))
        writer.writeheader()
        writer.writerows(table)
    print(f"{len(table)} single-end, nucleon, contact, neutral and binding readouts")
