"""Pion beta decay divided by muon decay, with the electron mass retained.

Run python -B pion_beta.py [--out FILE] [--electron-mev VALUE].
Tree results use the packet's charged and neutral pion mass equations, its
lepton ratios, charged-current mixing and Fermi contact. A continuum
correspondence specifies the Lorentz-invariant three-body measure and the
zero-transfer vector current. The allowed f_+(t)=f_0(t)=1 calculation
uses no hadronic decay constant. The external inclusive comparison includes
published electroweak and form-factor terms. Only the s^-1 rates use the
electron-energy calibration. Measured branching ratios and rates are appended
after computing the theory. No pion lifetime enters the theory calculation.

The convention for the invariant phase I is that of Cirigliano, Hoferichter
and Valori (2026), equation (13): Gamma = G_F^2 |V_ud|^2 m_pi^5 I/(64 pi^3)
before radiative corrections. The independently evaluated rest-frame
integral contracts the full leptonic tensor with the pion four-current.
"""

import argparse
import csv
import os
from math import isclose, isfinite, pi, sqrt
from pathlib import Path

for library in ("OPENBLAS", "MKL", "OMP", "BLIS", "NUMEXPR"):
    os.environ[library + "_NUM_THREADS"] = "1"

from scipy.integrate import quad
from scipy.optimize import brentq
import numpy as np

import leptonic_returns as leptons
import registered_widths as archive
from sixth_current import ckm_matrix


CHV = "https://doi.org/10.1103/rg2q-m515"
CKNP = "https://arxiv.org/abs/hep-ph/0209226"
CMS = "https://arxiv.org/abs/1911.04685"
CR = "https://arxiv.org/abs/0707.4464"
PIBETA = "https://doi.org/10.1103/PhysRevLett.93.181803"
MULAN = "https://doi.org/10.1103/PhysRevD.87.052003"
PIENU = "https://doi.org/10.1103/PhysRevLett.115.071801"
NA62 = "https://arxiv.org/abs/1212.4012"
ARB = "https://arxiv.org/abs/hep-ph/0110047"
NIST = "https://physics.nist.gov/cuu/pdf/wall_2022.pdf"


def integrate(function, low, high):
    return quad(function, low, high, epsabs=0., epsrel=3e-12, limit=120)[0]


def isovector_element_squared():
    """The unit charged current sends the charged dyad to the neutral difference."""
    charged = np.zeros((6,6))
    charged[0,1] = 1
    neutral = np.diag([1., -1., 0., 0., 0., 0.])/sqrt(2)
    response = charged.T @ charged - charged @ charged.T
    value = float(np.vdot(neutral, response)**2)
    assert isclose(value,2,rel_tol=1e-15)
    return value


def invariant_phase(m0, electron, isospin_squared, slope=0.):
    """Dimensionless q^2 integral; masses and q^2 are in charged-pion units."""
    lo, hi = electron**2, (1-m0)**2
    if hi <= lo:
        return 0.
    def density(s):
        lam = ((1-m0)**2-s)*((1+m0)**2-s)
        weight = electron**2/s
        vector = lam*(1+weight/2)
        scalar = 1.5*weight*((1-m0)*(1+m0))**2
        # With f_-=0 the scalar and vector functions are the same.
        return sqrt(lam)*(1-weight)**2*(vector+scalar)*(1+slope*s)**2
    return isospin_squared*integrate(density,lo,hi)/3


def rest_frame_phase(m0, electron, isospin_squared, slope=0.):
    """Independent integral in E_e and the electron-neutrino opening angle.

    The recoil mass shell fixes E_nu. H=P+p0, the spin-summed trace is
    4 C^2 [2 (H.pe)(H.pnu) - H^2 (pe.pnu)]. The angular Jacobian is
    |pe| E_nu / [1-E_e+|pe|cos(theta)] in the stated phase convention.
    """
    endpoint = ((1-m0)*(1+m0)+electron**2)/2
    if 1-m0 <= electron:
        return 0.
    def energy_integrand(e):
        p = sqrt((e-electron)*(e+electron))
        def angular(cosine):
            den = 1-e+p*cosine
            neutrino = (endpoint-e)/den
            e_dot_nu = neutrino*(e-p*cosine)
            s = electron**2+2*e_dot_nu
            h_dot_e = 2*e-electron**2-e_dot_nu
            h_dot_nu = 2*neutrino-e_dot_nu
            h2 = 2*(1+m0*m0)-s
            spin_trace = 4*isospin_squared*(2*h_dot_e*h_dot_nu-h2*e_dot_nu)
            return p*neutrino/den*spin_trace*(1+slope*s)**2
        return integrate(angular,-1,1)
    return integrate(energy_integrand,electron,endpoint)


def meson_masses(electron, alpha):
    """G001, G002 and G005 evaluated on the packet's all-order M/e scale."""
    p0 = sqrt(2*archive.H*electron/archive.back)
    contact = pi*alpha/(16*(1+alpha*archive.b*archive.back_i))
    charged = sqrt(p0**2+contact)
    scale = brentq(lambda s: archive.meeting(archive.ratios["u"]*s,s)-p0**2/6,
                   0.,0.25,xtol=1e-16)
    flavour = {q: scale*archive.ratios[q] for q in ("u","s")}
    kaon = sqrt(6*archive.meeting(flavour["u"],flavour["s"])
                +(1+(1-archive.f)**2)*contact)
    for actual,label in zip((p0,charged,kaon),("p0","p+","k+")):
        assert isclose(actual,archive.mass[label],rel_tol=1e-13)
    return p0,charged,kaon


def theory(electron_mev):
    (e,mu,_),g1,alpha,_,light,missing = leptons.finite_inputs()
    p0,charged,kaon = meson_masses(e,alpha)
    assert max(light) < charged-p0-e
    whole_mev = electron_mev/e
    to_per_second = whole_mev/leptons.HBAR_MEV_S
    vud = abs(ckm_matrix()[0,0])
    c2 = isovector_element_squared()
    x = (e/mu)**2
    mu_phase = leptons.phase_space(x)
    mu_rate = (1-missing[0])*(1-missing[1])*g1**2*mu**5*mu_phase/(192*pi**3)
    # The finite-W factor of the reference muon cancels in this convention.
    mu_qed = alpha*leptons.qed_function(x)/(2*pi*mu_phase)
    front = (1-missing[0])*(g1*vud)**2*charged**5/(64*pi**3)
    r,l = p0/charged,e/charged
    bare_phase = invariant_phase(r,l,c2)
    rest_phase = rest_frame_phase(r,l,c2)
    assert isclose(bare_phase,rest_phase,rel_tol=8e-12)
    assert invariant_phase(.99,.011,c2) == rest_frame_phase(.99,.011,c2) == 0
    bare = front*bare_phase
    # This expression makes cancellation of the common Fermi contact explicit.
    independent_ratio = 3*vud**2*(charged/mu)**5*rest_phase/(mu_phase*(1-missing[1]))
    assert isclose(bare/mu_rate,independent_ratio,rel_tol=8e-12)

    # CHV eqs. (13)-(17), including the separately tabulated t slope.
    shape_phase = invariant_phase(r,l,c2,.036)
    assert isclose(shape_phase,rest_frame_phase(r,l,c2,.036),rel_tol=8e-12)
    pion_rc, pion_rc_error, fplus0 = .03403,.00011,1-7e-6
    inclusive = front*shape_phase*fplus0**2*(1+pion_rc)
    corrected_ratio = inclusive/(mu_rate*(1+mu_qed))
    rows = []
    def put(kind,channel,quantity,value,unit,convention,source="",uncertainty=None):
        rows.append({"origin":kind,"channel":channel,"quantity":quantity,
                     "value":format(value,".15g"),"unit":unit,
                     "quoted_uncertainty":"" if uncertainty is None else format(uncertainty,".5g"),
                     "convention":convention,"reference":source})
    for label,val in (("m_pi_plus",charged),("m_pi_zero",p0),("m_K_plus",kaon),
                      ("m_e",e),("m_mu",mu)):
        put("finite model","inputs",label,val,"M","full M/e; G001/G002/G005 and two lepton grades")
    put("finite model","inputs","V_ud_abs",vud,"1","R23 R13 R12, finite charged current")
    put("finite model","inputs","g1",g1,"1","G_F times M squared")
    put("finite model","pi_beta","C_squared",c2,"1","six-end charged dyad to normalized neutral difference")
    put("external calibration","inputs","electron_rest_energy",electron_mev,"MeV","sets rates in seconds only",NIST)
    put("model with external unit","pi_beta","charged_neutral_pion_mass_difference",
        (charged-p0)*whole_mev,"MeV","model mass gap times the electron-based energy unit",NIST)
    put("tree continuum","pi_beta","invariant_phase_I",bare_phase,"1","full massive q² integral; f+=f0=1",CKNP)
    put("independent tree check","pi_beta","rest_frame_phase_I",rest_phase,"1","positron energy and opening-angle tensor integral",CKNP)
    put("tree continuum","pi_beta","Gamma_over_M",bare,"1","point current, inclusive over accessible light neutrinos",CKNP)
    put("tree continuum","mu_e","Gamma_over_M",mu_rate,"1","massive charged daughter, massless light-neutrino kinematics",ARB)
    put("tree continuum","pi_beta / mu_e","width_ratio",bare/mu_rate,"1","common Fermi normalization and energy unit cancel",CKNP)
    put("tree with external unit","pi_beta","partial_rate",bare*to_per_second,"s^-1","electron-calibrated whole energy; no pion lifetime",NIST)
    put("external continuum input","pi_beta","radiative_correction",pion_rc,"1","photon-inclusive correction, equation (17)",CHV,pion_rc_error)
    put("external continuum input","pi_beta","f_plus_zero",fplus0,"1","leading isospin-breaking correction",CHV)
    put("external continuum input","pi_beta","lambda_plus",.036,"1","linear t slope at f_minus=0",CHV,.003)
    put("external continuum applied","pi_beta","phase_I_including_slope",shape_phase,"1","same solved masses; f_+(0) factored out",CHV)
    put("external continuum applied","mu_e","radiative_correction",mu_qed,"1","inclusive one-loop QED for a massive electron in Fermi theory",ARB)
    put("external continuum applied","pi_beta","Gamma_over_M",inclusive,"1","CHV radiative, slope and f_+(0) corrections on the model masses",CHV)
    put("external continuum and unit","pi_beta","partial_rate",inclusive*to_per_second,"s^-1",
        "electron calibration; quoted error propagates only the published radiative factor",CHV,
        inclusive*to_per_second*pion_rc_error/(1+pion_rc))
    put("external continuum applied","pi_beta / mu_e","width_ratio",corrected_ratio,"1",
        "CHV photon-inclusive numerator divided by the massive one-loop QED muon rate; higher-order muon QED omitted",CHV+" | "+ARB)
    for name,mass,delta2,delta4,delta6 in (("pi",charged,-.03929,.00053,.00073),
                                           ("K",kaon,-.03786,.00135,0.)):
        ratio=((1-missing[0])/(1-missing[1])*(e/mu)**2
               *((1-(e/mass)**2)/(1-(mu/mass)**2))**2)
        put("tree continuum",name+"_e2 / "+name+"_mu2","width_ratio",ratio,"1",
            "same-parent axial matrix element and flavour weight cancel",CR)
        # Table 2 percentages are rounded. Eq. (111) multiplies the fixed order by 1+Delta_LL.
        corrected=ratio*(1+delta2+delta4+delta6)*1.00055
        convention = "fully photon inclusive" if name=="pi" else "inner bremsstrahlung included, structure-dependent photons excluded"
        put("external continuum applied",name+"_e2 / "+name+"_mu2","width_ratio",corrected,"1",
            "Cirigliano-Rosell table 2 rounded corrections; "+convention,CR)
    return rows


def experiment():
    """Published comparison coordinates only; theory() cannot see these data."""
    # CMS eq. (13) is the PIBETA branching fraction re-normalized to pi_e2 and
    # divided by the measured pion lifetime. It is taken directly as a published
    # experimental rate. The measured muon lifetime only converts that reference.
    tau_mu,dt=2.1969803e-6,2.2e-12
    measured,d_rate=.3988,.0023
    def row(channel,quantity,value,unit,uncertainty,note,source):
        return {"origin":"external experiment","channel":channel,"quantity":quantity,
                "value":format(value,".15g"),"unit":unit,"quoted_uncertainty":format(uncertainty,".5g"),
                "convention":note,"reference":source}
    return [
        row("pi_beta","branching_fraction",1.036e-8,"1",sqrt(.004**2+.004**2+.003**2)*1e-8,
            "PIBETA measured branching fraction; independent errors in quadrature",PIBETA),
        row("pi_beta","partial_rate",measured,"s^-1",d_rate,
            "experimental rate re-evaluated from PIBETA using updated normalization; CMS eq. (13)",CMS),
        row("pi_beta / mu_e","width_ratio",measured*tau_mu,"1",
            sqrt((d_rate*tau_mu)**2+(measured*dt)**2),
            "experimental pion partial rate times MuLan positive-muon lifetime",CMS+" | "+MULAN),
        row("pi_e2 / pi_mu2","width_ratio",1.2344e-4,"1",sqrt(.0023**2+.0019**2)*1e-4,
            "PIENU, statistical and systematic errors in quadrature",PIENU),
        row("K_e2 / K_mu2","width_ratio",2.488e-5,"1",.010e-5,"NA62, full 2007-2008 sample",NA62),
    ]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path,default=Path(__file__).with_name("pion_beta.csv"))
    parser.add_argument("--electron-mev",type=float,default=leptons.CODATA_ELECTRON_MEV)
    args=parser.parse_args()
    if not isfinite(args.electron_mev) or args.electron_mev<=0:
        parser.error("the electron calibration must be finite and positive")
    rows=theory(args.electron_mev)+experiment()
    with args.out.open("w",encoding="utf-8-sig",newline="") as handle:
        writer=csv.DictWriter(handle,fieldnames=rows[0].keys())
        writer.writeheader()
        writer.writerows(rows)
    for item in rows:
        if item["channel"]=="pi_beta / mu_e":
            print(item["origin"],item["value"])
