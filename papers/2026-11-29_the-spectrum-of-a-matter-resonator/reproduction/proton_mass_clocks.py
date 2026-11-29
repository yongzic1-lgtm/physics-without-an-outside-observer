"""Reproduce independent dimensionless tests of the charged whole's rest-source sum.

Run python -B proton_clock_returns.py [--out FILE]. Uses the standard library.
Reference masses in the molecular calculation are Taylor-expansion origins:
the fitted unknowns are total shifts with no mass-prior uncertainty or penalty.
"""

import argparse
import csv
from decimal import Decimal, localcontext
from math import exp, hypot, sqrt
from pathlib import Path


def rec(group, coordinate, value, uncertainty="", unit="1", detail=""):
    return dict(group=group,coordinate=coordinate,value=str(value),
                uncertainty=str(uncertainty),unit=unit,detail=detail)


def rest_source():
    with localcontext() as ctx:
        ctx.prec = 64
        d = Decimal
        a = d(5)/38
        count = d(6*296+60)
        logterm = (d(5)/2).ln()/6
        z = -a**5
        for _ in range(16):
            z = -a**5-a**6*(d(3)/(2*(4-z))+1/(2*(8-z)))
        finite = -a**5-d(7)/16*a**6
        return count,logterm,z,finite


def ion_clocks(model):
    d = Decimal
    with localcontext() as ctx:
        ctx.prec = 54
        r = d(".5037763676701")
        r_stat,r_sys = d(".0000000000081"),d(".0000000000144")
        sr = (r_stat**2+r_sys**2).sqrt()
        e,se = d(".00027436518589"),d(".00000000000058")
        ratio = r/e
        bare_from_r, bare_from_e = sr/e,r*se/e**2
        bare_error = (bare_from_r**2+bare_from_e**2).sqrt()
        # One added electron distinguishes the one-electron and bare carbon
        # ions. The binding energy is dimensionless, E_bind/(m_e*c^2).
        fine = d("0.0072973525643")
        inv_rydberg_length = d("10973731.568157")
        epsilon = fine**2*d("395206174.64")/(2*inv_rydberg_length)
        # Koehler et al. Eq. (53). Preserve both original uncertainties.
        gamma = d("4376.210500872")
        sgamma = (d(".000000102")**2+d(".000000069")**2).sqrt()
        g, sg = d("2.0010415901691"),d(".0000000000094")
        # Remove the adjusted ion-mass ratio used for the published nuclear
        # recoil correction; recompute its signed value (CODATA Eqs. 145-146)
        # as a function of the unknown x from the spin clock itself.
        recoil = d("0.000000087629")
        g_norecoil = g-recoil
        za = 6*fine
        pi = d("3.1415926535897932384626433832795028841971693993751")
        recoil_linear = (-za**2 + za**4/(3*(1+(1-za**2).sqrt())**2)
                         -za**5*d("10.49396")+fine/pi*za**2/3)
        recoil_quadratic = 7*za**2
        g_self = g_norecoil
        for _ in range(6):
            x = 10*gamma/g_self-1+epsilon
            g_self = g_norecoil-recoil_linear/x-recoil_quadratic/x**2
        x = 10*gamma/g_self-1+epsilon
        esr = r*x/6
        part_r = sr*x/6
        part_gamma = r*10*sgamma/(6*g_self)
        part_g = r*10*gamma*sg/(6*g_self**2)
        # Half the printed least significant unit of the published recoil
        # in Table XXI bounds loss of precision when subtracting it.
        recoil_rounding = esr/g_self*d("0.5e-12")
        energy_rounding = r/6*epsilon*d("2e-8")
        esr_error = (part_r**2+part_gamma**2+part_g**2+recoil_rounding**2+energy_rounding**2).sqrt()
        cc = bare_from_r*part_r/(bare_error*esr_error)
        return [
            rec("bare cyclotron","carbon/proton frequency ratio",r,sr,detail="Heisse et al. Eq. 23; independent statistical and systematic uncertainties here quoted in quadrature"),
            rec("bare cyclotron","carbon/electron frequency ratio",e,se,detail="Farnham et al.; CODATA 1998 Eq. 31"),
            rec("bare cyclotron","mass ratio from two clocks",ratio,bare_error,detail="common carbon ion mass cancels exactly"),
            rec("bare cyclotron","model minus measured in experimental widths",(model-ratio)/bare_error),
            rec("bare cyclotron","electron clock predicted from the proton clock",r/model,sr/model),
            rec("one-electron carbon clock","binding energy/electron rest energy",epsilon),
            rec("one-electron carbon clock","self-consistent bound electron g",g_self,sg),
            rec("one-electron carbon clock","bare carbon mass in electron units from spin and cyclotron",x),
            rec("one-electron carbon clock","mass ratio from spin and bare cyclotron",esr,esr_error),
            rec("one-electron carbon clock","model minus measured in experimental and QED widths",(model-esr)/esr_error),
            rec("one-electron carbon clock","proton clock uncertainty contribution",part_r),
            rec("one-electron carbon clock","carbon spin/cyclotron uncertainty contribution",part_gamma),
            rec("one-electron carbon clock","QED g uncertainty contribution",part_g),
            rec("one-electron carbon clock","recoil tabulation uncertainty envelope",recoil_rounding),
            rec("shared input","correlation of two carbon determinations from common proton measurement",cc,
                detail="linear propagation with separate electron clocks; CODATA Table XXVI lists no D7-D15 correlation at its cutoff")]


def molecular_clocks(model):
    # Measured spin-averaged frequencies in kHz.
    f5, f1, fH = 259762971051.24,58605052164.19,124487032442.73
    e5, e1, eH = .60/f5,.15/f1,.95/fH
    # 2023 Extended Data Table 3 gives mass derivatives at fixed other nuclear
    # mass in electron units, rounded to three decimals. The H2+ derivative
    # is from the 2025 Methods. As a check the HD+ values sum to the published
    # derivative versus the common nuclear mass scale to their precision.
    p5,d5 = -.282,-.141
    p1,d1 = -.323,-.162
    h = -.43976
    w = d5/d1
    s5, s1 = p5+d5-h, p1+d1-h
    k = s5-w*s1
    assert abs((p5+d5)-(-.422544)) < .001
    # Experiment-minus-theory at the published Taylor expansion origin,
    # including the joint analysis's correlated QED corrections.
    residual5, residual1 = -2.7e-12,1.0e-12
    residual = residual5-w*residual1
    reference = 1836.15267343
    optical = reference*exp(residual/k)
    eta_rel_change = (residual5-s5*residual/k)/d5
    # Shifting both expansion origins leaves the reconstructed solution fixed.
    offset_mu, offset_eta = 1e-9, -2e-9
    shifted5 = residual5 - s5*offset_mu - d5*offset_eta
    shifted1 = residual1 - s1*offset_mu - d1*offset_eta
    assert abs(reference*exp(offset_mu+(shifted5-w*shifted1)/k)-optical) < 1e-11
    expected = (model-reference)/reference*k
    Z = (f5/fH)/(f1/fH)**w
    # Derivatives combine before uncertainties. The H2+ error enters ONCE,
    # with coefficient (1-w). No unreported cross-run covariance is assumed.
    experimental = [e5,w*e1,(1-w)*eH]
    independent = sqrt(sum(x*x for x in experimental))
    exp_bound = sum(experimental)
    qed_bound = (.5+w*.4)*1e-12
    # Karr et al. Table I gives dr/du_2022 in kHz for each line. The fit
    # expands at CODATA 2018 radii, so rescale to those uncertainties.
    # Half a unit in each quoted last place bounds table-rounding error.
    def radius_bound(a5,a1,aH,e5_,e1_,eH_,rescale):
        projected = a5/f5-w*a1/f1-(1-w)*aH/fH
        rounding = e5_/f5+w*e1_/f1+(1-w)*eH_/fH
        return rescale*(abs(projected)+rounding)
    radius_p = radius_bound(-.11,-.026,-.11,.005,.0005,.005,.0019/.00064)
    radius_d = radius_bound(-.12,-.028,0.,.005,.0005,0.,.00074/.00027)
    radii_bound = radius_p+radius_d
    # Relative-slope uncertainty per logarithmic shift when .0005 endpoints
    # round independently, and published central residuals have 0.1 ppt bins.
    slope_rounding = .0005*(1+w)*(2*abs(residual/k)+abs(eta_rel_change))
    reported_rounding = .05e-12*(1+w)
    # Bound on the standard deviation for any correlations among these inputs.
    envelope = exp_bound+qed_bound+radii_bound
    numerical_bound = slope_rounding+reported_rounding
    return [
        rec("Rydberg-free optical combination","weight lambda",w),
        rec("Rydberg-free optical combination","measured three-frequency ratio Z",format(Z,".15g")),
        rec("Rydberg-free optical combination","d ln Z/d ln (mp/me)",k),
        rec("Rydberg-free optical combination","linear d ln Z/d ln (md/mp)",d5-w*d1,detail="for tabulated derivatives; rounding gives an absolute slope uncertainty <=0.00094"),
        rec("Rydberg-free optical combination","log residual at Taylor origin",residual),
        rec("Rydberg-free optical combination","log experimental minus finite-model ratio",residual-expected),
        rec("Rydberg-free optical combination","experimental uncertainty if three runs are uncorrelated",independent),
        rec("Rydberg-free optical combination","experimental standard deviation upper bound",exp_bound),
        rec("Rydberg-free optical combination","correlated-QED standard deviation upper bound",qed_bound),
        rec("Rydberg-free optical combination","radius standard deviation upper bound",radii_bound),
        rec("Rydberg-free optical combination","all-correlation standard deviation upper bound",envelope),
        rec("Rydberg-free optical combination","rounding envelope in log ratio",numerical_bound),
        rec("Rydberg-free optical combination","optical mass ratio without a mass prior",format(optical,".14f"),
            reference*envelope/abs(k),detail="uncertainty field is an upper bound; finite precision of tabulated coefficients/offsets is separate"),
        rec("Rydberg-free optical combination","rounding envelope in inferred mass ratio",reference*numerical_bound/abs(k)),
        rec("Rydberg-free optical combination","fitted shift of log(md/mp)",eta_rel_change),
        rec("H2+ single-line fit","experimental spin-averaged frequency",fH,.95,"kHz"),
        rec("H2+ single-line fit","mass ratio inverted from rounded original frequencies",
            reference+(fH-124487032442.3)*reference/(h*124487032442.3),
            detail="free fit from experimental and tabulated NRQED frequencies, expansion origin is not a mass prior; last decimal in theory frequency implies 1.68e-9 uncertainty in the reconstructed origin shift"),
        rec("H2+ single-line fit","frequency predicted with mass source at external Rydberg/radius central values",
            124487032442.3*(1+h*(model-reference)/reference),1.0,"kHz","input uncertainty only for molecular QED; radius and Rydberg nuisance separately"),
        rec("H2+ single-line fit","published fitted mass ratio (no mass prior)","1836.152673414","0.000000047",
            detail="uses correlated external Rydberg constant and proton charge radius from CODATA 2018"),
    ]


def ablation(rows, integer, logterm, shift, static):
    """Signed discrepancies of fixed successive terms; no optimization."""
    levels = {"integer": integer, "integer plus logarithm": integer+logterm,
              "integer plus logarithm plus pole": integer+logterm+shift,
              "integer plus logarithm plus static displacement": integer+logterm+static}
    measurements = {
        "mass ratio from two clocks", "mass ratio from spin and bare cyclotron",
        "published fitted mass ratio (no mass prior)"}
    out = []
    for row in rows:
        if row["coordinate"] not in measurements:
            continue
        value = Decimal(row["value"])
        error = Decimal(row["uncertainty"])
        for key, suggested in levels.items():
            difference = suggested-value
            out.append(rec("successive terms, "+row["group"], key, difference, error,
                           detail="finite minus measured / standard uncertainty = "
                           +format(difference/error,".10g")))
    return out


def weak_optical_ratio(model):
    # The Rydberg frequency in the denominator only strips the SI frequency
    # unit from a tabulated dimensionless NRQED function at its expansion origin.
    # The same factor multiplies numerator and denominator if that unit changes.
    alpha, g1, muon_e = .00729735256432685,1.02682685871915e-5,206.7682839454764
    dq = -.00438469933816429
    pi = 3.141592653589793
    cR_star = 299792458*10973731.568160
    fH_star = 124487032442.3e3
    mu_star, slope = 1836.15267343,-.43976
    dimensionless_f = fH_star/cR_star*(1+slope*(model-mu_star)/mu_star)
    energy_fraction = g1**2*(muon_e**5)*(1+dq)/(192*pi**3*model**4)
    cycles = alpha**2*dimensionless_f/(4*pi*energy_fraction)
    fH = 124487032442.73e3
    tau, stau = 2.1969803e-6,2.2e-12
    observed = fH*tau
    sexp = hypot(fH*stau, .95e3*tau)
    sqed = hypot(cycles*.075e-12/tau,cycles*1.0e3/fH)
    fit = model*(observed/cycles)**(1/(4+slope))
    sfit = fit*hypot(sexp/observed,sqed/cycles)/abs(4+slope)
    return [
        rec("weak and optical clocks","predicted molecular cycles per muon lifetime",cycles,sqed,detail="finite g1=GF times whole mass squared, finite electromagnetic and lepton ratios; external continuum QED including hadronic terms"),
        rec("weak and optical clocks","observed molecular cycles per muon lifetime",observed,sexp,detail="MuLan and H2+ direct data"),
        rec("weak and optical clocks","inferred whole/electron at fixed finite g1",fit,sfit,
            detail="g1 matching has no assigned model uncertainty; MuLan is also the source of the experimental Fermi constant")
    ]


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path,default=Path(__file__).with_suffix(".csv"))
    args=parser.parse_args()
    integer,logterm,shift,static=rest_source()
    full=integer+logterm+shift
    rows=[rec("finite mass source",k,v) for k,v in (
        ("integer",integer),("normalized log determinant",logterm),("full displacement",shift),
        ("static displacement",static),("full sum",full),("full minus static sum",shift-static))]
    rows+=ion_clocks(full)+molecular_clocks(float(full))+weak_optical_ratio(float(full))
    rows+=ablation(rows,integer,logterm,shift,static)
    with args.out.open("w",newline="",encoding="utf-8-sig") as f:
        writer=csv.DictWriter(f,fieldnames=rows[0])
        writer.writeheader()
        writer.writerows(rows)
    for r in rows:
        print(r["coordinate"],r["value"],r["uncertainty"])

