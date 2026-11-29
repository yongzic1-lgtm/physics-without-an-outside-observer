"""Two measured negative-charge bottom-baryon doublets.

Run python -B nature_root_bottom_1129.py PATH_TO_REPRODUCTION. If copied beside
sixth_triples.py and registered_widths.py, the argument can be omitted. Those
two modules implement the archived dimensionless sources with NumPy/SciPy.
This script neither reads an experimental catalogue nor fits a parameter.
The optical source follows SEAT_OD29 and the separate, historically rejected
closed-pion candidate follows SEAT_CX27/emission_source.py, lines 510--548.
"""

import argparse
import json
import math
from pathlib import Path
import sys

import numpy as np
from scipy.optimize import brentq


def rest_ratios():
    from sixth_triples import native_inputs

    _, rest, speed, inc, data = native_inputs()
    A, lam = data["As"], 1/3
    d, s, b = 1, 2, 4
    h_d, h_s = A*speed[d]*speed[b], A*inc[s]/rest[b]
    sigma = 6*h_d
    xi = 3*(h_d+h_s)
    # Upper spin-1/2 eigenvalue above its diagonal projected mass. Spin 3/2
    # and ddb, whose two light coefficients agree, keep their original energies.
    left = A*speed[d]*speed[b]*math.exp(rest[s])
    right = A*speed[s]*speed[b]
    B = data["Fm"][1] + rest[b]/(60*(lam+rest[b])*(lam+rest[s])) + data["bR"]
    separation = B-2*(left+right)
    off = math.sqrt(3)*(left-right)
    mixing = 2*off**2/(math.hypot(separation,2*off)+separation)
    assert separation > 0 and 0 < mixing < xi
    return float(xi/sigma), float((xi-mixing)/sigma)


def source_channels(model, parent, sector):
    """All pion-source matrix elements at fixed bottom and strangeness."""
    state = model.triple(parent,sector)
    daughter_words = (parent, "udb" if parent == "ddb" else "usb")
    parent_mass = model.baryon(parent,sector)
    clock = sum(model.ride(model.S[q]) for q in parent if q not in 'ud')
    for daughter in daughter_words:
        pion = "p0" if daughter == parent else "p+~"
        pion_mass = model.mass[pion]
        # A repeated light index excludes the spin-zero light pair.
        for record in ("aC" if daughter == "ddb" else "oaC"):
            final = model.triple(daughter,record)
            strength = sum(np.linalg.norm(final.conj().T@op@state)**2
                           for op in model.baryon_emitter(pion))/state.shape[1]
            if strength <= 1e-13:
                continue
            coeff = model.release*math.exp(-model.load[pion]-3*clock)*strength/(6*math.pi)
            yield parent_mass, model.baryon(daughter,record), pion_mass, coeff


def spectral_shape(energy,m,pion):
    k = np.sqrt((energy**2-(m+pion)**2)*(energy**2-(m-pion)**2))/(2*energy)
    fraction = (energy**2+m*m-pion*pion)/(2*energy**2)
    return k, fraction


def historical_pion_returns(model, parent, sector):
    channels = list(source_channels(model,parent,sector))
    parent_mass = channels[0][0]
    opens = [(m, p, c) for _,m,p,c in channels if parent_mass > m+p]
    closed = [(m, p, c) for _,m,p,c in channels if parent_mass <= m+p]

    def optical(z):
        rate = 0j
        for m,p,c in opens:
            k, fraction = spectral_shape(z,m,p)
            rate += c*k**3*fraction
        return rate

    z = complex(parent_mass)
    for strength in np.arange(1,9)/8:
        for _ in range(20):
            gamma = optical(z)
            derivative = (optical(z+1e-6)-optical(z-1e-6))/(2e-6)
            step = (z-parent_mass+0.5j*strength*gamma)/(1+0.5j*strength*derivative)
            z -= step
            if abs(step) < 3e-15:
                break
    assert abs(z-parent_mass+0.5j*optical(z)) < 1e-13 and z.imag < 0

    # Historical D0 candidate. Energy is in its original whole-energy units.
    # Every daughter-pion charge product for these four parents vanishes.
    def closed_zero(n, extent):
        nodes, weights = np.polynomial.legendre.leggauss(n)
        u = (nodes+1)/2
        terms = []
        for m,p,c in closed:
            energy = m+p + extent*u*u
            k, fraction = spectral_shape(energy,m,p)
            x = np.exp(-k**2/6)
            form = x*(1+x)/(16-11*x-3*x**2)
            spectral_weight = weights*extent*u*c*k**3*fraction*form**2/(2*math.pi)
            terms.append((energy,spectral_weight))
        def root(e):
            return e-parent_mass-sum(np.sum(w/(e-x)) for x,w in terms)
        return brentq(root,parent_mass-20,parent_mass,xtol=4e-15)

    dressed = closed_zero(160,20)
    assert abs(dressed-closed_zero(96,20)) < 2e-8
    assert abs(dressed-closed_zero(160,24)) < 4e-10
    return parent_mass, z, dressed


def compare(r):
    # LHCb, PRL 131, 171901 (2023), Table II: same Xi_b^0 pi^- threshold.
    xi = 24.27 - 3.66
    error_xi = math.hypot(.03,.01)+math.hypot(.01,.00)
    # LHCb, PRL 122, 012001 (2019), Table III: same Lambda_b^0 pi^- system.
    sigma, error_sigma = 19.09, math.hypot(.22,.02)
    residual = xi-r*sigma
    error_bound = error_xi+r*error_sigma
    return {"ratio": r, "difference_MeV": residual,
            "reported_experimental_sigma_bound_MeV": error_bound,
            "difference_in_experimental_sigma_bounds": residual/error_bound}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reproduction",type=Path,nargs="?",default=Path(__file__).parent)
    sys.path.insert(0,str(parser.parse_args().reproduction.resolve()))
    import registered_widths as model

    ratio, coherent = rest_ratios()
    energy = model.Rp * model.REFERENCE_MEV_PER_BASE_STEP
    returns = {w:{r:historical_pion_returns(model,w,r) for r in 'aC'} for w in ("ddb","dsb")}
    real_gaps = {}
    for word in returns:
        lower,upper = returns[word]['a'],returns[word]['C']
        real_gaps[word] = [float((hi.real-lo.real)*energy) for lo,hi in zip(lower,upper)]
    # Archived checks are comparisons to previous model outputs, not inputs.
    for word,expect in (("ddb",(19.367108834,19.044306928,18.012736967)),
                        ("dsb",(18.760812086,18.748121911,18.144407117))):
        np.testing.assert_allclose(real_gaps[word],expect,rtol=0,atol=8e-6)
    observed = (24.27-3.66)/19.09
    closed_ratio = real_gaps['dsb'][2]/real_gaps['ddb'][2]
    order_residual = compare(1.0)
    # Subtracting the two observed gaps removes a common spin-dependent
    # subtraction as well as independent spin-blind rest shifts for each family.
    assert coherent < ratio < 1 < observed
    print(json.dumps({"experimental_ratio":observed,
           "experimental_gap_difference_MeV":order_residual["difference_MeV"],
           "experimental_gap_difference_error_bound_MeV":order_residual["reported_experimental_sigma_bound_MeV"],
           "order_reversal_in_experimental_sigma_bounds":order_residual["difference_in_experimental_sigma_bounds"],
           "ground_state_equation":compare(ratio),
           "coherent_ground_state_equation":compare(coherent),
           "archived_gap_MeV_axis_pole_closed_candidate":real_gaps,
           "ratio_of_complex_pole_real_gaps":real_gaps['dsb'][1]/real_gaps['ddb'][1],
           "rejected_D0_closed_candidate":compare(closed_ratio)},indent=2))


if __name__ == "__main__":
    main()
