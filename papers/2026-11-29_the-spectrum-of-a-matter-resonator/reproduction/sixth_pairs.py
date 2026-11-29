"""Sixth-end continuations of the original aligned and reversed two-end readings.

Run python -B sixth_pairs.py alongside b22_equations.py, mass_solver.py and
mass_register.py. The lower-system mass M is the energy unit. No measured
masses or precomputed tables enter. One representative of each conjugate pair
is listed as partner, anti-k2. Charge is Q(partner)-Q(k2).

The archived two-end source space contained five labels. Its two equivalent
instructions for the reversed record were "highest grade" and "contains b"
(THE_TEN/the_ten.py, derive and the divisions R21, R12). ALL_POSTULATES/
ONE_PLACE.md, step 7 explicitly places the fold exclusion on grade two. It
includes k2 as well as h2; the literal five-end dispatch is a control and
includes only h2. Both computations below keep the standing-strength argument
uncapped, as in ALL_POSTULATES/one_form_r.py, R and top_rest; b22's clamps
protected the solver at remote iteration points. The original reversed walk
omits the fold p,h,p and weights arrival on h by 1/(1+j). The aligned walk
uses its ordinary one-step memory throughout.

The archived light neutral reversed record contains one rank-one perturbation
on the k0/h0/h1 diagonal subspace. Its three eigenvalues label the combined
block. The k1 and h2 diagonals instead had separate closed states and named
openings. The optional last two numeric columns apply JUST the original two
annihilation terms for a heavy reversed diagonal to k2, on either dispatch.
They do not include a sixth-end decay or prescribe extra mixing or channels.

The separate HELD17 columns reproduce the archived six-end calculation,
HELD_D/held17.py, functions F_dir_channels5, vector7, pseudo7, members33.
It uses its own sixth-order lower-system M and the same six native roots.
Its highest-grade orientations have one shared and one private channel.
All six reversed diagonals join in one six-dimensional matrix. For that
case the returned energy is the sixth eigenmode with k2 overlap, and the
unmixed diagonal is given separately. The eigenmode's full normalized
projection on k2 is included. The source conversion in HELD17 is the
first-order geometric prescription; the five-end rest formulas above are
a different prescription. Their numerical columns should be read separately.

A per-step eigenvalue divided by four is the actual normalization used by
the static formulas. A remembered return relative to its own free walk uses
rho_m(0) instead of four. For an aligned rider the tabulated rate is for the
hold and turn on the same walk; its two-point residue enters the static
reading. A two-holder aligned row also carries the face-return eigenvalue.
"""

import csv
import math
import os
from pathlib import Path

for variable in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[variable] = "1"

import numpy as np
from scipy.optimize import brentq
from scipy.special import logsumexp

import b22_equations as basis
from mass_register import full_ratio
from mass_solver import evaluate, upstream


LABELS = ("k0", "h0", "h1", "k1", "h2", "k2")
FOLDED = "exclude p,h,p and weight arrival on h by 1/(1+j)"
ORDINARY = "ordinary return"


def hold_shift(strength, eta):
    """log(4/rho) where rho^4=t(3rho+eta)(3rho+eta*t), t=exp(-S)."""
    # rho=u*z, u=exp(-S/3); z remains of order one at all six strengths.
    u = math.exp(-strength/3)
    def polynomial(z):
        return z**4 - (3*z + eta*u*u)*(3*u*z + eta)
    z = brentq(polynomial, 0.1, 8.0, xtol=1e-15)
    return strength/3 + math.log(4/z)


def balance_edges(matrix, price):
    """Balance e^(S/3)W without changing its eigenvalues; price is 3H-1."""
    targets, sources = np.nonzero(matrix)
    cost = price[targets, sources]
    potential = np.zeros(len(matrix), dtype=int)
    for _ in range(len(matrix)):
        updated = potential.copy()
        np.minimum.at(updated, targets, potential[sources] + cost)
        if np.array_equal(potential, updated):
            break
        potential = updated
    slack = cost + potential[sources] - potential[targets]
    assert min(slack) == 0
    return potential, targets, sources, slack


def balanced_matrix(matrix, strength, graph):
    _, targets, sources, slack = graph
    result = np.zeros_like(matrix)
    result[targets, sources] = matrix[targets, sources]*np.exp(-strength*slack/3)
    return result


def perron(matrix):
    ev = np.linalg.eigvals(matrix)
    index = np.argmax(ev.real)
    root = ev[index].real
    # The library's automatic eigenvector rebalancing can suppress a
    # component when two legal arc weights differ by hundreds of decades.
    # The singular vector is obtained in the bounded matrix itself.
    _, _, adjoint = np.linalg.svd(matrix-root*np.eye(len(matrix)))
    vector = np.abs(adjoint[-1])
    assert abs(ev[index].imag) < 2e-11
    assert np.linalg.norm(matrix @ vector-root*vector) < 2e-11
    return root, vector


class HeldWalk:
    def __init__(self, model):
        self.model = model
        walk = model["Bw"]
        hold, ride = model["c_c"], model["c_a"]
        def category(line):
            return 0 if line == hold else 1 if line == ride else 2
        labels = [(int(model["holds_"](basis.point(i), hold)), category(basis.line(i)))
                  for i in range(len(walk))]
        keys, self.quotient = model["classes"](walk, labels)
        self.turn_mask = np.array([kind == 1 for _, kind in keys])
        price = np.broadcast_to(np.array([3*bit-1 for bit, _ in keys]), self.quotient.shape)
        self.forward = balance_edges(self.quotient, price)
        self.backward = balance_edges(self.quotient.T, price.T)
        members = [[i for i, label in enumerate(labels) if label == key] for key in keys]
        counts = np.array([model["v_two"][group].sum() for group in members])
        self.read_right = counts/np.array(list(map(len, members)))
        self.read_left = counts
        self.point_price = (3*model["H_h"]-1).astype(int)
        self.face_graph = balance_edges(walk, self.point_price)

    def hold_and_turn(self, strength, rider):
        # A quotient right vector contains the sum over each class, whereas
        # its left vector contains the value at one representative.
        matrix = self.quotient*np.exp(-rider*self.turn_mask[:, None])
        froot, right = perron(balanced_matrix(matrix, strength, self.forward))
        broot, left = perron(balanced_matrix(matrix.T, strength, self.backward))
        assert abs(froot-broot) < 2e-12
        # The shortest potentials in the two directions differ. Using each
        # before undoing the basis change keeps both Perron vectors resolved.
        assert min(right) > 0 and min(left) > 0
        logr = np.log(right) - strength*self.forward[0]/3
        logl = np.log(left) - strength*self.backward[0]/3
        log_residue = (logsumexp(logr, b=self.read_right)
                       + logsumexp(logl, b=self.read_left)
                       - logsumexp(logr+logl) - math.log(basis.nd))
        return strength/3 + math.log(4/froot), math.exp(log_residue)

    def face_return(self, strength):
        c = self.model
        matrix = balanced_matrix(c["Bw"], strength, self.face_graph)
        # Same diagonal similarity on the ten and on the five commutes with
        # eliminating the five. Normalize by the Perron root of the whole.
        per_step = math.exp(strength/3 + math.log(4) - hold_shift(strength, 4))
        matrix /= per_step
        face, outer = c["F_st"], c["L_st"]
        face_kernel = (matrix[np.ix_(face, face)]
                       + matrix[np.ix_(face, outer)] @ np.linalg.solve(
                           np.eye(len(outer))-matrix[np.ix_(outer, outer)],
                           matrix[np.ix_(outer, face)]))
        return max(np.linalg.eigvals(face_kernel).real)


def opened_reversed(base, charge, held):
    """Real part for exactly the two named b22 x022/x026 annihilation terms."""
    electromagnetic = (4*math.pi*held["al"]*charge**2)**2/(32*math.pi)
    two_units = 3**1.5/(16*math.pi)
    z = complex(base)
    for step in range(1, 9):
        for _ in range(12):
            term = two_units*(1-4*held["x1q"]/z**2)**1.5 + electromagnetic
            z = np.sqrt(base**2-1j*(step/8)*term)
    assert abs(z*z-base*base+1j*term) < 5e-13*base*base
    return z.real


def held17_readings(c, baseline, held, archive_mass):
    """Original six-end HELD17 in units of its own M, without a MeV input."""
    family = np.array([0, 0, 1, 1, 2, 2])
    side = np.array([0, 1, 1, 0, 1, 0])
    native = np.exp(baseline[[30, 27, 28, 31, 29, 32]])  # in electron units
    eta = math.exp(baseline[23])
    carried = native*np.where(family <= 1, eta, 1)
    excess = carried-carried[side]
    assert min(excess) == 0
    pion2 = 2*c["hov"]/(c["back"]*archive_mass)
    electric = held["D"]
    s_vector = 6*math.log((math.sqrt(313)-11)/6)
    k_m = (s_vector-pion2)/(1+3*math.sqrt(629)/24)
    centre2 = s_vector-k_m
    share = math.sqrt(centre2/2)
    power = 60/320
    meson_count = 6*300

    def converted(closed, x):
        return 2/archive_mass*closed**power*x**(1-power)

    def vector(i, j):
        source = [n for n in (i, j) if excess[n]>0]
        if not source:
            return math.sqrt(centre2+k_m)
        # Grade two shares half its source on the common channel. The
        # other half returns on that endpoint's own channel.
        fraction = np.array([.5 if family[n]==2 else 1. for n in source])
        parts = fraction*excess[source]
        shared_count = meson_count*math.exp(np.dot(parts, np.log(fraction))/sum(parts))
        e = converted(shared_count, sum(parts))
        e += sum(converted(meson_count/2, excess[n]/2) for n in source if family[n]==2)
        contributions = e*excess[[i, j]]/sum(excess[[i, j]])
        a, b = (share/(share+contributions))**2
        return e+math.sqrt(centre2+k_m*(a*b+(1-a)*(1-b)))

    def reversed_sq(i, j):
        return pion2 + electric*(side[i] != side[j]) + vector(i, j)**2-s_vector

    diagonal = np.array([reversed_sq(i, i) for i in range(6)])
    landing = 1/np.sqrt(np.array([1, 11, 16])[family])
    roots, rays = np.linalg.eigh(np.diag(diagonal)+(centre2-pion2)*np.outer(landing, landing))
    weights = rays[5]**2
    assert np.isclose(sum(weights), 1) and weights.argmax()==5
    result = {}
    for i in range(6):
        result[i, 1] = vector(i, 5), None, None
        result[i, 0] = ((math.sqrt(roots[5]), math.sqrt(diagonal[5]), weights[5]) if i==5
                        else (math.sqrt(reversed_sq(i, 5)), None, None))
    return result


def compute():
    c = basis.two_systems(0, 1, 1j, joint=True)
    fixed = upstream(c)
    archive_mass, mass = full_ratio(c, fixed[1])
    vector, _, _, strength = evaluate(c, fixed, float(mass))
    matter = vector[c["n_two"]:c["n_two"]+c["n_matter"]]
    j = math.exp(2*fixed[-1][c["d_all"]])*c["j_unit"]/c["n8"]
    v = c["held_of"](strength, j, fixed[-1], c["f"], matter)
    strengths = [*v["S"], strength*math.exp(matter[32]-matter[27])]
    threshold = 2*math.log(4/3)
    assert [i for i, s in enumerate(strengths) if s>threshold] == [3, 4, 5]
    eta_m = 3/(1+j)
    shift_free = hold_shift(0, eta_m)
    walk = HeldWalk(c)
    aligned = c["aligned_of"](v, fixed[4][1], return_terms=True)
    scale, rnet = c["L_ans"][0], c["r_net"]
    A, base, z_colour = aligned["Aq"], aligned["rf"], c["colour_root"](v["pC"])
    charge = [2/3, -1/3, -1/3, 2/3, -1/3, 2/3]
    archived = held17_readings(c, fixed[1], v, float(archive_mass))

    def same_reversed(i, k, folded):
        s = strengths[i]+strengths[k]
        shift = hold_shift(s, eta_m if folded else 4)
        energy = v["C0"]+shift
        charged = charge[i] != charge[k]
        if strengths[i] < threshold:
            incoming = z_colour*v["In"][i]
            factor = (v["F2"] if i==2 else v["F0"]) if folded else 1
            energy -= rnet*incoming*factor
            if charged:
                energy += math.sqrt(incoming**2 + v["D"]) - incoming
        elif charged:
            energy = math.sqrt(energy**2 + v["D"])
        return energy, shift

    def same_aligned(i, k):
        holder = strengths[k]
        if strengths[i] < threshold:
            shift, residue = walk.hold_and_turn(holder, strengths[i])
            rest = hold_shift(holder, 4)
            if i==2:
                rider_shift = shift-rest
                received = v["In"][i]*residue/(1+c["g7"])
            else:
                low, high = [walk.hold_and_turn(holder, strengths[q])[0] for q in (0, 1)]
                rider_shift = (high-low)*(1 if i==1 else -1)/2
                received = v["In"][i]*residue
            return base+rest+A*rider_shift+received+v["al"]*rnet, shift, residue, None
        s = strengths[i]+holder
        face = walk.face_return(s)
        shift = hold_shift(s, 4)
        contact = c["stays3"]*(1+v["pC"])*math.exp(-s/2)*c["resid_free"]
        return c["g_F"]*math.sqrt(abs(scale*math.log(face)))+shift+contact, shift, None, face

    # Independent small-strength checks against the original, unbalanced
    # matrices and against every available heavy reversed and aligned row.
    for s in (0, strengths[3], strengths[4], 2*strengths[4]):
        assert abs(hold_shift(s, 4)-c["hold_zero"](s)) < 2e-11
        assert abs(hold_shift(s, eta_m)-c["kept_zero"](s, j)) < 2e-10
    for k in (3, 4):
        for i in range(3):
            new = walk.hold_and_turn(strengths[k], strengths[i])
            old = c["held_and_turned"](strengths[k], strengths[i])
            assert np.allclose(new, old, rtol=3e-11, atol=3e-12), (i, k, new, old)
            assert abs(same_aligned(i, k)[0]-aligned["one_holder"](k, i)) < 4e-11
            key = (("x007", "x013", "x018"), ("x009", "x015", "x020"))[k-3][i]
            assert abs(same_reversed(i, k, k==4)[0]-v[key]) < 2e-10
        for i in range(3, k+1):
            assert abs(same_aligned(i, k)[0]-aligned["two_holders"](i, k)) < 3e-9
    assert abs(same_reversed(3, 4, True)[0]**2-v["q024"]) < 1e-10
    levels = c["levels_of"](v, matter[1])
    for i, key in ((3, "x022"), (4, "x026")):
        base_i, _ = same_reversed(i, i, i==4)
        assert abs(opened_reversed(base_i, charge[i], v)-levels[key]) < 2e-9

    rows = []
    for i, label in enumerate(LABELS):
        for spin in (0, 1):
            g_open = h_open = residue = face = None
            if spin==0:
                grade, gshift = same_reversed(i, 5, True)
                literal, hshift = same_reversed(i, 5, i==4)
                gf, hf = shift_free, shift_free if i==4 else 0.
                gpolicy, hpolicy = FOLDED, FOLDED if i==4 else ORDINARY
                reading = "reversed one holder and rider" if i<3 else "reversed two holders"
                if i==5:
                    g_open = opened_reversed(grade, charge[i], v)
                    h_open = opened_reversed(literal, charge[i], v)
                    reading += "; heavy diagonal independent of the three-light joined block"
            else:
                grade, gshift, residue, face = same_aligned(i, 5)
                literal, hshift, gf, hf = grade, gshift, 0., 0.
                gpolicy = hpolicy = ORDINARY
                reading = "aligned one holder and rider" if i<3 else "aligned two holders"
            prior, prior_diagonal, prior_overlap = archived[i, spin]
            rows.append(dict(
                end=label, conjugated_end="k2", J=spin,
                charge=int(round(charge[i]-charge[5])),
                strength_end=strengths[i], strength_k2=strengths[5], reading=reading,
                highest_grade_history=gpolicy, literal_h2_history=hpolicy,
                closed_energy_over_M_highest_grade=grade, closed_energy_over_M_literal_h2=literal,
                step_eigenvalue_over_four_highest_grade=math.exp(-gshift),
                step_eigenvalue_over_own_free_highest_grade=math.exp(gf-gshift),
                step_eigenvalue_over_four_literal_h2=math.exp(-hshift),
                step_eigenvalue_over_own_free_literal_h2=math.exp(hf-hshift),
                two_point_residue=residue, face_excursion_return=face,
                reversed_diagonal_two_terms_real_over_M_highest_grade=g_open,
                reversed_diagonal_two_terms_real_over_M_literal_h2=h_open,
                HELD17_six_end_energy_over_its_M=prior,
                HELD17_unmixed_diagonal_over_its_M=prior_diagonal,
                HELD17_joint_root_k2_projection_squared=prior_overlap))
    return rows


if __name__ == "__main__":
    rows = compute()
    out = Path(__file__).with_name("sixth_pairs.csv")
    with out.open("w", encoding="utf-8", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        for row in rows:
            writer.writerow({key: format(val, ".15g") if isinstance(val, float) else val
                             for key, val in row.items()})
    print(f"Wrote {len(rows)} sixth-end pair rows to {out.name}.")
