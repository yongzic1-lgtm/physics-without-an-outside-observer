"""Deterministic solution of the dimensionless b22 residual system."""

import numpy as np
from scipy.optimize import brentq, least_squares


def solve(function, initial):
    fit = least_squares(function, initial, gtol=3e-14, ftol=3e-14, xtol=3e-14, max_nfev=500)
    assert max(abs(fit.fun)) < 1e-9, (fit.message, max(abs(fit.fun)))
    return fit.x


def upstream(c):
    laws = c["laws"]
    f, nu, H = c["f"], c["nu"], c["hov"]
    history, norm = c["words"].real, c["N_E"]
    log_laws = np.log([law["val"] for law in laws])
    scalars = [f, nu, c["fifth"][0][0], H, history, norm, 1 / (1 - nu * H / norm),
               c["Wret"], c["vbar"], np.log(c["W_one"]), laws[3]["a"]**2 * laws[3]["m"]]
    pairs = [[float(pair == (laws[d]["lines"], laws[d]["n"])) for pair in c["cand"]]
             for d in c["shared"]]
    initial = np.zeros(c["n_matter"])
    initial[0] = c["back"] / c["passes_"][5]
    initial[1] = np.log(c["detF0"])
    initial[5:7] = c["direct_count"]
    initial[33] = 0.5 * np.log(2 * H * initial[6] / c["back"])
    matter = solve(lambda z: c["with_itself"](z, nu, H, c["spans"]), initial)
    weak = solve(lambda z: c["turns_with_a_mass"](z, f, history, log_laws), np.zeros(c["n_weak"]))
    neutral = solve(lambda z: c["without_colour_or_charge"](z, log_laws, weak[7]), np.zeros(c["n_neutral"]))
    five = solve(lambda z: c["five_things"](z, log_laws, matter[0], matter[1]), np.zeros(c["n_five"]))
    return np.r_[scalars, log_laws, np.ravel(pairs)], matter, weak, neutral, five, log_laws


def evaluate(c, fixed, ratio):
    first, baseline, weak, neutral, five, log_laws = fixed
    matter = baseline.copy()
    matter[6] = ratio
    pion_squared = 2 * c["hov"] * ratio / c["back"]
    matter[33] = 0.5 * np.log(pion_squared)

    # These are the two modes in b22's held_of(). Its two-state continuation table
    # has top eigenvalue (3 + sqrt(9 + 16 exp(-v))) / 2.
    rel = np.exp(matter[30] - matter[27])
    off_diagonal = np.sqrt(c["mu_"] * rel)
    modes = np.linalg.eigvalsh([[rel, off_diagonal], [off_diagonal, 1]])
    target = pion_squared / (ratio**2 + 1e-12)  # b22's original denominator

    def scale_equation(strength):
        shifts = np.log(8 / (3 + np.sqrt(9 + 16 * np.exp(-strength * modes))))
        return c["L_ans"][0] * sum(shifts) - target

    strength = brentq(scale_equation, 0, 0.25, xtol=1e-15)
    j = np.exp(2 * log_laws[c["d_all"]]) * c["j_unit"] / c["n8"]
    held_values = c["held_of"](strength, j, log_laws, c["f"], matter)
    held = np.r_[strength, j, [held_values[key] for key in c["HELD_"]]]
    aligned = -np.asarray(c["aligned_apart"](np.zeros(c["n_aligned"]), held_values, five[1]))
    rest = matter[8], matter[1]
    bases = solve(lambda x: c["three_of"](held_values, x, *rest)["bases"], np.zeros(4))
    three = np.r_[bases, np.zeros(c["n_three"] - 4)]
    three[4:] = -np.asarray(c["three_apart"](three, held_values, *rest)[4:])
    more = -np.asarray(c["more_apart"](np.zeros(c["n_more"]), held_values, bases, *rest))
    vector = np.r_[first, matter, weak, neutral, five, held, aligned, three, more]
    return vector, c["residual"](vector), np.sqrt(pion_squared), strength
