"""Draw Figure 1 from the line translations and the difference of two records.

Run python figure1.py beside sample_charge.py. The PDF has selectable type.
"""
from fractions import Fraction
from itertools import permutations
from pathlib import Path

import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from sample_charge import FLIP, POINTS


INK = "#20272B"
BLUE = "#235D77"
COPPER = "#945335"
GREY = "#667075"


def source_spectrum():
    """Project the endpoint difference onto the eigenspaces of the graph Laplacian."""
    points = np.asarray(POINTS, dtype=int)
    identity = np.eye(len(points), dtype=int)
    adjacency = np.zeros_like(identity)
    adjacency[points[:, None], points[:, None] ^ FLIP] = 1
    laplacian = len(FLIP) * identity - adjacency
    finish = int(FLIP[0] ^ FLIP[1])
    source = identity[finish] - identity[0]

    eigenvalues = np.linalg.eigvalsh(laplacian)
    rounded = np.rint(eigenvalues).astype(int)
    np.testing.assert_allclose(eigenvalues, rounded, atol=1e-12)
    levels = np.unique(rounded)
    weights = []
    for level in levels:
        # The spectral projector is the Lagrange polynomial that selects this level.
        numerator, denominator = identity.copy(), 1
        for other in levels:
            if other != level:
                numerator = numerator @ (laplacian - other * identity)
                denominator *= int(level - other)
        np.testing.assert_array_equal(laplacian @ numerator, level * numerator)
        np.testing.assert_array_equal(numerator @ numerator, denominator * numerator)
        weights.append(Fraction(int(source @ numerator @ source), denominator))

    assert sum(weights) == int(source @ source) == 2
    response = sum(weight / int(level) for level, weight in zip(levels, weights) if level)
    assert list(levels) == [0, 4, 8] and weights == [0, Fraction(3, 2), Fraction(1, 2)]
    assert response == Fraction(7, 16)
    return levels, weights, response


def draw_routes(fig):
    ax = fig.add_axes([0.005, 0.11, 0.291, 0.70])
    ax.set(xlim=(-1, 81), ylim=(-2, 34), aspect="equal")
    ax.axis("off")
    h, k, a, b, c = map(int, FLIP)
    finish = h ^ k
    assert finish == a ^ b ^ c
    assert set((0, h, k, finish)) & {0, a, b, c, a ^ b, b ^ c, c ^ a, finish} == {0, finish}
    assert all((i ^ j ^ l) == finish for i, j, l in permutations((a, b, c)))
    positions = {k: (0, 18), 0: (17, 18), h: (39, 30), finish: (70, 18),
                 a: (30, 5), a ^ b: (54, 5)}

    def segment(start, end, symbol, offset, colour, arrow=False):
        p, q = np.array(positions[start]), np.array(positions[end])
        ax.plot([p[0], q[0]], [p[1], q[1]], color=colour, lw=1.2,
                linestyle=(0, (3.7, 1.85)) if colour == BLUE else "-",
                solid_capstyle="round", zorder=1)
        mid = (p + q) / 2
        if arrow:
            ax.annotate("", xy=p + .63*(q-p), xytext=mid,
                        arrowprops=dict(arrowstyle="-|>", color=colour, lw=.9,
                                        mutation_scale=8, shrinkA=0, shrinkB=0), zorder=2)
        ax.annotate(symbol, mid, xytext=offset, textcoords="offset points",
                    ha="center", va="center", fontstyle="italic")

    segment(k, 0, "k", (0, 6), COPPER, True)
    segment(0, h, "h", (-2, 6), COPPER, True)
    segment(h, finish, "k", (0, 6), COPPER)
    segment(0, a, "a", (-5, -3), BLUE)
    segment(a, a ^ b, "b", (0, -6), BLUE)
    segment(a ^ b, finish, "c", (4, -4), BLUE)
    for point in (k, h, a, a ^ b):
        ax.plot(*positions[point], marker="o", ms=3.2, mec=INK, mfc="white", mew=.75)
    for point, filled, name in ((0, True, "o"), (finish, False, "F")):
        ax.plot(*positions[point], marker="o", ms=5.3, mec=INK,
                mfc=INK if filled else "white", mew=1.1)
        ax.annotate(name, positions[point], xytext=(-1, 7) if filled else (8, 0),
                    textcoords="offset points", ha="center", va="center",
                    fontstyle="italic", fontweight="bold")


def draw_closed_returns(fig):
    """Project the two histories onto the plane of their opposite oriented areas."""
    ax = fig.add_axes([.316, .15, .235, .69])
    ax.set_aspect("equal")
    ax.axis("off")
    height = np.sqrt(3)/2
    vectors = np.array([[1, 0], [-.5, height], [-.5, -height]])
    rotation = np.array([[height, .5], [-.5, height]])
    vectors = vectors @ rotation
    colours = (COPPER, BLUE)
    curves = []
    for word in ((0, 1, 2), (1, 0, 2)):
        steps = vectors[list(word)*2] * np.array([1, -1]*3)[:, None]
        path = np.vstack(([0, 0], np.cumsum(steps, axis=0)))
        assert np.allclose(path[-1], 0)
        curves.append(path)
    areas = [np.sum(path[:-1, 0] * path[1:, 1] - path[1:, 0] * path[:-1, 1]) / 2
             for path in curves]
    np.testing.assert_allclose(areas[0], -areas[1])
    np.testing.assert_allclose(abs(areas[0]), 3 * np.sqrt(3) / 2)
    for path, colour, first_line in zip(curves, colours, ("h", "a")):
        ax.plot(*path[:-1].T, color=colour, lw=1.0,
                linestyle=(0, (3.7, 1.85)) if colour == BLUE else "-")
        ax.plot(*path[1:5].T, "o", ms=2.5, mec=colour, mfc="white", mew=.7)
        for start, end in ((path[0], path[1]), (path[2], path[3])):
            ax.annotate("", xy=.35*start+.65*end, xytext=.6*start+.4*end,
                        arrowprops=dict(arrowstyle="-|>", lw=.8, color=colour,
                                        mutation_scale=7, shrinkA=0, shrinkB=0))
        ax.annotate(first_line, .36*path[0]+.64*path[1], xytext=(0, 6),
                    textcoords="offset points", ha="center", va="center", fontstyle="italic")
    np.testing.assert_allclose(curves[0][-2:], curves[1][-2:], atol=1e-12)
    shared, origin = curves[0][-2:]
    ax.plot(*np.stack((shared, origin)).T, "-", color=INK, lw=1.1)
    ax.annotate("", xy=.39*shared+.61*origin, xytext=.64*shared+.36*origin,
                arrowprops=dict(arrowstyle="-|>", color=INK, lw=.8, mutation_scale=7,
                                shrinkA=0, shrinkB=0))
    ax.annotate("k", (shared+origin)/2, xytext=(6, 0), textcoords="offset points",
                ha="center", va="center", fontstyle="italic")
    ax.plot(*shared, "o", ms=2.8, mec=INK, mfc="white", mew=.75)
    ax.plot(*origin, "o", ms=4.6, color=INK)
    ax.annotate("o", origin, xytext=(0, 7), textcoords="offset points",
                fontstyle="italic", fontweight="bold", ha="center")
    ax.margins(x=.05, y=.17)


def draw_source_spectrum(fig, levels, weights):
    fig.text(.615, .825, r"Endpoint difference $|F\rangle - |o\rangle$ (total weight 2)",
             fontsize=6.8, va="center")
    ax = fig.add_axes([.668, .28, .303, .49])
    ax.set_xlim(-2.1, 10.1)
    ax.set_ylim(0, 1.91)
    ax.set_xticks(levels)
    ax.set_yticks([0, 0.5, 1, 1.5])
    ax.set_yticklabels(["0", "0.5", "1.0", "1.5"])
    ax.spines["left"].set_bounds(0, 1.5)
    ax.tick_params(length=2.5, width=.65, pad=2)
    ax.set_xlabel("Eigenvalue of L = 5I − A", labelpad=2)
    ax.set_ylabel("Spectral weight", labelpad=3)
    for level, weight in zip(levels, weights):
        height = float(weight)
        if weight:
            ax.bar(level, height, width=1.4, color=BLUE, linewidth=0)
        else:
            ax.plot(level, 0, "o", ms=3.8, mfc="white", mec=INK, mew=.85,
                    clip_on=False, zorder=3)
        ax.annotate(str(weight), (level, height), xytext=(0, 4),
                    textcoords="offset points", ha="center", va="bottom", fontsize=7)


def main():
    mpl.rcParams.update({
        "font.family": "sans-serif", "font.sans-serif": ["Arial", "DejaVu Sans"],
        "font.size": 7, "axes.labelsize": 7, "xtick.labelsize": 6.5,
        "ytick.labelsize": 6.5, "text.color": INK, "axes.labelcolor": INK,
        "axes.edgecolor": GREY, "axes.linewidth": .65, "axes.spines.top": False,
        "axes.spines.right": False, "pdf.fonttype": 42, "svg.fonttype": "none",
        "pdf.use14corefonts": False,
    })
    fig = plt.figure(figsize=(183/25.4, 45/25.4), facecolor="white")
    for x, letter, title in ((.005, "a", "One internal state, two spatial endpoints"),
                             (.309, "b", "Loops of opposite orientation"),
                             (.591, "c", "Spectral weights of the source")):
        fig.text(x, .97, letter, fontsize=8, fontweight="bold", va="top")
        fig.text(x+.024, .97, title, fontsize=7, fontweight="bold", va="top")
    draw_routes(fig)
    draw_closed_returns(fig)
    levels, weights, response = source_spectrum()
    draw_source_spectrum(fig, levels, weights)
    output = Path(__file__).resolve().parent
    fig.savefig(output / "figure1.pdf", metadata={"Title": "Source components in binding",
                                                 "CreationDate": None, "ModDate": None})
    fig.savefig(output / "figure1.png", dpi=320)
    plt.close(fig)
    print("Eigenvalues", levels.tolist(), "source weights", [str(w) for w in weights],
          "total", sum(weights), "H(0)", response)


if __name__ == "__main__":
    main()
