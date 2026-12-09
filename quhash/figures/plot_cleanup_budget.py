"""Regenerate cleanup-budget.pdf with Python and Matplotlib.

From the paper root, run: python figures/plot_cleanup_budget.py
"""

from math import sqrt
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt


THRESHOLD = 3 + 2 * sqrt(2)


def coefficient(k):
    # Factor the discriminant so it is exactly zero at the endpoint.
    discriminant = (k - THRESHOLD) * (k - (3 - 2 * sqrt(2)))
    return (k - 1 - sqrt(discriminant)) / 2


def main():
    teal = "#1C625C"
    ink = "#202D30"
    grey = "#657375"
    plt.rcParams.update({"font.size": 9, "pdf.fonttype": 42})
    fig, ax = plt.subplots(figsize=(6.4, 2.8))
    fig.subplots_adjust(left=0.12, right=0.967, top=0.96, bottom=0.18)

    # Cluster samples near the threshold, where the curve has a vertical tangent.
    last_budget = 20
    budgets = [THRESHOLD + (last_budget - THRESHOLD) * (i / 500) ** 2
               for i in range(501)]
    ax.plot(budgets, [coefficient(k) for k in budgets], color=teal, linewidth=1.6)
    integers = range(6, last_budget + 1)
    ax.plot(integers, [coefficient(k) for k in integers], linestyle="none",
            marker="o", markersize=3.5, markerfacecolor="white",
            markeredgecolor=teal, markeredgewidth=1.0)
    ax.plot(THRESHOLD, coefficient(THRESHOLD), "o", color=ink, markersize=3.6)
    ax.annotate(r"Threshold: $k=5.828\ldots$", (THRESHOLD, coefficient(THRESHOLD)),
                xytext=(7, 0), textcoords="offset points", va="center", color=ink)
    for k in (6, 7, 8, 12, 20):
        value = coefficient(k)
        dx, align = (6, "left") if k <= 8 else (0, "center")
        ax.annotate(f"{value:.2f}", (k, value), xytext=(dx, 4),
                    textcoords="offset points", ha=align, va="bottom", color=teal)

    ax.set(xlim=(5.25, 20.65), ylim=(0.93, 2.50))
    ax.set_xlabel(r"Head inspections per deletion, $k$", labelpad=6, color=ink)
    ax.set_ylabel(r"Worst-case ratio $L/n$", rotation=90, labelpad=6, color=ink)
    ax.set_xticks([6, 7, 8, 10, 12, 14, 16, 18, 20])
    ticks = [1, 1.25, 1.5, 1.75, 2, 2.25, 2.5]
    ax.set_yticks(ticks, [f"{tick:.2f}" for tick in ticks])
    for tick in ticks[1:]:
        ax.axhline(tick, color="#D6DAD9", linewidth=0.55, zorder=0)
    ax.axhline(1, color=grey, linewidth=0.55, linestyle=(0, (3, 3)), zorder=0)
    ax.spines[["left", "right", "top"]].set_visible(False)
    ax.spines["bottom"].set(color=grey, linewidth=0.55)
    ax.tick_params(axis="x", length=2.4, colors=grey)
    ax.tick_params(axis="y", length=0, colors=grey, pad=5)

    output = Path(__file__).with_name("cleanup-budget.pdf")
    fig.savefig(output, dpi=600, metadata={"CreationDate": None,
                "Title": "The sharp queue-length bound by cleanup budget"})
    plt.close(fig)


if __name__ == "__main__":
    main()
