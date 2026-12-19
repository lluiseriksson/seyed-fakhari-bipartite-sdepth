"""Generate publication-quality vector figure illustrating the A-ray partition
and the space-count breakdown of Theorem 1 on C_6 (k=1,2), P_4 (k=2,3), C_4 (k=2,3),
and K_{2,3} (k=2)."""

from __future__ import annotations

import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    data = json.loads((root / "verify" / "results.json").read_text(encoding="utf-8"))

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.2, 3.6))

    # Panel (a): Schematic of the finite A-ray partition N^A = U u U^c (r = 2, k = 3)
    k = 3
    ax1.set_xlim(-0.35, 5.4)
    ax1.set_ylim(-0.35, 5.4)
    ax1.set_aspect("equal")
    # Fill U (alpha_2 >= k)
    u_rect = mpatches.Rectangle((-0.25, k - 0.35), 5.5, 5.5 - (k - 0.35),
                                facecolor="#dce8f5", edgecolor="#2b5c8f", lw=1.0, zorder=0)
    ax1.add_patch(u_rect)
    # Draw cells in U
    for g2 in range(k, k + 1):
        for g1 in range(k + 1):
            c = mpatches.Rectangle((g1 - 0.32, g2 - 0.32), 0.64 if g1 < k else 2.4, 2.4,
                                   facecolor="#b9d3ee", edgecolor="#2b5c8f", lw=0.7, ls="--", zorder=1)
            if g1 < k:
                c.set_height(2.4)
                c.set_width(0.64)
            ax1.add_patch(c)
    # Draw rays in U^c (alpha_2 < k)
    ray_colors = ["#e07a5f", "#d4a373", "#81b29a"]
    for g2 in range(k):
        ax1.annotate("", xy=(5.15, g2), xytext=(-0.05, g2),
                     arrowprops=dict(arrowstyle="->", color=ray_colors[g2], lw=2.1), zorder=2)
        for g1 in range(k + 1):
            ax1.plot(g1, g2, "o", color=ray_colors[g2], markersize=6.0,
                     markeredgecolor="#1a1d24", markeredgewidth=0.6, zorder=3)
    # Points in U
    for g2 in range(k, 5):
        for g1 in range(5):
            ax1.plot(g1, g2, "s", color="#2b5c8f", markersize=4.8, zorder=3)
    ax1.text(2.4, 4.7, r"$\mathcal{U}$: $|Z_A(\gamma)| \geq 1$ (box cells $C_\gamma$)",
             ha="center", va="center", fontsize=8.3, color="#1a3b5c",
             bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="#2b5c8f", lw=0.6))
    ax1.text(3.7, 0.38, r"$\mathcal{U}^c$: $k^{r-1}$ rays along $x_1$",
             ha="center", va="center", fontsize=7.8, color="#333333",
             bbox=dict(boxstyle="round,pad=0.18", fc="white", ec="#888888", lw=0.5))
    ax1.set_xticks([0, 1, 2, 3, 4])
    ax1.set_yticks([0, 1, 2, 3, 4])
    ax1.set_xlabel(r"Exponent $\alpha_1$ (variable $x_1$)", fontsize=9)
    ax1.set_ylabel(r"Exponent $\alpha_2$ (variable $x_2$)", fontsize=9)
    ax1.set_title(r"(a) Partition $\mathbb{N}^A = \mathcal{U} \sqcup \mathcal{U}^c$ ($r=2, k=3$)", fontsize=9.5)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)

    # Panel (b): Witness summary — mu(I(G)^k) vs Stanley spaces constructed (all |Z_A|>=1, |Z_B|>=1)
    selected = [
        ("P4", 2), ("P4", 3), ("C4", 2), ("C4", 3),
        ("K23", 2), ("C6", 1), ("C6", 2), ("C6+chord", 2),
    ]
    labels, mus, sps = [], [], []
    for nm, kv in selected:
        row = next(r for r in data["cases"] if r["name"] == nm and r["k"] == kv)
        disp = nm.replace("K23", r"$K_{2,3}$").replace("C6+chord", r"$C_6{+}e$")
        disp = disp.replace("P4", r"$P_4$").replace("C4", r"$C_4$").replace("C6", r"$C_6$")
        labels.append(f"{disp}\n($k={kv}$)")
        mus.append(row["mu_Ik"])
        sps.append(row["num_spaces"])

    xs = range(len(labels))
    w = 0.36
    ax2.bar([x - w / 2 for x in xs], mus, width=w, color="#4a6fa5", label=r"$\mu(I(G)^k)$")
    ax2.bar([x + w / 2 for x in xs], sps, width=w, color="#d97742", label="Stanley spaces")
    ax2.set_xticks(list(xs))
    ax2.set_xticklabels(labels, fontsize=7.5)
    ax2.set_ylabel("Count", fontsize=9)
    ax2.set_title(r"(b) Constructed decompositions (all $|Z_A|,|Z_B| \geq 1$)", fontsize=9.5)
    ax2.legend(fontsize=8, frameon=True, loc="upper left")
    ax2.grid(axis="y", ls=":", alpha=0.5)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    plt.tight_layout(w_pad=2.4)
    out = root / "figures" / "ray_partition_summary.pdf"
    fig.savefig(out, format="pdf", bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {out}")


if __name__ == "__main__":
    main()
