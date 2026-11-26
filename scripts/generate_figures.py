"""Generate 3 publication-quality PNG figures for HT-INDEX-CERT-1.0."""

from __future__ import annotations

import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

from src.ht_index_verifier import analyze_graph_exact, build_named_graph


def main() -> None:
    out = Path(__file__).resolve().parent.parent / "paper" / "figures"
    out.mkdir(parents=True, exist_ok=True)
    plt.rcParams.update({
        "font.size": 10,
        "axes.titlesize": 11,
        "axes.labelsize": 10,
        "legend.fontsize": 8.5,
        "figure.dpi": 300,
    })

    # Figure 1: Disproof of P_n Maximization Conjecture & Exact Table 1 Lollipops (n = 5..10)
    ns = [5, 6, 7, 8, 9, 10]
    best_k = {5: 3, 6: 4, 7: 4, 8: 5, 9: 5, 10: 6}
    ht_path = []
    ht_lol = []
    ht_kn = []
    for n in ns:
        _, ep = build_named_graph({"kind": "path", "n": n})
        _, el = build_named_graph({"kind": "lollipop", "n": n, "k": best_k[n]})
        _, ek = build_named_graph({"kind": "complete", "n": n})
        ht_path.append(float(analyze_graph_exact(n, ep)["ht"]))
        ht_lol.append(float(analyze_graph_exact(n, el)["ht"]))
        ht_kn.append(float(analyze_graph_exact(n, ek)["ht"]))

    fig, ax = plt.subplots(figsize=(6.4, 3.8))
    ax.plot(ns, ht_lol, "o-", color="#b91c1c", linewidth=2.2, markersize=6, label=r"Optimal lollipop $L(n, k^*)$")
    ax.plot(ns, ht_path, "s--", color="#1d4ed8", linewidth=2.0, markersize=5.5, label=r"Path graph $P_n$")
    ax.plot(ns, ht_kn, "^:", color="#047857", linewidth=1.8, markersize=5.5, label=r"Complete graph $K_n$ (Prop. 3 min)")
    ax.annotate(
        r"First crossover $n=6$: $224 > 223$",
        xy=(6, 224),
        xytext=(5.25, 1180),
        arrowprops=dict(arrowstyle="->", color="#b91c1c", lw=1.2),
        fontsize=8.5,
        color="#7f1d1d",
        bbox=dict(boxstyle="round,pad=0.25", fc="#fef2f2", ec="#fca5a5"),
    )
    ax.annotate(
        r"$n=10$: $7595/3 \approx 2531.67$",
        xy=(10, 7595 / 3),
        xytext=(7.45, 2120),
        arrowprops=dict(arrowstyle="->", color="#b91c1c", lw=1.2),
        fontsize=8.5,
        color="#7f1d1d",
    )
    ax.set_xlabel(r"Number of vertices $n$")
    ax.set_ylabel(r"Exact hitting time index $\mathrm{HT}(G)$")
    ax.set_title("Disproof of the $P_n$ Maximization Conjecture ($n = 5$–$10$)")
    ax.grid(True, linestyle=":", alpha=0.5)
    ax.legend(loc="upper left", frameon=True)
    fig.tight_layout()
    fig.savefig(out / "fig1_p6_disproof_lollipops.png", dpi=300)
    plt.close(fig)

    # Figure 2: Proposition 8 Sharp Minimum-Degree Threshold (Cubic vs Quartic)
    m_vals = [3, 4, 5, 6, 7]
    n_even = [2 * m for m in m_vals]
    ht_above = []
    ht_below = []
    for m in m_vals:
        _, ea = build_named_graph({"kind": "complete_bipartite", "a": m, "b": m})
        _, eb = build_named_graph({"kind": "two_clique_bridge", "m": m})
        ht_above.append(float(analyze_graph_exact(2 * m, ea)["ht"]))
        ht_below.append(float(analyze_graph_exact(2 * m, eb)["ht"]))

    fig, ax = plt.subplots(figsize=(6.4, 3.8))
    ax.semilogy(n_even, ht_below, "o-", color="#9333ea", linewidth=2.2, markersize=6,
                label=r"$2K_{n/2}+e$ ($\delta = n/2 - 1$, $\Omega(n^4)$)")
    ax.semilogy(n_even, ht_above, "s--", color="#0284c7", linewidth=2.0, markersize=5.5,
                label=r"$K_{n/2,n/2}$ ($\delta = n/2$, $O(n^3)$)")
    ax.set_xlabel(r"Order $n = 2m$")
    ax.set_ylabel(r"Exact $\mathrm{HT}(G)$ (log scale)")
    ax.set_title(r"Proposition 8 Sharp Threshold at $\delta = \lfloor n/2 \rfloor$")
    ax.set_xticks(n_even)
    ax.grid(True, which="both", linestyle=":", alpha=0.45)
    ax.legend(loc="upper left", frameon=True)
    fig.tight_layout()
    fig.savefig(out / "fig2_prop8_degree_threshold.png", dpi=300)
    plt.close(fig)

    # Figure 3: Quintic L(4k, 2k) Lower Bound vs Exact HT(L(4k, 2k)) & Path P_{4k}
    ks = [1, 2, 3, 4]
    n4k = [4 * k for k in ks]
    exact_lol_4k = []
    lb_quintic = []
    exact_p_4k = []
    for k in ks:
        n = 4 * k
        _, el = build_named_graph({"kind": "lollipop", "n": n, "k": 2 * k})
        _, ep = build_named_graph({"kind": "path", "n": n})
        exact_lol_4k.append(float(analyze_graph_exact(n, el)["ht"]))
        exact_p_4k.append(float(analyze_graph_exact(n, ep)["ht"]))
        ea_tc = 4 * (k ** 3) - k * k + (2 * k - 1)
        lb_quintic.append(float(ea_tc * (2 * k - 1) * k))

    fig, ax = plt.subplots(figsize=(6.4, 3.8))
    ax.semilogy(n4k, exact_lol_4k, "o-", color="#b91c1c", linewidth=2.2, markersize=6,
                label=r"Exact $\mathrm{HT}(L(4k, 2k))$")
    ax.semilogy(n4k, lb_quintic, "^-.", color="#d97706", linewidth=2.0, markersize=6,
                label=r"Constructive quintic lower bound $\Omega(n^5)$")
    ax.semilogy(n4k, exact_p_4k, "s--", color="#1d4ed8", linewidth=1.8, markersize=5.5,
                label=r"Exact $\mathrm{HT}(P_{4k}) = \Theta(n^4)$")
    ax.set_xlabel(r"Order $n = 4k$")
    ax.set_ylabel(r"Hitting time index (log scale)")
    ax.set_title(r"Quintic $\Omega(n^5)$ Separation of $L(4k, 2k)$ Over $P_{4k}$")
    ax.set_xticks(n4k)
    ax.grid(True, which="both", linestyle=":", alpha=0.45)
    ax.legend(loc="upper left", frameon=True)
    fig.tight_layout()
    fig.savefig(out / "fig3_quintic_lollipop_scaling.png", dpi=300)
    plt.close(fig)

    print("Generated 3 figures in", out)


if __name__ == "__main__":
    main()
