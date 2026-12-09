"""
Publication-Grade 300-DPI STIX Figures Generator (Layer 4)
==========================================================
Generates 3 dual-panel figures in paper/figures/:
  fig1_qft_lambda3_and_euler_optimality.png
  fig2_dyson_beta_trichotomy_and_sp_ceilings.png
  fig3_non_ppt_stability_and_s4_designs.png
"""

from __future__ import annotations

import math
from fractions import Fraction
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "paper" / "figures"
OUT.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "stix",
    "font.size": 9.5,
    "axes.titlesize": 10.2,
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 7.8,
    "figure.dpi": 300,
    "savefig.dpi": 300,
    "axes.spines.top": False,
    "axes.spines.right": False,
})


def qft3(m: int) -> float:
    v = 11.0 / 6.0 - 7.0 / (2.0 * m) + 5.0 / (3.0 * m * m)
    if m % 2 == 0:
        v += 1.0 / (2.0 * m) - 3.0 / (m * m)
    if m % 3 == 0:
        v += 4.0 / (3.0 * m * m)
    return v


def make_fig1() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.2))

    # --- Panel (a): QFT ||Lambda^3(F_m/sqrt(m))||_4^4 vs U(m) floor ---
    ms = np.arange(3, 19)
    vals = np.array([qft3(int(m)) for m in ms])
    g_vals = np.array([math.gcd(int(m), 6) for m in ms])
    m_fine = np.linspace(3.0, 18.4, 200)
    u_floor = (27.0 / 16.0) * (1.0 - 1.0 / m_fine) * (1.0 - 2.0 / m_fine)

    ax1.axhline(11.0 / 6.0, color="#1E8449", ls="--", lw=1.3,
                label=r"QFT asymptote $L_3^{\mathrm{QFT}} = 11/6 \approx 1.833$")
    ax1.axhline(27.0 / 16.0, color="#0B5394", ls=":", lw=1.2,
                label=r"$2$-design asymptote $27/16 = 1.6875$")
    ax1.plot(m_fine, u_floor, "-.", color="#0B5394", lw=1.4,
             label=r"Col. $2$-design bound $\frac{27}{16}(1-1/m)(1-2/m)$")
    ax1.plot(ms, vals, "-", color="#2C3E50", lw=1.1, alpha=0.55, zorder=2)

    styles = [
        (1, "#1E8449", "o", r"$\gcd(m,6)=1$"),
        (2, "#D68910", "s", r"$\gcd(m,6)=2$"),
        (3, "#0B5394", "^", r"$\gcd(m,6)=3$"),
        (6, "#C0392B", "D", r"$\gcd(m,6)=6$"),
    ]
    for g, col, mk, lbl in styles:
        mask = g_vals == g
        ax1.scatter(ms[mask], vals[mask], s=54, color=col, marker=mk,
                    edgecolors="white", lw=0.65, zorder=5, label=lbl)

    ax1.annotate("First parity drop\n" + r"$12 \to 13$: $19/12 \to 266/169$",
                 (13, qft3(13)), xytext=(6.0, 1.07), fontsize=7.3, color="#1E8449",
                 bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="none", alpha=0.92),
                 arrowprops=dict(arrowstyle="->", lw=0.8, color="#1E8449"))
    ax1.annotate(r"Unique prime-3 resurgence $14 \to 15$" + "\n" + r"Permanent drops $m = 2t \geq 16$",
                 (17, qft3(17)), xytext=(11.6, 1.15),
                 fontsize=7.0, color="#0B5394",
                 bbox=dict(boxstyle="round,pad=0.18", fc="white", ec="none", alpha=0.92),
                 arrowprops=dict(arrowstyle="->", lw=0.75, color="#0B5394"))

    ax1.set_xlim(2.5, 18.6)
    ax1.set_ylim(0.55, 1.92)
    ax1.set_xticks(np.arange(3, 19, 1))
    ax1.set_xlabel(r"Dimension $m$")
    ax1.set_ylabel(r"Exterior-cube norm $\|\Lambda^3(F_m/\sqrt{m})\|_4^4$")
    ax1.set_title(r"(a) Exact SNF Law for $\Lambda^3(F_m/\sqrt{m})$ & Parity Drops")
    ax1.legend(loc="lower right", ncol=2, frameon=True, framealpha=0.92, fontsize=7.1)
    ax1.grid(True, ls=":", alpha=0.35)

    # --- Panel (b): All-k Euler QFT Asymptote L_k^QFT vs U(m) Ceiling C_k^C/k! ---
    ks = np.arange(1, 13)
    Lk = np.array([float(sum(Fraction((-1) ** j * (k - j + 1), math.factorial(j)) for j in range(k + 1))) for k in ks])
    Ck = np.array([((k ** k) * (k + 1)) / ((k + 1) ** k) for k in ks], dtype=float)
    gaps = Lk - Ck

    ax2.plot(ks, Lk, "o-", color="#1E8449", lw=1.8, ms=5.2,
             label=r"QFT $L_k^{\mathrm{QFT}} = [x^k]\frac{e^{-x}}{(1-x)^2} \sim \frac{k+2}{e}$")
    ax2.plot(ks, Ck, "s--", color="#0B5394", lw=1.7, ms=5.0,
             label=r"$\mathrm{U}(m)$ design floor $C_k^{\mathbb{C}}/k! \sim \frac{k+3/2}{e}$")
    ax2.fill_between(ks, Ck, Lk, color="#D4EFDF", alpha=0.55,
                     label=r"Additive gap $\to \frac{1}{2e} \approx 0.1839$")

    ax2.annotate(r"$k=2$: ratio $9/8$", (2, Lk[1]), xytext=(1.4, 2.55), fontsize=7.5, color="#1E8449",
                 bbox=dict(boxstyle="round,pad=0.18", fc="white", ec="none", alpha=0.9),
                 arrowprops=dict(arrowstyle="->", lw=0.75, color="#1E8449"))
    ax2.annotate(r"$k=4$: $53/24$ vs $256/125$", (4, Lk[3]), xytext=(4.8, 1.35), fontsize=7.5, color="#0B5394",
                 bbox=dict(boxstyle="round,pad=0.18", fc="white", ec="none", alpha=0.9),
                 arrowprops=dict(arrowstyle="->", lw=0.75, color="#0B5394"))
    ax2.annotate(r"$k=12$: gap $0.1753 \to \frac{1}{2e}$" + "\n" + r"(ratio $1.035 \to 1$)",
                 (12, 0.5 * (Lk[-1] + Ck[-1])), xytext=(6.4, 4.75), fontsize=7.5, color="#1E8449",
                 arrowprops=dict(arrowstyle="->", lw=0.75, color="#1E8449"))

    ax2.set_xlim(0.7, 12.5)
    ax2.set_ylim(0.6, 5.55)
    ax2.set_xticks(ks)
    ax2.set_xlabel(r"Exterior power order $k$")
    ax2.set_ylabel(r"Asymptotic $\ell_4^4$ ceiling ($m \to \infty$)")
    ax2.set_title(r"(b) Asymptotic $\frac{1}{2e}$ Unitary Optimality of the QFT")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.5)
    ax2.grid(True, ls=":", alpha=0.35)

    fig.tight_layout(w_pad=2.2)
    fig.savefig(OUT / "fig1_qft_lambda3_and_euler_optimality.png", bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.2))

    # --- Panel (a): Dyson beta-Trichotomy C_k^(beta)/k! for beta = 1, 2, 4 ---
    ks = np.arange(1, 11)
    c_r = np.array([((k ** k) * (k + 1) * (k + 2)) / (2.0 * ((k + 2) ** k)) for k in ks], dtype=float)
    c_c = np.array([((k ** k) * (k + 1)) / ((k + 1) ** k) for k in ks], dtype=float)
    c_h = []
    for k in ks:
        ek = Fraction(1, 1)
        for j in range(1, int(k) + 1):
            ek *= Fraction(j * (2 * j + 1), int(k) * (2 * int(k) + 1))
        c_h.append(float(Fraction(int(k) ** (2 * int(k)), math.factorial(int(k)) ** 2) * ek))
    c_h = np.array(c_h)

    ax1.plot(ks, c_r, "o-", color="#C0392B", lw=1.8, ms=5.0,
             label=r"Real $\beta=1$: $\Theta(k^2)$ ($k^2/(2e^2)$)")
    ax1.plot(ks, c_c, "s-", color="#0B5394", lw=1.8, ms=5.0,
             label=r"Complex $\beta=2$: $\Theta(k)$ ($k/e$)")
    ax1.plot(ks, c_h, "D-", color="#8E44AD", lw=1.9, ms=5.2,
             label=r"Quaternionic $\beta=4$: $\Theta(\sqrt{k})$ ($\frac{2}{\sqrt{\pi e}}\sqrt{k}$)")
    ax1.axhline(1.0, color="#7F8C8D", ls="--", lw=1.1, label="Hadamard ceiling ($1.0$)")

    ax1.annotate(r"$k=2$: $6/5$", (2, c_h[1]), xytext=(2.2, 0.25), fontsize=7.6, color="#6C3483",
                 bbox=dict(boxstyle="round,pad=0.18", fc="white", ec="none", alpha=0.92),
                 arrowprops=dict(arrowstyle="->", lw=0.75, color="#6C3483"))
    ax1.annotate(rf"$k=10$: ${c_h[-1]:.2f}$", (10, c_h[-1]), xytext=(7.2, 1.35), fontsize=7.6, color="#6C3483",
                 arrowprops=dict(arrowstyle="->", lw=0.75, color="#6C3483"))
    ax1.annotate(rf"$k=10$: ${c_c[-1]:.2f}$", (10, c_c[-1]), xytext=(7.2, 5.15), fontsize=7.6, color="#0B5394",
                 arrowprops=dict(arrowstyle="->", lw=0.75, color="#0B5394"))
    ax1.annotate(rf"$k=10$: ${c_r[-1]:.2f}$", (10, c_r[-1]), xytext=(6.8, 10.15), fontsize=7.6, color="#C0392B",
                 arrowprops=dict(arrowstyle="->", lw=0.75, color="#C0392B"))

    ax1.set_xlim(0.7, 10.5)
    ax1.set_ylim(0.0, 11.6)
    ax1.set_xticks(ks)
    ax1.set_xlabel(r"Exterior power order $k$")
    ax1.set_ylabel(r"Asymptotic design ceiling $C_k^{(\beta)} / k!$")
    ax1.set_title(r"(a) Universal Dyson $\beta$-Trichotomy ($\beta \in \{1, 2, 4\}$)")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.4)
    ax1.grid(True, ls=":", alpha=0.35)

    # --- Panel (b): Quaternionic Dieudonne Minor-Equimodularity Ceilings on Sp(m) ---
    ms2 = np.arange(3, 17)
    f2 = (6.0 / 5.0) * (1.0 - 1.0 / ms2)
    ms3 = np.arange(4, 17)
    f3 = (135.0 / 98.0) * (1.0 - 1.0 / ms3) * (1.0 - 2.0 / ms3)

    ax2.axhspan(1.0, 1.46, color="#F4ECF7", alpha=0.45,
                label=r"Strictly non-equimodular minors ($>1$)")
    ax2.axhline(1.0, color="#2C3E50", ls="--", lw=1.3, label="Flat Dieudonne minor floor ($1.0$)")
    ax2.plot(ms2, f2, "s-", color="#0B5394", lw=1.8, ms=5.0,
             label=r"Unconditional $\mathcal{D}_2^{\mathbb{H}}(Q) \geq \frac{6}{5}(1-1/m)$")
    ax2.plot(ms3, f3, "o-", color="#8E44AD", lw=1.8, ms=5.0,
             label=r"$k=3$ $2$-design benchmark $\frac{135}{98}(1-\frac{1}{m})(1-\frac{2}{m})$")

    ax2.scatter([7], [36.0 / 35.0], s=85, color="#0B5394", edgecolors="#F1C40F", lw=1.6, zorder=6)
    ax2.scatter([11], [6075.0 / 5929.0], s=85, color="#8E44AD", edgecolors="#F1C40F", lw=1.6, zorder=6)

    ax2.annotate(r"$m=7$: $36/35 \approx 1.029$" + "\n" + r"(uncond.: no flat $2\times 2$ minors)",
                 (7, 36.0 / 35.0), xytext=(3.0, 1.24), fontsize=7.3, color="#0B5394",
                 arrowprops=dict(arrowstyle="->", lw=0.8, color="#0B5394"))
    ax2.annotate(r"$m=11$: $6075/5929 \approx 1.025$" + "\n" + r"(cond. on Open Prob. 7.2)",
                 (11, 6075.0 / 5929.0), xytext=(9.1, 1.26), fontsize=7.3, color="#6C3483",
                 arrowprops=dict(arrowstyle="->", lw=0.8, color="#6C3483"))

    ax2.set_xlim(2.6, 16.5)
    ax2.set_ylim(0.42, 1.44)
    ax2.set_xticks(np.arange(3, 17, 1))
    ax2.set_xlabel(r"Symplectic dimension $m$")
    ax2.set_ylabel(r"Dieudonne minor sum $\mathcal{D}_k^{\mathbb{H}}(Q)$ on $\mathrm{Sp}(m)$")
    ax2.set_title(r"(b) Quaternionic Flat-Minor Thresholds ($m=7$, $m=11$)")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=7.0)
    ax2.grid(True, ls=":", alpha=0.35)

    fig.tight_layout(w_pad=2.2)
    fig.savefig(OUT / "fig2_dyson_beta_trichotomy_and_sp_ceilings.png", bbox_inches="tight")
    plt.close(fig)


def make_fig3() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.2))

    # --- Panel (a): Non-PPT Stability Beyond PPT Cone (Theorem 5.1) ---
    r = np.linspace(0.0, 7.0, 400)
    r2 = r * r
    # Universal spherical lower bound (valid for ALL PSD M, no PT restriction!)
    lb_sph = 60.75 + 1.5 * r2 - (6.0 / math.sqrt(14.0)) * (r ** 3) + (2.0 / 9.0) * (r2 ** 2)
    # Shifted bound for M^{T2} >= -(1/8) I_9: 60.75 + (2/9) r^4 - (1/4) r^2
    lb_shift = 60.75 + (2.0 / 9.0) * (r2 ** 2) - 0.25 * r2
    lb_env = np.maximum(lb_sph, lb_shift)

    ax1.axhline(60.75, color="#2C3E50", ls="--", lw=1.3, label=r"Bell floor $243/4 = 60.75$")
    ax1.plot(r, lb_sph, ":", color="#C0392B", lw=1.4, label=r"Unrestricted $\mathbb{R}^8$ spherical bound")
    ax1.plot(r, lb_shift, "-.", color="#1E8449", lw=1.4, label=r"Shifted bound ($M^{T_2} \geq -\frac{1}{8}I_9$)")
    ax1.plot(r, lb_env, "-", color="#0B5394", lw=2.0, label=r"Proved envelope $\max \geq 243/4$")

    # Crossover point r = 3/sqrt(8) ~ 1.0607
    rc = 3.0 / math.sqrt(8.0)
    yc = 60.75 + 1.5 * (9 / 8) - (6 / math.sqrt(14)) * (rc ** 3) + (2 / 9) * (81 / 64)
    ax1.scatter([rc], [60.75], s=58, color="#1E8449", zorder=6)
    ax1.scatter([math.sqrt(2.7)], [68.04], s=62, marker="D", color="#8E44AD",
                edgecolors="white", lw=0.7, zorder=6, label=r"$M_{\Omega^\perp}$ ($68.04$, rank-$5$ boundary)")
    ax1.scatter([math.sqrt(13.5)], [81.0], s=58, marker="s", color="#D68910",
                edgecolors="white", lw=0.7, zorder=6, label=r"$M_{\mathrm{off}}$ ($81.0$, $\lambda_{\min}=-1.5$)")

    ax1.annotate(r"Crossover $r=\frac{3}{\sqrt{8}}$" + "\n" + r"($343/112 > 324/112$)",
                 (rc, 60.75), xytext=(0.22, 53.6), fontsize=7.4, color="#0B5394",
                 bbox=dict(boxstyle="round,pad=0.18", fc="white", ec="none", alpha=0.92),
                 arrowprops=dict(arrowstyle="->", lw=0.8, color="#0B5394"))

    ax1.set_xlim(0.0, 6.8)
    ax1.set_ylim(51.0, 88.0)
    ax1.set_xlabel(r"Frobenius displacement $r = \|M - M_{\mathrm{iso}}\|_F$")
    ax1.set_ylabel(r"Cubic functional $\Phi_{\mathbb{C}}(M)$")
    ax1.set_title(r"(a) Non-PPT Spectral Stability ($M^{T_2} \geq -\frac{1}{8}I_9$)")
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=7.1)
    ax1.grid(True, ls=":", alpha=0.35)

    # --- Panel (b): Exact Quaternionic Gr(2, H^m) Phase Transition & Naimark m=7 ---
    ms_h = np.array([2, 3, 4, 5, 6, 7, 10], dtype=float)
    # Exact/floor values of m^2 * min ||u1 ^_H u2||_4^4:
    # m=2: 2^2 * 1 = 4.0 (Hodge dual)
    # m=3: 3^2 * 1/3? Wait: Gr(2, H^3) = Gr(1, H^3) -> min sum |x_i|^4 = 1/3 => 9 * 1/3 = 3.0!
    # Wait: let's check m=2 (4.0), m=3 (3.0), m=6 (36/15 = 2.4 = 12/5 exact!), m=10 (100*3/125 = 2.4 exact!)
    # Plot only PROVED exact values + Naimark obstruction band at m=7 and sub-simplex region m<6!
    ax2.axhline(12.0 / 5.0, color="#8E44AD", ls="--", lw=1.6,
                label=r"Quaternionic floor $C_2^{\mathbb{H}} = 12/5 = 2.40$")
    ax2.axvspan(1.6, 5.95, color="#FADBD8", alpha=0.22,
                label=r"Sub-simplex obstruction ($m < \beta+2 = 6$)")
    ax2.axvspan(6.72, 7.28, color="#F9E79F", alpha=0.55,
                label=r"Naimark parity obstruction ($m = \beta+3 = 7$)")

    m_exact = np.array([2, 3, 6, 10], dtype=float)
    y_exact = np.array([4.0, 3.0, 2.4, 2.4], dtype=float)
    ax2.scatter(m_exact, y_exact, s=68, color="#0B5394", edgecolors="white", lw=0.8, zorder=5,
                label="Proved exact minima ($m = 2, 3, 6, 10$)")

    ax2.annotate("Hodge\n(4.0)", (2, 4.0), xytext=(2.25, 3.85), fontsize=7.6, color="#1B4F72")
    ax2.annotate("Hodge\n(3.0)", (3, 3.0), xytext=(3.3, 3.12), fontsize=7.6, color="#1B4F72")
    ax2.annotate(r"5-Simplex on $S^4$" + "\n" + r"($m=6$, IPR $1/15$)",
                 (6, 2.4), xytext=(3.6, 2.02), fontsize=7.5, color="#0B5394",
                 arrowprops=dict(arrowstyle="->", lw=0.75, color="#0B5394"))
    ax2.annotate(r"Naimark $m=7$" + "\n" + r"(strict $> 12/245$)",
                 (7.0, 2.48), xytext=(7.45, 2.95), fontsize=7.5, color="#B7950B",
                 arrowprops=dict(arrowstyle="->", lw=0.75, color="#B7950B"))
    ax2.annotate(r"Cross-polytope" + "\n" + r"($m=10$, IPR $3/125$)",
                 (10, 2.4), xytext=(7.8, 2.02), fontsize=7.5, color="#0B5394",
                 arrowprops=dict(arrowstyle="->", lw=0.75, color="#0B5394"))

    ax2.set_xlim(1.6, 10.7)
    ax2.set_ylim(1.85, 4.25)
    ax2.set_xticks(np.arange(2, 11))
    ax2.set_xlabel(r"Ambient quaternionic dimension $m$")
    ax2.set_ylabel(r"Rescaled IPR $m^2 \|u_1 \wedge_{\mathbb{H}} u_2\|_4^4$")
    ax2.set_title(r"(b) $\mathrm{Gr}(2, \mathbb{H}^m)$ Saturation & Naimark $m=7$ Wall")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=7.2)
    ax2.grid(True, ls=":", alpha=0.35)

    fig.tight_layout(w_pad=2.2)
    fig.savefig(OUT / "fig3_non_ppt_stability_and_s4_designs.png", bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated 3 figures in", OUT)


if __name__ == "__main__":
    main()
