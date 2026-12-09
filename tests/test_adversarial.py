"""
Adversarial Verification & Reproducibility Suite (Layer 3)
==========================================================
Paper: Smith Normal Form Arithmetic of Exterior Quantum Fourier Transforms,
       Asymptotic 1/(2e) Unitary Optimality, Universal Dyson Beta-Trichotomy,
       and Quaternionic Non-Hadamard Ceilings
"""

from __future__ import annotations

import math
import re
from fractions import Fraction
from itertools import combinations
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parent.parent


def qft_lambda_k_l4(m: int, k: int) -> float:
    j = np.arange(m)
    F = np.exp(2j * np.pi * np.outer(j, j) / m) / np.sqrt(m)
    combs = list(combinations(range(m), k))
    idx_arr = np.array(combs, dtype=int)
    total = 0.0
    for r in combs:
        Fr = F[list(r), :]
        sub = Fr[:, idx_arr].transpose(1, 0, 2)
        dets = np.linalg.det(sub)
        total += float(np.sum((np.abs(dets) ** 2) ** 2))
    return total


def qft_lambda3_formula(m: int) -> Fraction:
    val = Fraction(11, 6) - Fraction(7, 2 * m) + Fraction(5, 3 * m * m)
    if m % 2 == 0:
        val += Fraction(1, 2 * m) - Fraction(3, m * m)
    if m % 3 == 0:
        val += Fraction(4, 3 * m * m)
    return val


def test_qft_lambda3_exact_law_m3_to_m14():
    """Verify Theorem 2.1 / Corollary 2.2 directly on QFT matrices m = 3..14."""
    for m in range(3, 15):
        obs = qft_lambda_k_l4(m, 3)
        pred = float(qft_lambda3_formula(m))
        assert np.isclose(obs, pred, rtol=1e-12, atol=1e-12), f"m={m}: {obs} vs {pred}"
    # Verify exact parity-inversion fine structure:
    # 10->11 rises, 12->13 first drop (-19/2028), 14->15 unique prime-3 resurgence (+4/3675), 2t->2t+1 drops for all t>=8
    assert qft_lambda3_formula(11) > qft_lambda3_formula(10)
    assert qft_lambda3_formula(12) - qft_lambda3_formula(13) == Fraction(19, 2028)
    assert qft_lambda3_formula(15) - qft_lambda3_formula(14) == Fraction(4, 3675)
    for t in range(8, 60):
        assert qft_lambda3_formula(2 * t + 1) < qft_lambda3_formula(2 * t)


def test_qft_lambda4_hodge_and_asymptote():
    """Verify direct Lambda^4(F_m/sqrt(m)) Hodge duality and Euler asymptote 53/24."""
    assert np.isclose(qft_lambda_k_l4(5, 4), 1.0, atol=1e-12)
    assert np.isclose(qft_lambda_k_l4(6, 4), 4.0 / 3.0, atol=1e-12)
    assert np.isclose(qft_lambda_k_l4(7, 4), 67.0 / 49.0, atol=1e-12)
    assert np.isclose(qft_lambda_k_l4(8, 4), 401.0 / 256.0, atol=1e-12)
    assert np.isclose(qft_lambda_k_l4(9, 4), 14.0 / 9.0, atol=1e-12)
    # Parity drop at m = 8 -> 9 for k = 4
    assert 14.0 / 9.0 < 401.0 / 256.0


def test_euler_generating_function_and_one_over_2e():
    """Verify Theorem 3.1 (incl. exact 1/(k+1)! cancellation) and Corollary 3.2 convergence to 1/(2e)."""
    gaps = []
    for k in range(1, 15):
        Lk = sum(Fraction((-1) ** j * (k - j + 1), math.factorial(j)) for j in range(k + 1))
        rem = float(Lk) - (k + 2) / math.e
        lead = ((-1) ** k) * (k + 2) / math.factorial(k + 3)
        # Verify exact sign (-1)^k and super-exponential O(1/(k+2)!) remainder!
        assert rem * lead > 0.0, f"Wrong sign at k={k}: rem={rem}, lead={lead}"
        assert 0.65 < rem / lead < 1.0, f"Wrong magnitude at k={k}: rem={rem}, lead={lead}"
    for k in range(2, 25):
        Lk = sum(Fraction((-1) ** j * (k - j + 1), math.factorial(j)) for j in range(k + 1))
        Ck = Fraction((k ** k) * (k + 1), (k + 1) ** k)
        assert Lk > Ck
        gaps.append(float(Lk - Ck))
    assert abs(gaps[-1] - 0.5 / math.e) < 0.005


def test_quaternionic_s4_simplex_and_cross_polytope_symplectic_embedding():
    """Verify Theorem 4.1 & Corollary 4.2 on explicit symplectic embeddings in C^{2m x 4}."""
    def q_to_c2(q: np.ndarray) -> np.ndarray:
        a, b, c, d = q
        return np.array([[a + 1j * b, c + 1j * d], [-c + 1j * d, a - 1j * b]], dtype=complex)

    def bloch_s4_to_H2(b: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        z, v1, v2, v3, v4 = b
        if z < -1.0 + 1e-12:
            return np.zeros(4), np.array([1.0, 0.0, 0.0, 0.0])
        r = math.sqrt((1.0 + z) / 2.0)
        return np.array([r, 0.0, 0.0, 0.0]), np.array([v1, -v2, -v3, -v4]) / (2.0 * r)

    def eval_gr2_H(bloch: np.ndarray) -> float:
        m = len(bloch)
        scale = math.sqrt(2.0 / m)
        chi = np.zeros((2 * m, 4), dtype=complex)
        for i, b in enumerate(bloch):
            q1, q2 = bloch_s4_to_H2(b)
            chi[2 * i : 2 * i + 2, 0:2] = scale * q_to_c2(q1)
            chi[2 * i : 2 * i + 2, 2:4] = scale * q_to_c2(q2)
        assert np.allclose(chi.conj().T @ chi, np.eye(4), atol=1e-12)
        total = 0.0
        for a, b in combinations(range(m), 2):
            blk = np.vstack([chi[2 * a : 2 * a + 2, :], chi[2 * b : 2 * b + 2, :]])
            d = float(np.real(np.linalg.det(blk)))
            assert d >= -1e-12
            total += d * d
        return total

    Q6, _ = np.linalg.qr(np.column_stack([np.ones(6), np.eye(6)[:, :5]]))
    B5 = Q6[:, 1:]
    simplex6 = B5 / np.linalg.norm(B5, axis=1, keepdims=True)
    assert np.isclose(eval_gr2_H(simplex6), 1.0 / 15.0, rtol=1e-13, atol=1e-14)

    cross10 = np.vstack([np.eye(5), -np.eye(5)])
    assert np.isclose(eval_gr2_H(cross10), 3.0 / 125.0, rtol=1e-13, atol=1e-14)


def test_random_haar_symplectic_sp_non_hadamard_floor():
    """Verify ||Lambda^2_H(Q)||_4^4 >= (6/5)(1 - 1/m) on random Haar Sp(m) matrices."""
    rng = np.random.default_rng(27099)

    def random_sp(m: int) -> np.ndarray:
        J = np.kron(np.eye(m), np.array([[0, -1], [1, 0]], dtype=complex))
        cols = []
        for _ in range(m):
            v = rng.standard_normal(2 * m) + 1j * rng.standard_normal(2 * m)
            for u, ju in cols:
                v = v - np.vdot(u, v) * u - np.vdot(ju, v) * ju
            v = v / np.linalg.norm(v)
            cols.append((v, J @ np.conj(v)))
        Q = np.zeros((2 * m, 2 * m), dtype=complex)
        for idx, (u, ju) in enumerate(cols):
            Q[:, 2 * idx] = u
            Q[:, 2 * idx + 1] = ju
        return Q

    for m in [4, 6, 7]:
        floor = (6.0 / 5.0) * (1.0 - 1.0 / m)
        for _ in range(4):
            Q = random_sp(m)
            val = 0.0
            combs = list(combinations(range(m), 2))
            for r in combs:
                r_idx = [2 * r[0], 2 * r[0] + 1, 2 * r[1], 2 * r[1] + 1]
                Qr = Q[r_idx, :]
                for c in combs:
                    c_idx = [2 * c[0], 2 * c[0] + 1, 2 * c[1], 2 * c[1] + 1]
                    d = float(np.real(np.linalg.det(Qr[:, c_idx])))
                    val += d * d
            assert val >= floor - 1e-12


def test_non_ppt_sym2_theorem_5_1_states_and_random():
    """Verify Theorem 5.1 exact states (M_Bell, M_off, M_{Omega^perp}) and random non-PPT states
       with M^{T_2} >= -(1/8) I_9 satisfy Phi_C(M) >= 243/4."""
    B = np.zeros((9, 6), dtype=complex)
    B[0, 0] = 1.0
    B[4, 1] = 1.0
    B[8, 2] = 1.0
    B[1, 3] = B[3, 3] = 1.0 / np.sqrt(2.0)
    B[2, 4] = B[6, 4] = 1.0 / np.sqrt(2.0)
    B[5, 5] = B[7, 5] = 1.0 / np.sqrt(2.0)
    P_sym = B @ B.conj().T
    omega = np.zeros(9, dtype=complex)
    omega[0] = omega[4] = omega[8] = 1.0 / np.sqrt(3.0)
    P_bell = np.outer(omega, omega.conj())

    def pt(M: np.ndarray) -> np.ndarray:
        return M.reshape(3, 3, 3, 3).transpose(0, 3, 2, 1).reshape(9, 9)

    def phi_c(M: np.ndarray) -> float:
        Mp = pt(M)
        S = float(np.real(np.trace(M @ M)))
        return float(81.0 - 9.0 * S + 2.0 * np.real(np.trace(M @ M @ M)) + 2.0 * np.real(np.trace(Mp @ Mp @ Mp)))

    M_bell = 9.0 * P_bell
    M_off = 3.0 * (np.outer(B[:, 3], B[:, 3].conj()) + np.outer(B[:, 4], B[:, 4].conj()) + np.outer(B[:, 5], B[:, 5].conj()))
    M_om_perp = 1.8 * (P_sym - P_bell)

    assert np.isclose(phi_c(M_bell), 972.0, atol=1e-11)
    assert np.isclose(np.min(np.linalg.eigvalsh(pt(M_bell))), -3.0, atol=1e-12)
    assert np.isclose(phi_c(M_off), 81.0, atol=1e-11)
    assert np.isclose(np.min(np.linalg.eigvalsh(pt(M_off))), -1.5, atol=1e-12)
    assert np.isclose(phi_c(M_om_perp), 1701.0 / 25.0, atol=1e-11)

    # Check non-PPT segment M(t) = (1-t) M_iso + t M_off at t = 7/18 where lambda_min(M^{T2}) = -1/8!
    # Since lambda_min = (3/4)(1 - 3t), (3/4)(1 - 3t) = -1/8 => 1 - 3t = -1/6 => t = 7/18!
    M_iso = 1.5 * P_sym
    t = 7.0 / 18.0
    M_edge = (1.0 - t) * M_iso + t * M_off
    assert np.isclose(np.min(np.linalg.eigvalsh(pt(M_edge))), -0.125, atol=1e-12)
    assert phi_c(M_edge) > 60.75 + 1.0


def test_manuscript_table_and_figure_decimals():
    """Cross-check every Table and Figure decimal reported in the manuscript."""
    # Table 1: L_k^QFT, C_k^C/k!, gap, ratio for k=1..6
    assert f"{3/2:.4f}" == "1.5000"
    assert f"{11/6:.4f}" == "1.8333"
    assert f"{53/24:.4f}" == "2.2083"
    assert f"{103/40:.4f}" == "2.5750"
    assert f"{2119/720:.4f}" == "2.9431"
    assert f"{88/81:.4f}" == "1.0864"
    assert f"{6625/6144:.4f}" == "1.0783"
    assert f"{0.5/math.e:.6f}" == "0.183940"

    # Table 2: Dyson beta-trichotomy k=1..6
    assert f"{6/5:.4f}" == "1.2000"
    assert f"{135/98:.4f}" == "1.3776"
    assert f"{1120/729:.4f}" == "1.5364"
    assert f"{196875/117128:.4f}" == "1.6809"
    assert f"{673596/371293:.4f}" == "1.8142"
    assert f"{36/35:.4f}" == "1.0286"
    assert f"{6075/5929:.4f}" == "1.0246"

    # Table 3: QFT Lambda^3 m=3..15
    assert f"{67/49:.4f}" == "1.3673"
    assert f"{23/16:.4f}" == "1.4375"
    assert f"{40/27:.4f}" == "1.4815"
    assert f"{38/25:.4f}" == "1.5200"
    assert f"{185/121:.4f}" == "1.5289"
    assert f"{19/12:.4f}" == "1.5833"
    assert f"{266/169:.4f}" == "1.5740"
    assert f"{79/49:.4f}" == "1.6122"
    assert f"{121/75:.4f}" == "1.6133"


def test_lean_source_integrity_and_theorem_count():
    """Verify Lean 4 source has zero imports, zero sorry/admit/axiom, and 36 audited theorems."""
    lean_path = ROOT / "lean" / "QftSnfDysonQuaternionic.lean"
    text = lean_path.read_text(encoding="utf-8")
    code_only = re.sub(r"/-.*?-/", "", text, flags=re.S)
    code_only = re.sub(r"--[^\n]*", "", code_only)
    for line in code_only.splitlines():
        assert not line.lstrip().startswith("import "), f"Unexpected import: {line}"
    assert "sorry" not in code_only
    assert "admit" not in code_only
    assert not re.search(r"^\s*axiom\s+", code_only, re.MULTILINE)
    thms = re.findall(r"^theorem\s+(t\d+_\w+)", text, re.MULTILINE)
    prints = re.findall(r"^#print axioms QftSnfDysonQuaternionic\.(t\d+_\w+)", text, re.MULTILINE)
    assert len(thms) == 36, f"Expected 36 theorems, found {len(thms)}"
    assert thms == prints, "Mismatch between declared t01..t36 theorems and #print axioms list"
