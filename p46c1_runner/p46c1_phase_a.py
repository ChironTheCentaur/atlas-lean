#!/usr/bin/env python3
"""
P46-C1 Phase A Runner — 3D Ising Mixed-Correlator Bootstrap at Lambda >= 15 (SDPB 3.1.0).

Zero external Python dependencies (uses Python 3 stdlib C-accelerated `decimal` / libmpdec).
Exact conventions match `PhyslibExt/CondensedMatter/IsingModel/Criticality/Bootstrap3DMixed*.lean`:
  - Five crossing equations: <ssss>-, <eeee>-, <sese>-, <ssee>-, <ssee>+
  - Normalized derivatives F_pm / (2 * 4^{-a}) in (x, y) around z = zbar = 1/2
  - Exact 8-term `casEqn` (delta = 0) and 32-term `mixCasEqn` (delta != 0) radial solvers
  - Exact 2D Casimir PDE transverse derivative recurrence to arbitrary Lambda
  - Laguerre-node exact-pole rational interpolation for SDPB 3.1.0 `pmp.json`
  - Independent exact-block verification + 220-bit rational rounding of every excluding functional
"""

import argparse
import decimal
from decimal import Decimal
from fractions import Fraction
import json
import math
import multiprocessing as mp
import os
from pathlib import Path
import pickle
import re
import subprocess
import sys
import time

D = Decimal

# Working decimal precision: 180 digits (~598 bits > 512-bit SDPB)
PREC_DIGITS = 180
decimal.getcontext().prec = PREC_DIGITS

# Exact 8-term equal-external stencil (`casEqn` in Bootstrap3DCasimirPDE.lean)
EQ_STENCIL = [
    (1, -1, 2, 4, 2),
    (1, 1, -2, 2, 4),
    (3, -3, -2, 4, -2),
    (3, 3, 2, -2, 4),
    (5, -3, 2, 2, -4),
    (5, 3, -2, -4, 2),
    (7, -1, -2, -2, -4),
    (7, 1, 2, -4, -2),
]

# Exact 32-term mixed stencil (`mixCasEqn` in Bootstrap3DMixedCasimirPDE/Operator.lean)
MIX_STENCIL = [
    (1, -1, 2, 0, 0, 0, 8, 4),
    (2, -2, 2, 4, 0, 16, 8, 4),
    (3, -3, -2, -4, 0, 16, -8, 4),
    (4, -4, -2, 0, 0, 0, -8, 4),
    (1, 1, -2, 0, 0, 0, -4, -8),
    (2, 0, 0, 0, 16, -16, 4, -4),
    (3, -1, 2, 12, 16, 0, 8, 4),
    (4, -2, -2, -12, -16, 0, -8, 4),
    (5, -3, 0, 0, -16, -16, -4, -4),
    (6, -4, 2, 0, 0, 0, 4, -8),
    (2, 2, -2, -4, -16, 0, -4, -8),
    (3, 1, -2, -12, 0, -16, -4, -8),
    (4, 0, 0, 0, 16, -16, 0, 0),
    (5, -1, 0, 0, -16, -16, 0, 0),
    (6, -2, 2, 12, 0, -16, 4, -8),
    (7, -3, 2, 4, 16, 0, 4, -8),
    (3, 3, 2, 4, -16, 0, -4, 8),
    (4, 2, 2, 12, 0, 16, -4, 8),
    (5, 1, 0, 0, 16, 16, 0, 0),
    (6, 0, 0, 0, -16, 16, 0, 0),
    (7, -1, -2, -12, 0, 16, 4, 8),
    (8, -2, -2, -4, 16, 0, 4, 8),
    (4, 4, 2, 0, 0, 0, -4, 8),
    (5, 3, 0, 0, 16, 16, 4, 4),
    (6, 2, -2, -12, 16, 0, 8, -4),
    (7, 1, 2, 12, -16, 0, -8, -4),
    (8, 0, 0, 0, -16, 16, -4, 4),
    (9, -1, -2, 0, 0, 0, 4, 8),
    (6, 4, -2, 0, 0, 0, 8, -4),
    (7, 3, -2, -4, 0, -16, 8, -4),
    (8, 2, 2, 4, 0, -16, -8, -4),
    (9, 1, 2, 0, 0, 0, -8, -4),
]

# Phase A target points for #105 box [517/1000, 5195/10000] x [7/5, 57/40]
# inside proved strip [1/2, 5184/10000] x [1/2, 73/50]
PHASE_A_POINTS = [
    ("interior_ising_ctrl", "0.5181489", "1.412625", "ALLOWED"),  # sanity control
    ("edge_bot_mid",        "0.5180",    "1.4000",   "EXCLUDED"), # known EXCLUDED at L=15
    ("edge_bot_left",       "0.5170",    "1.4000",   "EXCLUDED"),
    ("edge_bot_right",      "0.5184",    "1.4000",   "EXCLUDED"),
    ("edge_left_mid",       "0.5170",    "1.4126",   "EXCLUDED"),
    ("edge_top_left",       "0.5170",    "1.4250",   "EXCLUDED"),
    ("edge_top_mid",        "0.5180",    "1.4250",   "EXCLUDED"),
    ("edge_top_right",      "0.5184",    "1.4250",   "EXCLUDED"),
]


def _init_worker(prec: int):
    decimal.getcontext().prec = prec


def deriv_basis_keys(L: int):
    """Canonical derivative index ordering for odd (F_-) and even (F_+) crossing equations."""
    odd_keys = []
    even_keys = []
    for n in range(L // 2 + 1):
        for m in range(L - 2 * n + 1):
            if m % 2 == 1:
                odd_keys.append((m, 2 * n))
            else:
                even_keys.append((m, 2 * n))
    return odd_keys, even_keys


# Exact 117-term pure-integer 4th-order diagonal radial ODE for d=3 (eps=1/2):
# sum_{(m, j, eS, eP, ec2, ec4, coef)} coef * S^eS * P^eP * c2^ec2 * c4^ec4 * r^{j+m} g^{(j)}(r) = 0
# where c2 = (Delta*(Delta-3) + ell*(ell+1))/2, c4 = (Delta-1)*(Delta-2)*ell*(ell+1),
# giving an O(K) 8-term scalar recurrence for G(4r/(1+r)^2, 4r/(1+r)^2) / (4r)^Delta = sum c_k r^k
# completely independent of spin ell (exact to 10^-175, 200x-20000x faster than 2D sweep).
RADIAL_ODE_TERMS = [
    (0, 0, 0, 0, 0, 1, 1), (0, 0, 0, 0, 1, 0, -4), (0, 1, 0, 0, 1, 0, 4),
    (0, 2, 0, 0, 1, 0, -2), (0, 4, 0, 0, 0, 0, 1), (1, 0, 0, 0, 0, 1, 1),
    (1, 0, 0, 0, 1, 0, -4), (1, 0, 0, 1, 0, 0, -16), (1, 0, 1, 0, 1, 0, -16),
    (1, 1, 0, 0, 1, 0, 4), (1, 1, 0, 1, 0, 0, 16), (1, 1, 1, 0, 1, 0, 16),
    (1, 2, 0, 0, 1, 0, -2), (1, 2, 0, 1, 0, 0, -16), (1, 3, 1, 0, 0, 0, -16),
    (1, 4, 0, 0, 0, 0, 1), (2, 0, 0, 0, 0, 1, -3), (2, 0, 0, 0, 1, 0, 4),
    (2, 0, 0, 1, 0, 0, -16), (2, 0, 1, 0, 1, 0, -16), (2, 0, 1, 1, 0, 0, -64),
    (2, 0, 2, 0, 1, 0, -32), (2, 1, 0, 1, 0, 0, 16), (2, 1, 1, 0, 1, 0, 16),
    (2, 1, 1, 1, 0, 0, 128), (2, 2, 0, 0, 0, 0, -12), (2, 2, 0, 0, 1, 0, 6),
    (2, 2, 0, 1, 0, 0, 16), (2, 2, 2, 0, 0, 0, 80), (2, 3, 0, 0, 0, 0, -12),
    (2, 3, 1, 0, 0, 0, -16), (2, 4, 0, 0, 0, 0, -3), (3, 0, 0, 0, 0, 1, -3),
    (3, 0, 0, 0, 1, 0, 4), (3, 0, 0, 1, 0, 0, 64), (3, 0, 1, 1, 0, 0, -64),
    (3, 0, 2, 0, 1, 0, -32), (3, 0, 2, 1, 0, 0, -256), (3, 1, 1, 0, 0, 0, 64),
    (3, 1, 1, 0, 1, 0, -32), (3, 1, 1, 1, 0, 0, -128), (3, 1, 3, 0, 0, 0, -128),
    (3, 2, 0, 0, 0, 0, -12), (3, 2, 0, 0, 1, 0, 6), (3, 2, 0, 1, 0, 0, 32),
    (3, 2, 1, 0, 0, 0, 96), (3, 2, 2, 0, 0, 0, 80), (3, 3, 0, 0, 0, 0, -12),
    (3, 3, 1, 0, 0, 0, 32), (3, 4, 0, 0, 0, 0, -3), (4, 0, 0, 0, 0, 1, 3),
    (4, 0, 0, 0, 1, 0, -4), (4, 0, 0, 1, 0, 0, -64), (4, 0, 1, 1, 0, 0, 64),
    (4, 0, 2, 0, 1, 0, 32), (4, 0, 2, 1, 0, 0, 256), (4, 1, 0, 0, 0, 0, 24),
    (4, 1, 0, 0, 1, 0, -12), (4, 1, 0, 1, 0, 0, -64), (4, 1, 1, 0, 0, 0, 64),
    (4, 1, 1, 0, 1, 0, -32), (4, 1, 1, 1, 0, 0, -128), (4, 1, 2, 0, 0, 0, -160),
    (4, 1, 3, 0, 0, 0, -128), (4, 2, 0, 0, 0, 0, 48), (4, 2, 0, 0, 1, 0, -6),
    (4, 2, 0, 1, 0, 0, -32), (4, 2, 1, 0, 0, 0, 96), (4, 2, 2, 0, 0, 0, -80),
    (4, 3, 0, 0, 0, 0, 24), (4, 3, 1, 0, 0, 0, 32), (4, 4, 0, 0, 0, 0, 3),
    (5, 0, 0, 0, 0, 1, 3), (5, 0, 0, 0, 1, 0, -4), (5, 0, 0, 1, 0, 0, 16),
    (5, 0, 1, 0, 1, 0, 16), (5, 0, 1, 1, 0, 0, 64), (5, 0, 2, 0, 1, 0, 32),
    (5, 1, 0, 0, 0, 0, 24), (5, 1, 0, 0, 1, 0, -12), (5, 1, 0, 1, 0, 0, -16),
    (5, 1, 1, 0, 0, 0, -96), (5, 1, 1, 0, 1, 0, 16), (5, 1, 1, 1, 0, 0, 128),
    (5, 1, 2, 0, 0, 0, -160), (5, 2, 0, 0, 0, 0, 48), (5, 2, 0, 0, 1, 0, -6),
    (5, 2, 0, 1, 0, 0, -16), (5, 2, 1, 0, 0, 0, -96), (5, 2, 2, 0, 0, 0, -80),
    (5, 3, 0, 0, 0, 0, 24), (5, 3, 1, 0, 0, 0, -16), (5, 4, 0, 0, 0, 0, 3),
    (6, 0, 0, 0, 0, 1, -1), (6, 0, 0, 0, 1, 0, 4), (6, 0, 0, 1, 0, 0, 16),
    (6, 0, 1, 0, 1, 0, 16), (6, 1, 0, 0, 0, 0, -24), (6, 1, 0, 0, 1, 0, 8),
    (6, 1, 0, 1, 0, 0, 48), (6, 1, 1, 0, 0, 0, -96), (6, 1, 1, 0, 1, 0, 16),
    (6, 2, 0, 0, 0, 0, -36), (6, 2, 0, 0, 1, 0, 2), (6, 2, 0, 1, 0, 0, 16),
    (6, 2, 1, 0, 0, 0, -96), (6, 3, 0, 0, 0, 0, -12), (6, 3, 1, 0, 0, 0, -16),
    (6, 4, 0, 0, 0, 0, -1), (7, 0, 0, 0, 0, 1, -1), (7, 0, 0, 0, 1, 0, 4),
    (7, 1, 0, 0, 0, 0, -24), (7, 1, 0, 0, 1, 0, 8), (7, 2, 0, 0, 0, 0, -36),
    (7, 2, 0, 0, 1, 0, 2), (7, 3, 0, 0, 0, 0, -12), (7, 4, 0, 0, 0, 0, -1),
]


def solve_diag_radial_ode(Delta: Decimal, ell: int, S: Decimal, P: Decimal, K: int):
    """Exact O(K) 8-term radial recurrence for c_k (returns None if indicial pivot vanishes)."""
    ell_fac = D(ell * (ell + 1))
    c2 = (Delta * (Delta - D(3)) + ell_fac) * D("0.5")
    c4 = (Delta - D(1)) * (Delta - D(2)) * ell_fac
    S_pows = [D(1), S, S * S, S * S * S]
    P_pows = [D(1), P]
    c2_pows = [D(1), c2]
    c4_pows = [D(1), c4]

    tab = [[D(0)] * 5 for _ in range(8)]
    for m, j, eS, eP, ec2, ec4, coef in RADIAL_ODE_TERMS:
        tab[m][j] += D(coef) * S_pows[eS] * P_pows[eP] * c2_pows[ec2] * c4_pows[ec4]

    # Exact factored indicial polynomial at m=0:
    # piv(n) = n * (2*Delta + n - 3) * (Delta + n - ell - 2) * (Delta + n + ell - 1)
    c = [D(0)] * (K + 1)
    c[0] = D(1)
    two_D_m3 = D(2) * Delta - D(3)
    D_m_ell_m2 = Delta - D(ell + 2)
    D_p_ell_m1 = Delta + D(ell - 1)
    one, two, three = D(1), D(2), D(3)
    for n in range(1, K + 1):
        dn = D(n)
        piv = dn * (two_D_m3 + dn) * (D_m_ell_m2 + dn) * (D_p_ell_m1 + dn)
        if abs(piv) < D("1e-100"):
            return None
        rhs = D(0)
        m_hi = 7 if n >= 7 else n
        for m in range(1, m_hi + 1):
            cs = tab[m]
            r = Delta + D(n - m)
            val = cs[0] + r * (cs[1] + (r - one) * (cs[2] + (r - two) * (cs[3] + (r - three) * cs[4])))
            rhs += val * c[n - m]
        c[n] = -rhs / piv
    return c


def solve_eq_radial(Delta: Decimal, ell: int, K: int):
    """Fast exact equal-external (`delta = 0`) radial solver. Returns level_sums[0..K]."""
    ode_res = solve_diag_radial_ode(Delta, ell, D(0), D(0), K)
    if ode_res is not None:
        return ode_res
    C = Delta * (Delta - D(3)) + D(ell * (ell + 1))
    half = D("0.5")
    two = D(2)
    a = [{} for _ in range(K + 1)]

    def eval_eq(N, M):
        s = D(0)
        for dn, dm, sc, p, q in EQ_STENCIL:
            sn = N - dn
            if sn < 0:
                continue
            val = a[sn].get(M - dm)
            if val is not None:
                sm = M - dm
                mu = (Delta + D(sn + sm)) * half
                nu = (Delta + D(sn - sm)) * half
                s += D(sc) * (C - two * (mu * mu + nu * nu) + D(p) * mu + D(q) * nu) * val
        return s

    a[0][-ell] = D(1)
    for m in range(-ell + 2, ell + 1, 2):
        mu = (Delta + D(m)) * half
        nu = (Delta - D(m)) * half
        piv = two * (C - two * (mu * mu + nu * nu) + D(4) * mu + two * nu)
        a[0][m] = -eval_eq(1, m - 1) / piv

    s0 = sum(a[0].values(), D(0))
    for m in a[0]:
        a[0][m] /= s0

    for n in range(2, K + 1, 2):
        m_min = -(ell + n)
        m_max = ell + n
        m = m_min
        while m <= 0:
            mu = (Delta + D(n + m)) * half
            nu = (Delta + D(n - m)) * half
            piv = two * (C - two * (mu * mu + nu * nu) + D(4) * mu + two * nu)
            a[n][m] = -eval_eq(n + 1, m - 1) / piv
            m += 2
        m = m_max
        while m > 0:
            mu = (Delta + D(n + m)) * half
            nu = (Delta + D(n - m)) * half
            piv = D(-2) * (C - two * (mu * mu + nu * nu) + two * mu + D(4) * nu)
            a[n][m] = -eval_eq(n + 1, m + 1) / piv
            m -= 2

    return [sum(a[n].values(), D(0)) for n in range(K + 1)]


def solve_mix_radial(Delta: Decimal, ell: int, delta: Decimal, K: int):
    """Fast exact unequal-external radial solver. Returns (level_sums, rp_coeffs)."""
    if delta == 0:
        ls = solve_eq_radial(Delta, ell, K)
        return ls, list(ls)

    p_dd = delta * delta * D("0.25")
    ls_ode = solve_diag_radial_ode(Delta, ell, delta, p_dd, K)
    pm_ode = solve_diag_radial_ode(Delta, ell, D(0), -p_dd, K)
    if ls_ode is not None and pm_ode is not None:
        rp_ode = [(-v if (k & 1) else v) for k, v in enumerate(pm_ode)]
        return ls_ode, rp_ode

    C = Delta * (Delta - D(3)) + D(ell * (ell + 1))
    d2 = delta * delta
    half = D("0.5")
    two = D(2)
    a = [{} for _ in range(K + 1)]

    def coef(mu, nu, e, al, be, ga, p, q):
        return (
            D(e) * (C - two * (mu * mu + nu * nu))
            + D(al) * d2
            + delta * (D(be) * mu + D(ga) * nu)
            + D(p) * mu
            + D(q) * nu
        )

    def eval_mix(N, M):
        s = D(0)
        for dn, dm, e, al, be, ga, p, q in MIX_STENCIL:
            sn = N - dn
            if sn < 0:
                continue
            val = a[sn].get(M - dm)
            if val is not None:
                sm = M - dm
                mu = (Delta + D(sn + sm)) * half
                nu = (Delta + D(sn - sm)) * half
                s += coef(mu, nu, e, al, be, ga, p, q) * val
        return s

    a[0][-ell] = D(1)
    for m in range(-ell + 2, ell + 1, 2):
        mu = (Delta + D(m)) * half
        nu = (Delta - D(m)) * half
        piv = coef(mu, nu, 2, 0, 0, 0, 8, 4)
        a[0][m] = -eval_mix(1, m - 1) / piv

    s0 = sum(a[0].values(), D(0))
    for m in a[0]:
        a[0][m] /= s0

    for n in range(1, K + 1):
        m_min = -(ell + n)
        m_max = ell + n
        m = m_min
        while m <= 0:
            mu = (Delta + D(n + m)) * half
            nu = (Delta + D(n - m)) * half
            piv = coef(mu, nu, 2, 0, 0, 0, 8, 4)
            a[n][m] = -eval_mix(n + 1, m - 1) / piv
            m += 2
        m = m_max
        while m > 0:
            mu = (Delta + D(n + m)) * half
            nu = (Delta + D(n - m)) * half
            piv = coef(mu, nu, -2, 0, 0, 0, -4, -8)
            a[n][m] = -eval_mix(n + 1, m + 1) / piv
            m -= 2

    level_sums = [sum(a[n].values(), D(0)) for n in range(K + 1)]

    # Prefactor ((1 - rho)/(1 + rho))^{2*delta}
    pref = [D(0)] * (K + 1)
    pref[0] = D(1)
    for k in range(K):
        prev = pref[k - 1] * D(k - 1) if k >= 1 else D(0)
        pref[k + 1] = (prev - D(4) * delta * pref[k]) / D(k + 1)

    rp_coeffs = [D(0)] * (K + 1)
    for k in range(K + 1):
        s = D(0)
        for i in range(k + 1):
            s += pref[k - i] * level_sums[i]
        rp_coeffs[k] = s
    return level_sums, rp_coeffs


def precompute_rho_taylor(L: int):
    """Taylor series of rho(1/2 + x)/rho_0 and d/dx log(rho(1/2 + x))."""
    sqrt2 = D(2).sqrt()
    rho0 = D(3) - D(2) * sqrt2
    inv_z = [D(2) * (D(-2) ** k) for k in range(L + 1)]
    inv_sqrt_1mz = [D(0)] * (L + 1)
    inv_sqrt_1mz[0] = sqrt2
    for k in range(L):
        inv_sqrt_1mz[k + 1] = inv_sqrt_1mz[k] * D(2 * k + 1) / D(k + 1)
    dlog = [D(0)] * L
    for k in range(L):
        s = D(0)
        for i in range(k + 1):
            s += inv_z[i] * inv_sqrt_1mz[k - i]
        dlog[k] = s
    rho_ratio = [D(0)] * (L + 1)
    rho_ratio[0] = D(1)
    for k in range(L):
        s = D(0)
        for i in range(k + 1):
            s += rho_ratio[i] * dlog[k - i]
        rho_ratio[k + 1] = s / D(k + 1)
    return rho0, dlog, rho_ratio


def poly_pow_series(dlog, p: Decimal, L: int):
    c = [D(0)] * (L + 1)
    c[0] = D(1)
    for k in range(L):
        s = D(0)
        for i in range(k + 1):
            s += c[i] * dlog[k - i]
        c[k + 1] = p * s / D(k + 1)
    return c


def eval_diagonal_taylor(coeffs_k, Delta: Decimal, rho0: Decimal, dlog, rho_ratio, L: int):
    """Taylor series of G(x, 0) / (4*rho0)^Delta around x = 0 up to x^L."""
    K = len(coeffs_k) - 1
    rho0_pows = [D(1)] * (K + 1)
    for k in range(1, K + 1):
        rho0_pows[k] = rho0_pows[k - 1] * rho0

    Q = [D(0)] * (L + 1)
    Q[0] = coeffs_k[K] * rho0_pows[K]
    for k in range(K - 1, -1, -1):
        newQ = [D(0)] * (L + 1)
        for i in range(L + 1):
            qi = Q[i]
            if qi:
                for j in range(L + 1 - i):
                    newQ[i + j] += qi * rho_ratio[j]
        newQ[0] += coeffs_k[k] * rho0_pows[k]
        Q = newQ

    R_Delta = poly_pow_series(dlog, Delta, L)
    res = [D(0)] * (L + 1)
    for i in range(L + 1):
        ri = R_Delta[i]
        for j in range(L + 1 - i):
            res[i + j] += ri * Q[j]
    return res


def fill_transverse_casimir(diag_taylor, C2: Decimal, S: Decimal, P: Decimal, L: int):
    """Exact 2D Casimir PDE transverse derivative recurrence for g^{(a,b)}(x, y)."""
    max_n = L // 2
    c = [[D(0)] * (L - 2 * n + 1) for n in range(max_n + 1)]
    for m in range(L + 1):
        c[0][m] = diag_taylor[m]

    A0 = [D("0.125"), D("0.25"), D("-0.5"), D(-1)]
    A1 = [D("-0.5"), D(-3)]
    B0 = [D("0.25"), D(-1), D(-3)]
    U2 = [D("0.25"), D(1), D(1)]
    U1 = [D("0.5"), D(1)]
    OMU = [D("0.5"), D(-1)]
    CP = [D(2) * P + C2, D(4) * P]
    two, four, Sp1 = D(2), D(4), S + D(1)

    def get_c(n_idx, m_idx):
        if n_idx < 0 or n_idx > max_n or m_idx < 0 or m_idx > L - 2 * n_idx:
            return D(0)
        return c[n_idx][m_idx]

    for n_target in range(1, max_n + 1):
        piv = D(n_target * n_target)
        yy_fac = D(2 * n_target * (2 * n_target - 1))
        y_fac = D(2 * n_target)
        q1 = n_target - 1
        q2 = n_target - 2
        yy_fac1 = D(2 * q1 * (2 * q1 - 1)) if q1 >= 1 else D(0)
        for m_target in range(0, L - 2 * n_target + 1):
            s = D(0)
            for d, ad in enumerate(A0):
                j = m_target - d
                if j >= 0:
                    s += two * ad * D((j + 2) * (j + 1)) * get_c(q1, j + 2)
                    if d > 0:
                        s += two * ad * (yy_fac + y_fac) * get_c(n_target, j)
            if q2 >= 0:
                for d, ad in enumerate(A1):
                    j = m_target - d
                    if j >= 0:
                        s += two * ad * D((j + 2) * (j + 1)) * get_c(q2, j + 2)
            if yy_fac1:
                for d, ad in enumerate(A1):
                    j = m_target - d
                    if j >= 0:
                        s += two * ad * yy_fac1 * get_c(q1, j)
            if q1 >= 1:
                for d, bd in enumerate(B0):
                    j = m_target - d
                    if j >= 0:
                        s += four * bd * D((j + 1) * (2 * q1)) * get_c(q1, j + 1)
                for d, ud in enumerate(U1):
                    j = m_target - d
                    if j >= 0:
                        s += D(-8) * Sp1 * ud * D(2 * q1) * get_c(q1, j)
                for d, od in enumerate(OMU):
                    j = m_target - d
                    if j >= 0:
                        s += D(-2) * od * D(2 * q1) * get_c(q1, j)
            if q2 >= 1:
                s += D(-4) * D((m_target + 1) * (2 * q2)) * get_c(q2, m_target + 1)
            for d, ud in enumerate(U2):
                j = m_target - d
                if j >= 0:
                    s += (D(-4) * Sp1 - two) * ud * D(j + 1) * get_c(q1, j + 1)
            if q2 >= 0:
                s += (D(-4) * Sp1 + two) * D(m_target + 1) * get_c(q2, m_target + 1)
            for d, cd in enumerate(CP):
                j = m_target - d
                if j >= 0:
                    s += D(-2) * cd * get_c(q1, j)
            c[n_target][m_target] = -s / piv
    return c


def mul_2d_taylor(A, B, L: int):
    max_n = L // 2
    out = [[D(0)] * (L - 2 * n + 1) for n in range(max_n + 1)]
    for n1 in range(len(A)):
        for m1 in range(len(A[n1])):
            v1 = A[n1][m1]
            if not v1:
                continue
            for n2 in range(max_n - n1 + 1):
                if n2 >= len(B):
                    break
                n = n1 + n2
                max_m2 = L - 2 * n - m1
                for m2 in range(min(len(B[n2]), max_m2 + 1)):
                    out[n][m1 + m2] += v1 * B[n2][m2]
    return out


def v_pow_taylor(a: Decimal, L: int):
    """2D Taylor series of (4v)^a = ((1 - 2x)^2 - 4y^2)^a."""
    max_n = L // 2
    out = [[D(0)] * (L - 2 * n + 1) for n in range(max_n + 1)]
    binom_a_n = D(1)
    neg4_pow = D(1)
    for n in range(max_n + 1):
        exp_x = D(2) * a - D(2 * n)
        coeff_x = D(1)
        pref = binom_a_n * neg4_pow
        for m in range(L - 2 * n + 1):
            out[n][m] = pref * coeff_x
            coeff_x = coeff_x * (exp_x - D(m)) * D(-2) / D(m + 1)
        binom_a_n = binom_a_n * (a - D(n)) / D(n + 1)
        neg4_pow *= D(-4)
    return out


def crossing_vec_from_g(g_taylor, va_taylor, odd_keys, even_keys, fact, L: int):
    """Compute (F_- derivs at odd_keys, F_+ derivs at even_keys) for given (4v)^a * g."""
    H = mul_2d_taylor(va_taylor, g_taylor, L)
    f_minus = [H[y // 2][m] * fact[m] * fact[y] for (m, y) in odd_keys]
    f_plus = [H[y // 2][m] * fact[m] * fact[y] for (m, y) in even_keys]
    return f_minus, f_plus


_LAGUERRE_CACHE = {}


def laguerre_nodes(n: int, alpha: Decimal):
    """Exact roots of Laguerre polynomial L_n(alpha * x) polished to 180 digits (memoized)."""
    key = (n, str(alpha))
    if key in _LAGUERRE_CACHE:
        return list(_LAGUERRE_CACHE[key])

    def eval_L_float(deg, t):
        p0, p1 = 1.0, 1.0 - t
        for k in range(1, deg):
            p2 = ((2 * k + 1 - t) * p1 - k * p0) / (k + 1)
            p0, p1 = p1, p2
        return p1

    def eval_L_dec(deg, t):
        p0, p1 = D(1), D(1) - t
        for k in range(1, deg):
            p2 = ((D(2 * k + 1) - t) * p1 - D(k) * p0) / D(k + 1)
            p0, p1 = p1, p2
        return p1, D(deg) * (p1 - p0) / t

    t_roots = [1.0]
    for m in range(2, n + 1):
        brackets = [0.0] + t_roots + [4.0 * m + 50.0]
        new_roots = []
        for i in range(m):
            lo, hi = brackets[i], brackets[i + 1]
            flo = eval_L_float(m, lo)
            for _ in range(70):
                mid = 0.5 * (lo + hi)
                fmid = eval_L_float(m, mid)
                if (flo > 0 and fmid > 0) or (flo < 0 and fmid < 0):
                    lo, flo = mid, fmid
                else:
                    hi = mid
            new_roots.append(0.5 * (lo + hi))
        t_roots = new_roots

    roots = []
    for r in t_roots:
        t = D(repr(r))
        for _ in range(8):
            val, dval = eval_L_dec(n, t)
            step = val / dval
            t -= step
            if abs(step) < D("1e-170"):
                break
        roots.append(t / alpha)
    _LAGUERRE_CACHE[key] = tuple(roots)
    return roots


def poly_from_newton(xs, ys):
    """Newton divided-difference interpolation to monomial coefficients c[0..d]."""
    n = len(xs)
    dd = list(ys)
    for j in range(1, n):
        for i in range(n - 1, j - 1, -1):
            dd[i] = (dd[i] - dd[i - 1]) / (xs[i] - xs[i - j])
    coeffs = [D(0)] * n
    coeffs[0] = dd[n - 1]
    for k in range(n - 2, -1, -1):
        xk = xs[k]
        for i in range(n - 1, 0, -1):
            coeffs[i] = coeffs[i - 1] - xk * coeffs[i]
        coeffs[0] = dd[k] - xk * coeffs[0]
    return coeffs


def poles_3d(ell: int, Delta_min: Decimal, is_odd_sector: bool, pole_order: int):
    raw = []
    step = 1 if is_odd_sector else 2
    for k in range(step, pole_order + 1, step):
        raw.append(D(1 - ell - k))
    for k in range(step, min(ell, pole_order) + 1, step):
        raw.append(D(ell + 2 - k))
    for k in range(1, pole_order // 2 + 1):
        raw.append(D("1.5") - D(k))
    shifted = sorted(set(p - Delta_min for p in raw), reverse=True)
    has_zero = D(0) in shifted
    neg_poles = [p for p in shifted if p < D(0)]
    return has_zero, neg_poles


def _fmt(val: Decimal, sig: int = 165) -> str:
    if val == 0:
        return "0"
    return format(val.normalize(), f".{sig}g")


# --- Parallel worker functions ---

def _worker_eq_spin(args):
    ell, Delta_min_str, L, K, pole_order, nodes_str, neg_poles_str = args
    Delta_min = D(Delta_min_str)
    nodes = [D(s) for s in nodes_str]
    neg_poles = [D(s) for s in neg_poles_str]
    rho0, dlog, rho_ratio = precompute_rho_taylor(L)

    # Return 2D Taylor tables g_eq(x_i) scaled by prod(x_i - p) at each node!
    # Independent of (ds, de)! So we can cache across all Phase A / Phase B points!
    g_tables = []
    for x in nodes:
        Delta = Delta_min + x
        C2 = Delta * (Delta - D(3)) + D(ell * (ell + 1))
        ls = solve_eq_radial(Delta, ell, K)
        t_eq = eval_diagonal_taylor(ls, Delta, rho0, dlog, rho_ratio, L)
        g_eq = fill_transverse_casimir(t_eq, C2, D(0), D(0), L)
        denom = D(1)
        for p in neg_poles:
            denom *= (x - p)
        g_scaled = [[v * denom for v in row] for row in g_eq]
        g_tables.append(g_scaled)
    return ell, g_tables


def _worker_odd_spin(args):
    ell, Delta_min_str, ds_str, de_str, L, K, pole_order, nodes_str, neg_poles_str, has_zero = args
    Delta_min = D(Delta_min_str)
    ds, de = D(ds_str), D(de_str)
    Sig = (ds + de) / D(2)
    delta = de - ds
    nodes = [D(s) for s in nodes_str]
    neg_poles = [D(s) for s in neg_poles_str]
    rho0, dlog, rho_ratio = precompute_rho_taylor(L)
    odd_keys, even_keys = deriv_basis_keys(L)
    n_comp = len(odd_keys)
    fact = [D(1)] * (L + 1)
    for i in range(1, L + 1):
        fact[i] = fact[i - 1] * D(i)

    va_Sig = v_pow_taylor(Sig, L)
    v_half_delta = v_pow_taylor(delta / D(2), L)
    two_neg_del = D(2) ** (-delta)
    s_ell = D(-1) ** ell

    # Collect vector Y_ell(x_i) of length 5*n_comp for each node x_i.
    # Put pprod = prod(1 + |p|) into DampedRational.constant AND divide P(x) by pprod * max(6, ell)^L:
    # then both P(x) and chi(x)*P(x) stay O(10^5..10^6) across ALL spins ell = 0..5001!
    pprod = D(1)
    for p_val in neg_poles:
        pprod *= D(1) + abs(p_val)
    scale_ell = D(max(6, ell)) ** L
    inv_scale = D(1) / (pprod * scale_ell)

    N = 5 * n_comp
    vals_by_k = [[] for _ in range(N)]
    for x in nodes:
        Delta = Delta_min + x
        C2 = Delta * (Delta - D(3)) + D(ell * (ell + 1))
        ls, rp_c = solve_mix_radial(Delta, ell, delta, K)
        pm_c = [(D(-1) ** k) * rp_c[k] for k in range(len(rp_c))]
        t_pm = eval_diagonal_taylor(pm_c, Delta, rho0, dlog, rho_ratio, L)
        t_dd = eval_diagonal_taylor(ls, Delta, rho0, dlog, rho_ratio, L)
        g_pm = fill_transverse_casimir(t_pm, C2, D(0), -delta * delta / D(4), L)
        g_dd = fill_transverse_casimir(t_dd, C2, delta, delta * delta / D(4), L)
        g_rp = [[v * two_neg_del for v in row] for row in mul_2d_taylor(v_half_delta, g_dd, L)]

        pm_m, _ = crossing_vec_from_g(g_pm, va_Sig, odd_keys, even_keys, fact, L)
        rp_m, rp_p = crossing_vec_from_g(g_rp, va_Sig, odd_keys, even_keys, fact, L)

        denom = (x if has_zero else D(1)) * inv_scale
        for p in neg_poles:
            denom *= (x - p)

        # Eq 0: 0, Eq 1: 0, Eq 2: (-1)^ell * F_-(pm), Eq 3: F_-(rp), Eq 4: -F_+(rp)
        for j in range(n_comp):
            vals_by_k[0 * n_comp + j].append(D(0))
            vals_by_k[1 * n_comp + j].append(D(0))
            vals_by_k[2 * n_comp + j].append(s_ell * pm_m[j] * denom)
            vals_by_k[3 * n_comp + j].append(rp_m[j] * denom)
            vals_by_k[4 * n_comp + j].append(-rp_p[j] * denom)

    polys_1x1 = []
    for k in range(N):
        if k < 2 * n_comp:
            polys_1x1.append(["0"])
        else:
            cs = poly_from_newton(nodes, vals_by_k[k])
            polys_1x1.append([_fmt(c) for c in cs])

    return ell, neg_poles_str, _fmt(pprod), [[polys_1x1]]


def _worker_odd_spin_tagged(args):
    tag_idx, inner = args
    ell, neg_poles_str, pprod_str, poly_mat = _worker_odd_spin(inner)
    return tag_idx, ell, neg_poles_str, pprod_str, poly_mat


def _worker_iso_point(args):
    idx, ds_str, de_str, L, K = args
    ds, de = D(ds_str), D(de_str)
    rho0, dlog, rho_ratio = precompute_rho_taylor(L)
    base = D(4) * rho0
    odd_keys, even_keys = deriv_basis_keys(L)
    fact = [D(1)] * (L + 1)
    for i in range(1, L + 1):
        fact[i] = fact[i - 1] * D(i)
    vecs = _build_iso_vecs(ds, de, L, K, rho0, dlog, rho_ratio, base, odd_keys, even_keys, fact)
    return idx, vecs


def get_or_build_eq_cache(even_spins, L, K, pole_order, cache_path: Path, workers: int):
    """Build or load delta=0 equal-external 2D Taylor tables, reusing cached spins."""
    data = {}
    if cache_path.exists():
        with open(cache_path, "rb") as f:
            cached = pickle.load(f)
        if (
            cached.get("L") == L
            and cached.get("K") == K
            and cached.get("pole_order") == pole_order
        ):
            data = dict(cached.get("data", {}))
            if all(ell in data for ell in even_spins):
                print(f"[cache] Loaded delta=0 even-spin tables from {cache_path} ({len(even_spins)} spins)")
                return data

    missing = [ell for ell in even_spins if ell not in data]
    print(
        f"[build] Computing {len(missing)} missing delta=0 even-spin tables "
        f"(reusing {len(even_spins) - len(missing)} cached; L={L}, K={K}, poles={pole_order}, workers={workers})..."
    )
    t0 = time.time()
    rho0, _, _ = precompute_rho_taylor(L)
    base = D(4) * rho0
    alpha_lag = -base.ln()

    tasks = []
    meta = {}
    for ell in missing:
        Delta_min = D(3) if ell == 0 else D(ell + 1)
        has_zero, neg_poles = poles_3d(ell, Delta_min, is_odd_sector=False, pole_order=pole_order)
        assert not has_zero, f"unexpected zero pole in even sector ell={ell}"
        deg = len(neg_poles) + L
        nodes = laguerre_nodes(deg + 1, D(2) * alpha_lag)
        nodes_str = [str(x) for x in nodes]
        neg_poles_str = [str(p) for p in neg_poles]
        meta[ell] = (str(Delta_min), nodes_str, neg_poles_str)
        tasks.append((ell, str(Delta_min), L, K, pole_order, nodes_str, neg_poles_str))

    with mp.Pool(processes=workers, initializer=_init_worker, initargs=(PREC_DIGITS,)) as pool:
        for ell, g_tables in pool.imap_unordered(_worker_eq_spin, tasks):
            Delta_min_str, nodes_str, neg_poles_str = meta[ell]
            data[ell] = {
                "Delta_min": Delta_min_str,
                "nodes": nodes_str,
                "neg_poles": neg_poles_str,
                "g_tables": g_tables,
            }

    cache_path.parent.mkdir(parents=True, exist_ok=True)
    with open(cache_path, "wb") as f:
        pickle.dump(
            {"L": L, "K": K, "pole_order": pole_order, "spins": sorted(data.keys()), "data": data},
            f,
        )
    print(f"[build] Built & cached delta=0 even-spin tables in {time.time() - t0:.1f}s")
    return data


def _build_iso_vecs(ds: Decimal, de: Decimal, L: int, K: int, rho0, dlog, rho_ratio, base, odd_keys, even_keys, fact):
    """Build linear coefficient vectors (iso_00, iso_11, iso_01) of M_iso(ds, de)."""
    n_comp = len(odd_keys)
    Sig = (ds + de) / D(2)
    delta = de - ds
    va_ds = v_pow_taylor(ds, L)
    va_de = v_pow_taylor(de, L)
    va_Sig = v_pow_taylor(Sig, L)
    v_half_delta = v_pow_taylor(delta / D(2), L)
    two_neg_del = D(2) ** (-delta)

    ls_e = solve_eq_radial(de, 0, K)
    g_e = fill_transverse_casimir(
        eval_diagonal_taylor(ls_e, de, rho0, dlog, rho_ratio, L),
        de * (de - D(3)),
        D(0),
        D(0),
        L,
    )
    e00, _ = crossing_vec_from_g(g_e, va_ds, odd_keys, even_keys, fact, L)
    e11, _ = crossing_vec_from_g(g_e, va_de, odd_keys, even_keys, fact, L)
    e3, e4 = crossing_vec_from_g(g_e, va_Sig, odd_keys, even_keys, fact, L)

    ls_s, rp_s = solve_mix_radial(ds, 0, delta, K)
    pm_s = [(D(-1) ** k) * rp_s[k] for k in range(len(rp_s))]
    C_s = ds * (ds - D(3))
    g_s_pm = fill_transverse_casimir(
        eval_diagonal_taylor(pm_s, ds, rho0, dlog, rho_ratio, L),
        C_s,
        D(0),
        -delta * delta / D(4),
        L,
    )
    g_s_dd = fill_transverse_casimir(
        eval_diagonal_taylor(ls_s, ds, rho0, dlog, rho_ratio, L),
        C_s,
        delta,
        delta * delta / D(4),
        L,
    )
    g_s_rp = [[v * two_neg_del for v in row] for row in mul_2d_taylor(v_half_delta, g_s_dd, L)]
    s2, _ = crossing_vec_from_g(g_s_pm, va_Sig, odd_keys, even_keys, fact, L)
    s3, s4 = crossing_vec_from_g(g_s_rp, va_Sig, odd_keys, even_keys, fact, L)
    rel_scale = base ** (ds - de)

    iso_00 = e00 + [D(0)] * n_comp + [rel_scale * v for v in s2] + [rel_scale * v for v in s3] + [-rel_scale * v for v in s4]
    iso_11 = [D(0)] * n_comp + e11 + [D(0)] * (3 * n_comp)
    iso_01 = [D(0)] * (3 * n_comp) + [D("0.5") * v for v in e3] + [D("0.5") * v for v in e4]
    return iso_00, iso_11, iso_01


def build_cone_wpoly_basis(ds: Decimal, de: Decimal, L: int):
    """Exact bivariate weighted-degree-L polynomial basis matching Bootstrap3DMixedHighLambdaCore.

    Returns (m11_wp, m12_wp, m22_wp, op_wp, om_wp), each a list of N=5*n_comp dicts
    mapping (i, j) -> Decimal coefficient of C^i * p^j (2*i + j <= L).
    """
    odd_keys, even_keys = deriv_basis_keys(L)
    n_comp = len(odd_keys)
    N = 5 * n_comp
    Sig = (ds + de) / D(2)
    delta = de - ds

    sq2 = D(2).sqrt()
    rad_log = [D(2) * sq2, -D(2) * sq2]
    for n in range(L - 1):
        rad_log.append(-rad_log[n + 1] + D(4 * (n + 1) ** 2 + 2 * (n + 1)) * rad_log[n])

    derivs = [{(0, 0): D(1)}]
    for n in range(L):
        cur = {}
        for j in range(n + 1):
            c = D(math.comb(n, j)) * rad_log[j]
            for (ci, pj), v in derivs[n - j].items():
                cur[(ci, pj + 1)] = cur.get((ci, pj + 1), D(0)) + c * v
        derivs.append(cur)
    rad = [{k: v / D(math.factorial(n)) for k, v in derivs[n].items()} for n in range(L + 1)]

    def p_add(a, b, s=D(1)):
        if s == 0 or not b:
            return dict(a)
        r = dict(a)
        for k, v in b.items():
            nv = r.get(k, D(0)) + s * v
            if nv:
                r[k] = nv
            elif k in r:
                del r[k]
        return r

    def p_scale(a, s):
        if s == 0 or not a:
            return {}
        return {k: v * s for k, v in a.items()}

    def p_shiftC(a):
        return {(i + 1, j): v for (i, j), v in a.items()}

    def sh_lk(row, m, d, k):
        return row[m - d + k] if (d <= m and m - d + k < len(row)) else {}

    def sh_d1(row, m, d):
        return p_scale(row[m - d + 1], D(m - d + 1)) if (d <= m and m - d + 1 < len(row)) else {}

    def sh_d2(row, m, d):
        return p_scale(row[m - d + 2], D((m - d + 2) * (m - d + 1))) if (d <= m and m - d + 2 < len(row)) else {}

    def cas_rhs(s_val, p_val, q1, row1, row2, m):
        sp1 = s_val + D(1)
        yy1 = D(2 * q1 * (2 * q1 - 1))
        twoq1 = D(2 * q1)
        twoq2 = D(2 * (q1 - 1))
        res = {}
        res = p_add(res, sh_d2(row1, m, 0), D("0.25"))
        res = p_add(res, sh_d2(row1, m, 1), D("0.5"))
        res = p_add(res, sh_d2(row1, m, 2), D(-1))
        res = p_add(res, sh_d2(row1, m, 3), D(-2))
        res = p_add(res, sh_d2(row2, m, 0), D(-1))
        res = p_add(res, sh_d2(row2, m, 1), D(-6))
        res = p_add(res, sh_lk(row1, m, 0, 0), -yy1)
        res = p_add(res, sh_lk(row1, m, 1, 0), -D(6) * yy1)
        res = p_add(res, sh_d1(row1, m, 0), twoq1)
        res = p_add(res, sh_d1(row1, m, 1), -D(4) * twoq1)
        res = p_add(res, sh_d1(row1, m, 2), -D(12) * twoq1)
        res = p_add(res, sh_lk(row1, m, 0, 0), -D(4) * twoq1 * sp1 - twoq1)
        res = p_add(res, sh_lk(row1, m, 1, 0), -D(8) * twoq1 * sp1 + D(2) * twoq1)
        if m + 1 < len(row2):
            res = p_add(res, row2[m + 1], (-D(4) * twoq2 - D(4) * sp1 + D(2)) * D(m + 1))
        u2c = -D(4) * sp1 - D(2)
        res = p_add(res, sh_d1(row1, m, 0), u2c * D("0.25"))
        res = p_add(res, sh_d1(row1, m, 1), u2c)
        res = p_add(res, sh_d1(row1, m, 2), u2c)
        r10 = sh_lk(row1, m, 0, 0)
        res = p_add(res, r10, -D(4) * p_val)
        res = p_add(res, p_shiftC(r10), D(-2))
        res = p_add(res, sh_lk(row1, m, 1, 0), -D(8) * p_val)
        return res

    def cas_table(s_val, p_val, diag):
        rows = [diag]
        for q1 in range(L // 2):
            M = L - 2 * (q1 + 1)
            row1 = rows[q1]
            row2 = rows[q1 - 1] if q1 > 0 else []
            inv_piv = -D(1) / D((q1 + 1) ** 2)
            c_row = []
            for m in range(M + 1):
                v = p_scale(cas_rhs(s_val, p_val, q1, row1, row2, m), inv_piv)
                if m >= 1:
                    v = p_add(v, c_row[m - 1], D(-2))
                if m >= 2:
                    v = p_add(v, c_row[m - 2], D(4))
                if m >= 3:
                    v = p_add(v, c_row[m - 3], D(8))
                c_row.append(v)
            rows.append(c_row)
        return rows

    va_ds = v_pow_taylor(ds, L)
    va_de = v_pow_taylor(de, L)
    va_Sig = v_pow_taylor(Sig, L)
    v_half = v_pow_taylor(delta / D(2), L)
    v_neg = v_pow_taylor(-delta / D(2), L)[0]

    eq_t = cas_table(D(0), D(0), rad)
    pm_t = cas_table(D(0), -(delta * delta) / D(4), rad)
    stripped = []
    for m in range(L + 1):
        cur = {}
        for j in range(m + 1):
            cur = p_add(cur, rad[m - j], v_neg[j])
        stripped.append(cur)
    dd_t = cas_table(delta, (delta * delta) / D(4), stripped)
    rp_t = []
    for n in range(L // 2 + 1):
        row = []
        for m in range(L - 2 * n + 1):
            cur = {}
            for n1 in range(n + 1):
                for m1 in range(m + 1):
                    cur = p_add(cur, dd_t[n - n1][m - m1], v_half[n1][m1])
            row.append(cur)
        rp_t.append(row)

    fact = [D(math.factorial(k)) for k in range(L + 1)]

    def cross_wp(va, G, n, m):
        cur = {}
        for n1 in range(n + 1):
            for m1 in range(m + 1):
                cur = p_add(cur, G[n - n1][m - m1], va[n1][m1])
        return p_scale(cur, fact[m] * fact[2 * n])

    m11_wp = [{} for _ in range(N)]
    m22_wp = [{} for _ in range(N)]
    m12_wp = [{} for _ in range(N)]
    op_wp = [{} for _ in range(N)]
    om_wp = [{} for _ in range(N)]

    for j, (m, y) in enumerate(odd_keys):
        n = y // 2
        m11_wp[0 * n_comp + j] = cross_wp(va_ds, eq_t, n, m)
        m22_wp[1 * n_comp + j] = cross_wp(va_de, eq_t, n, m)
        c3_eq = cross_wp(va_Sig, eq_t, n, m)
        m12_wp[3 * n_comp + j] = p_scale(c3_eq, D("0.5"))
        c2_pm = cross_wp(va_Sig, pm_t, n, m)
        c3_rp = cross_wp(va_Sig, rp_t, n, m)
        op_wp[2 * n_comp + j] = c2_pm
        om_wp[2 * n_comp + j] = p_scale(c2_pm, D(-1))
        op_wp[3 * n_comp + j] = c3_rp
        om_wp[3 * n_comp + j] = c3_rp

    for j, (m, y) in enumerate(even_keys):
        n = y // 2
        c4_eq = cross_wp(va_Sig, eq_t, n, m)
        m12_wp[4 * n_comp + j] = p_scale(c4_eq, D("0.5"))
        c4_rp = p_scale(cross_wp(va_Sig, rp_t, n, m), D(-1))
        op_wp[4 * n_comp + j] = c4_rp
        om_wp[4 * n_comp + j] = c4_rp

    return m11_wp, m12_wp, m22_wp, op_wp, om_wp


def _poly_mul_1d(a, b):
    out = [D(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def build_physical_cone_pmp_blocks(
    ds: Decimal,
    de: Decimal,
    L: int,
    base_str: str,
    cone_p0: int,
    cone_wmin: Decimal,
    cert_mode: bool,
):
    """Build exact physical-cone PMP blocks enforcing positivity on w = C/(2p^2) in [wmin, 1].

    1. Top-degree p^L blocks (degree dC = L//2, Möbius w(u) = (wmin + u)/(1 + u), u in [0, inf)):
       - 2x2 even matrix top_even(w) >= 0 on [wmin, 1]
       - 1x1 odd+ and odd- polynomials top_odd+/-(w) >= 0 on [wmin, 1]
    2. Finite-p ray blocks (degree L, p = p0*(1 + t), t in [0, inf), 5 rays w in [wmin, 1]):
       - 5 even 2x2 blocks + 10 odd+/- 1x1 blocks when cone_p0 > 0.
    """
    m11_wp, m12_wp, m22_wp, op_wp, om_wp = build_cone_wpoly_basis(ds, de, L)
    N = len(m11_wp)
    dC = L // 2
    scale_top = D(math.factorial(L))
    inv_top = D(1) / scale_top
    prefactor = {"base": base_str, "constant": "1", "poles": []}

    # Precompute Möbius basis B_i(u) = 2^i * (wmin + u)^i * (1 + u)^(dC - i) for i = 0..dC
    mob_basis = []
    for i in range(dC + 1):
        poly = [D(2) ** i]
        for _ in range(i):
            poly = _poly_mul_1d(poly, [cone_wmin, D(1)])
        for _ in range(dC - i):
            poly = _poly_mul_1d(poly, [D(1), D(1)])
        mob_basis.append(poly)

    def wp_to_top_polys(wp_list):
        out = []
        for k in range(N):
            d_k = wp_list[k]
            if not d_k:
                out.append(["0"])
                continue
            cs = [D(0)] * (dC + 1)
            has_nz = False
            for i in range(dC + 1):
                c = d_k.get((i, L - 2 * i))
                if c:
                    has_nz = True
                    c_sc = c * inv_top
                    for r, b_r in enumerate(mob_basis[i]):
                        cs[r] += c_sc * b_r
            out.append([_fmt(c) for c in cs] if has_nz else ["0"])
        if cert_mode:
            out.append(["0"])
        return out

    blocks = []
    # Top-degree 2x2 even + 1x1 odd+ and odd-
    t11 = wp_to_top_polys(m11_wp)
    t12 = wp_to_top_polys(m12_wp)
    t22 = wp_to_top_polys(m22_wp)
    blocks.append({"DampedRational": prefactor, "polynomials": [[t11, t12], [t12, t22]]})
    blocks.append({"DampedRational": prefactor, "polynomials": [[wp_to_top_polys(op_wp)]]})
    blocks.append({"DampedRational": prefactor, "polynomials": [[wp_to_top_polys(om_wp)]]})

    if cone_p0 > 0:
        p0 = D(cone_p0)
        inv_ray = D(1) / ((p0 ** L) * scale_top)
        p0_pows = [D(1)] * (L + 1)
        for deg in range(1, L + 1):
            p0_pows[deg] = p0_pows[deg - 1] * p0
        binom = [[D(math.comb(deg, r)) for r in range(deg + 1)] for deg in range(L + 1)]
        w_rays = [cone_wmin, D("0.25"), D("0.5"), D("0.75"), D(1)]

        def wp_to_ray_polys(wp_list, w_val):
            two_w = D(2) * w_val
            tw_pows = [D(1)] * (dC + 1)
            for i in range(1, dC + 1):
                tw_pows[i] = tw_pows[i - 1] * two_w
            out = []
            for k in range(N):
                d_k = wp_list[k]
                if not d_k:
                    out.append(["0"])
                    continue
                cs = [D(0)] * (L + 1)
                for (i, j), v in d_k.items():
                    deg = 2 * i + j
                    mult = v * tw_pows[i] * p0_pows[deg] * inv_ray
                    for r in range(deg + 1):
                        cs[r] += mult * binom[deg][r]
                out.append([_fmt(c) for c in cs])
            if cert_mode:
                out.append(["0"])
            return out

        for w_val in w_rays:
            r11 = wp_to_ray_polys(m11_wp, w_val)
            r12 = wp_to_ray_polys(m12_wp, w_val)
            r22 = wp_to_ray_polys(m22_wp, w_val)
            blocks.append({"DampedRational": prefactor, "polynomials": [[r11, r12], [r12, r22]]})
            blocks.append({"DampedRational": prefactor, "polynomials": [[wp_to_ray_polys(op_wp, w_val)]]})
            blocks.append({"DampedRational": prefactor, "polynomials": [[wp_to_ray_polys(om_wp, w_val)]]})

    return blocks


def build_pmp_json(
    ds_str: str,
    de_str: str,
    L: int,
    K: int,
    pole_order: int,
    even_spins,
    odd_spins,
    eq_cache,
    workers: int,
    out_pmp_path: Path,
    cert_mode: bool = False,
    cone_p0: int = None,
    iso_box=None,
):
    """Build complete SDPB 3.1.0 pmp.json for 3D Ising mixed correlator at (ds, de).

    When cert_mode=True, introduces an auxiliary norm bound variable R (N+1 variables total),
    minimizes R subject to alpha . V_id = 1, |w_k * alpha_k| <= R, adds multi-corner isolated
    M_iso matrices (for macroscopic 2D rectangle margins), and adds exact physical-cone
    polynomial blocks (w in [-1/64, 1], p >= cone_p0) so every returned functional certifies
    directly inside Lean 4 (`Bootstrap3DBlockPolyReflect`).
    """
    t0 = time.time()
    ds, de = D(ds_str), D(de_str)
    Sig = (ds + de) / D(2)
    rho0, dlog, rho_ratio = precompute_rho_taylor(L)
    base = D(4) * rho0
    base_str = _fmt(base)
    alpha_lag = -base.ln()

    if cone_p0 is None:
        cone_p0 = 60 if cert_mode else 0
    if iso_box is None:
        iso_box = (D("0.00005"), D("0.0005")) if cert_mode else (D(0), D(0))
    iso_hs, iso_he = D(iso_box[0]), D(iso_box[1])

    odd_keys, even_keys = deriv_basis_keys(L)
    n_comp = len(odd_keys)
    assert len(even_keys) == n_comp
    N = 5 * n_comp

    fact = [D(1)] * (L + 1)
    for i in range(1, L + 1):
        fact[i] = fact[i - 1] * D(i)

    va_ds = v_pow_taylor(ds, L)
    va_de = v_pow_taylor(de, L)
    va_Sig = v_pow_taylor(Sig, L)

    # 1. Identity vector (normalization)
    g_id = [[D(0)] * (L - 2 * n + 1) for n in range(L // 2 + 1)]
    g_id[0][0] = D(1)
    id_0, _ = crossing_vec_from_g(g_id, va_ds, odd_keys, even_keys, fact, L)
    id_1, _ = crossing_vec_from_g(g_id, va_de, odd_keys, even_keys, fact, L)
    id_3, id_4 = crossing_vec_from_g(g_id, va_Sig, odd_keys, even_keys, fact, L)
    v_id = id_0 + id_1 + [D(0)] * n_comp + id_3 + id_4

    pmp_blocks = []

    # 2. Isolated (sigma, eps) 2x2 constant matrix (center + optional 4 rectangle corners)
    iso_00, iso_11, iso_01 = _build_iso_vecs(
        ds, de, L, K, rho0, dlog, rho_ratio, base, odd_keys, even_keys, fact
    )
    iso_pts = [(iso_00, iso_11, iso_01)]
    if cert_mode and (iso_hs > 0 or iso_he > 0):
        corner_coords = []
        for s_sgn in (-1, 1):
            for e_sgn in (-1, 1):
                c_pt = (ds + D(s_sgn) * iso_hs, de + D(e_sgn) * iso_he)
                if c_pt not in corner_coords:
                    corner_coords.append(c_pt)
        for ds_c, de_c in corner_coords:
            iso_pts.append(
                _build_iso_vecs(ds_c, de_c, L, K, rho0, dlog, rho_ratio, base, odd_keys, even_keys, fact)
            )
    for c00, c11, c01 in iso_pts:
        p00_c = [[_fmt(v)] for v in c00] + ([["0"]] if cert_mode else [])
        p11_c = [[_fmt(v)] for v in c11] + ([["0"]] if cert_mode else [])
        p01_c = [[_fmt(v)] for v in c01] + ([["0"]] if cert_mode else [])
        pmp_blocks.append({"polynomials": [[p00_c, p01_c], [p01_c, p11_c]]})

    # 3. Z2-even continuum 2x2 blocks from cached delta=0 tables
    for ell in even_spins:
        entry = eq_cache[ell]
        nodes = [D(s) for s in entry["nodes"]]
        neg_poles_str = entry["neg_poles"]
        g_tables = entry["g_tables"]

        pprod = D(1)
        for ps in neg_poles_str:
            pprod *= D(1) + abs(D(ps))
        scale_ell = D(max(6, ell)) ** L
        inv_scale = D(1) / (pprod * scale_ell)

        v00 = [[] for _ in range(N)]
        v11 = [[] for _ in range(N)]
        v01 = [[] for _ in range(N)]
        for g_scaled in g_tables:
            c0, _ = crossing_vec_from_g(g_scaled, va_ds, odd_keys, even_keys, fact, L)
            c1, _ = crossing_vec_from_g(g_scaled, va_de, odd_keys, even_keys, fact, L)
            c3, c4 = crossing_vec_from_g(g_scaled, va_Sig, odd_keys, even_keys, fact, L)
            for j in range(n_comp):
                v00[0 * n_comp + j].append(c0[j] * inv_scale)
                v11[1 * n_comp + j].append(c1[j] * inv_scale)
                v01[3 * n_comp + j].append(D("0.5") * c3[j] * inv_scale)
                v01[4 * n_comp + j].append(D("0.5") * c4[j] * inv_scale)

        p00, p11, p01 = [], [], []
        for k in range(N):
            p00.append([_fmt(c) for c in poly_from_newton(nodes, v00[k])] if v00[k] else ["0"])
            p11.append([_fmt(c) for c in poly_from_newton(nodes, v11[k])] if v11[k] else ["0"])
            p01.append([_fmt(c) for c in poly_from_newton(nodes, v01[k])] if v01[k] else ["0"])
        if cert_mode:
            p00.append(["0"])
            p11.append(["0"])
            p01.append(["0"])

        pmp_blocks.append(
            {
                "DampedRational": {
                    "base": base_str,
                    "constant": _fmt(pprod),
                    "poles": [_fmt(D(p)) for p in neg_poles_str],
                },
                "polynomials": [[p00, p01], [p01, p11]],
            }
        )

    # 4. Z2-odd continuum 1x1 blocks in parallel across workers
    odd_tasks = []
    for ell in odd_spins:
        Delta_min = D(3) if ell == 0 else D(ell + 1)
        has_zero, neg_poles = poles_3d(ell, Delta_min, is_odd_sector=True, pole_order=pole_order)
        deg = len(neg_poles) + (1 if has_zero else 0) + L
        nodes = laguerre_nodes(deg + 1, D(2) * alpha_lag)
        odd_tasks.append(
            (
                ell,
                str(Delta_min),
                ds_str,
                de_str,
                L,
                K,
                pole_order,
                [str(x) for x in nodes],
                [str(p) for p in neg_poles],
                has_zero,
            )
        )

    odd_results = {}
    with mp.Pool(processes=workers, initializer=_init_worker, initargs=(PREC_DIGITS,)) as pool:
        for ell, neg_poles_str, pprod_str, poly_mat in pool.imap_unordered(_worker_odd_spin, odd_tasks):
            odd_results[ell] = (neg_poles_str, pprod_str, poly_mat)

    for ell in odd_spins:
        neg_poles_str, pprod_str, poly_mat = odd_results[ell]
        if cert_mode:
            poly_mat = [[poly_mat[0][0] + [["0"]]]]
        pmp_blocks.append(
            {
                "DampedRational": {
                    "base": base_str,
                    "constant": pprod_str,
                    "poles": [_fmt(D(p)) for p in neg_poles_str],
                },
                "polynomials": poly_mat,
            }
        )

    # 4b. In cert_mode, append exact physical-cone PMP blocks (w in [-1/64, 1], p >= cone_p0)
    if cert_mode:
        cone_blocks = build_physical_cone_pmp_blocks(
            ds, de, L, base_str, cone_p0, D(-1) / D(64), cert_mode=True
        )
        pmp_blocks.extend(cone_blocks)

    # 5. In cert_mode, add 2*N degree-0 norm-box blocks R +/- w_k * alpha_k >= 0
    if cert_mode:
        for k in range(N):
            w_k = max(abs(v_id[k]), abs(iso_00[k]), abs(iso_11[k]), abs(iso_01[k]), D(1))
            wk_s = _fmt(w_k)
            nwk_s = _fmt(-w_k)
            row_pos = [["0"]] * (N + 1)
            row_pos[k] = [wk_s]
            row_pos[N] = ["1"]
            row_neg = [["0"]] * (N + 1)
            row_neg[k] = [nwk_s]
            row_neg[N] = ["1"]
            pmp_blocks.append({"polynomials": [[row_pos]]})
            pmp_blocks.append({"polynomials": [[row_neg]]})
        objective = ["0"] * N + ["-1"]
        normalization = [_fmt(v) for v in v_id] + ["0"]
    else:
        objective = ["0"] * N
        normalization = [_fmt(v) for v in v_id]

    pmp = {
        "objective": objective,
        "normalization": normalization,
        "PositiveMatrixWithPrefactorArray": pmp_blocks,
    }
    out_pmp_path.parent.mkdir(parents=True, exist_ok=True)
    with open(out_pmp_path, "w") as f:
        json.dump(pmp, f)
    print(
        f"[pmp] Wrote {out_pmp_path} (N={len(objective)}, blocks={len(pmp_blocks)}, "
        f"cert_mode={cert_mode}, cone_p0={cone_p0}, iso_box=({iso_hs},{iso_he})) in {time.time() - t0:.1f}s"
    )
    return pmp


def build_single_cone_pmp_blocks(
    ds: Decimal,
    L: int,
    base_str: str,
    cone_p0: int,
    cone_wmin: Decimal,
    cert_mode: bool,
):
    """Build exact single-correlator (m11 only) physical-cone PMP blocks on w in [wmin, 1]."""
    m11_wp_full, _, _, _, _ = build_cone_wpoly_basis(ds, D("1.4"), L)
    odd_keys, _ = deriv_basis_keys(L)
    n_comp = len(odd_keys)
    m11_wp = m11_wp_full[:n_comp]
    dC = L // 2
    scale_top = D(math.factorial(L))
    inv_top = D(1) / scale_top
    prefactor = {"base": base_str, "constant": "1", "poles": []}

    mob_basis = []
    for i in range(dC + 1):
        poly = [D(2) ** i]
        for _ in range(i):
            poly = _poly_mul_1d(poly, [cone_wmin, D(1)])
        for _ in range(dC - i):
            poly = _poly_mul_1d(poly, [D(1), D(1)])
        mob_basis.append(poly)

    def wp_to_top_polys(wp_list):
        out = []
        for k in range(n_comp):
            d_k = wp_list[k]
            if not d_k:
                out.append(["0"])
                continue
            cs = [D(0)] * (dC + 1)
            has_nz = False
            for i in range(dC + 1):
                c = d_k.get((i, L - 2 * i))
                if c:
                    has_nz = True
                    c_sc = c * inv_top
                    for r, b_r in enumerate(mob_basis[i]):
                        cs[r] += c_sc * b_r
            out.append([_fmt(c) for c in cs] if has_nz else ["0"])
        if cert_mode:
            out.append(["0"])
        return out

    blocks = [{"DampedRational": prefactor, "polynomials": [[wp_to_top_polys(m11_wp)]]}]

    if cone_p0 > 0:
        p0 = D(cone_p0)
        inv_ray = D(1) / ((p0 ** L) * scale_top)
        p0_pows = [D(1)] * (L + 1)
        for deg in range(1, L + 1):
            p0_pows[deg] = p0_pows[deg - 1] * p0
        binom = [[D(math.comb(deg, r)) for r in range(deg + 1)] for deg in range(L + 1)]
        w_rays = [cone_wmin, D("0.25"), D("0.5"), D("0.75"), D(1)]

        for w_val in w_rays:
            two_w = D(2) * w_val
            tw_pows = [D(1)] * (dC + 1)
            for i in range(1, dC + 1):
                tw_pows[i] = tw_pows[i - 1] * two_w
            out = []
            for k in range(n_comp):
                d_k = m11_wp[k]
                if not d_k:
                    out.append(["0"])
                    continue
                cs = [D(0)] * (L + 1)
                for (i, j), v in d_k.items():
                    deg = 2 * i + j
                    mult = v * tw_pows[i] * p0_pows[deg] * inv_ray
                    for r in range(deg + 1):
                        cs[r] += mult * binom[deg][r]
                out.append([_fmt(c) for c in cs])
            if cert_mode:
                out.append(["0"])
            blocks.append({"DampedRational": prefactor, "polynomials": [[out]]})

    return blocks


def build_single_strip_pmp_json(
    s_lo_str: str,
    s_hi_str: str,
    e_cut_str: str,
    L: int,
    K: int,
    pole_order: int,
    even_spins,
    eq_cache,
    out_pmp_path: Path,
    cert_mode: bool = True,
    cone_p0: int = None,
):
    """Build 1-correlator (<ssss> only) SDPB pmp.json excluding vertical strip [s_lo, s_hi] x [e_cut, inf)."""
    t0 = time.time()
    s_lo, s_hi, e_cut = D(s_lo_str), D(s_hi_str), D(e_cut_str)
    assert s_lo <= s_hi and e_cut > D("0.5"), "Need s_lo <= s_hi and e_cut > 0.5"
    s_mid = (s_lo + s_hi) / D(2)
    rho0, dlog, rho_ratio = precompute_rho_taylor(L)
    base = D(4) * rho0
    base_str = _fmt(base)
    alpha_lag = -base.ln()
    if cone_p0 is None:
        cone_p0 = 60 if cert_mode else 0

    odd_keys, even_keys = deriv_basis_keys(L)
    n_comp = len(odd_keys)
    fact = [D(1)] * (L + 1)
    for i in range(1, L + 1):
        fact[i] = fact[i - 1] * D(i)

    g_id = [[D(0)] * (L - 2 * n + 1) for n in range(L // 2 + 1)]
    g_id[0][0] = D(1)

    def v_id_single(ds_val):
        c0, _ = crossing_vec_from_g(g_id, v_pow_taylor(ds_val, L), odd_keys, even_keys, fact, L)
        return c0

    v_id_mid = v_id_single(s_mid)
    pmp_blocks = []

    if s_lo == s_hi:
        s_pts = [s_lo]
    elif s_hi - s_lo > D("0.002"):
        s_pts = [s_lo, s_mid, s_hi]
    else:
        s_pts = [s_lo, s_hi]

    # Identity lower bounds alpha . (V_id(s_pt) - 0.25 * V_id(s_mid)) >= 0
    for s_pt in s_pts:
        if s_pt == s_mid:
            continue
        vid_pt = v_id_single(s_pt)
        diff_vec = [vid_pt[k] - D("0.25") * v_id_mid[k] for k in range(n_comp)]
        row = [[_fmt(v)] for v in diff_vec] + ([["0"]] if cert_mode else [])
        pmp_blocks.append({"polynomials": [[row]]})

    va_by_s = [v_pow_taylor(s_pt, L) for s_pt in s_pts]

    # Scalar ell=0 starting at Delta_min = e_cut (covers both isolated eps >= e_cut and scalar continuum >= 3!)
    has_zero, neg_poles_0 = poles_3d(0, e_cut, is_odd_sector=False, pole_order=pole_order)
    assert not has_zero, f"Unexpected zero pole at ell=0, e_cut={e_cut}"
    deg0 = len(neg_poles_0) + L
    nodes0 = laguerre_nodes(deg0 + 1, D(2) * alpha_lag)
    _, g_tables_0 = _worker_eq_spin(
        (0, str(e_cut), L, K, pole_order, [str(x) for x in nodes0], [str(p) for p in neg_poles_0])
    )
    neg_poles_0_str = [str(p) for p in neg_poles_0]

    def _append_even_1x1(ell, nodes, neg_poles_str, g_tables):
        pprod = D(1)
        for ps in neg_poles_str:
            pprod *= D(1) + abs(D(ps))
        scale_ell = D(max(6, ell)) ** L
        inv_scale = D(1) / (pprod * scale_ell)
        pref = {
            "base": base_str,
            "constant": _fmt(pprod),
            "poles": [_fmt(D(p)) for p in neg_poles_str],
        }
        for va_ds in va_by_s:
            v00 = [[] for _ in range(n_comp)]
            for g_scaled in g_tables:
                c0, _ = crossing_vec_from_g(g_scaled, va_ds, odd_keys, even_keys, fact, L)
                for j in range(n_comp):
                    v00[j].append(c0[j] * inv_scale)
            p00 = [[_fmt(c) for c in poly_from_newton(nodes, v00[k])] for k in range(n_comp)]
            if cert_mode:
                p00.append(["0"])
            pmp_blocks.append({"DampedRational": pref, "polynomials": [[p00]]})

    _append_even_1x1(0, nodes0, neg_poles_0_str, g_tables_0)

    # Spinning even blocks ell >= 2 from eq_cache
    for ell in even_spins:
        if ell == 0:
            continue
        entry = eq_cache[ell]
        nodes = [D(s) for s in entry["nodes"]]
        _append_even_1x1(ell, nodes, entry["neg_poles"], entry["g_tables"])

    # Physical cone (m11 only) at endpoints
    if cert_mode:
        cone_s_pts = [s_lo] if s_lo == s_hi else [s_lo, s_hi]
        for s_pt in cone_s_pts:
            pmp_blocks.extend(
                build_single_cone_pmp_blocks(s_pt, L, base_str, cone_p0, D(-1) / D(64), cert_mode=True)
            )
        for k in range(n_comp):
            w_k = max(abs(v_id_mid[k]), D(1))
            wk_s = _fmt(w_k)
            nwk_s = _fmt(-w_k)
            row_pos = [["0"]] * (n_comp + 1)
            row_pos[k] = [wk_s]
            row_pos[n_comp] = ["1"]
            row_neg = [["0"]] * (n_comp + 1)
            row_neg[k] = [nwk_s]
            row_neg[n_comp] = ["1"]
            pmp_blocks.append({"polynomials": [[row_pos]]})
            pmp_blocks.append({"polynomials": [[row_neg]]})
        objective = ["0"] * n_comp + ["-1"]
        normalization = [_fmt(v) for v in v_id_mid] + ["0"]
    else:
        objective = ["0"] * n_comp
        normalization = [_fmt(v) for v in v_id_mid]

    pmp = {
        "objective": objective,
        "normalization": normalization,
        "PositiveMatrixWithPrefactorArray": pmp_blocks,
    }
    out_pmp_path.parent.mkdir(parents=True, exist_ok=True)
    with open(out_pmp_path, "w") as f:
        json.dump(pmp, f)
    print(
        f"[pmp-single] Wrote {out_pmp_path} (N={len(objective)}, blocks={len(pmp_blocks)}, "
        f"strip=[{s_lo_str},{s_hi_str}]x[{e_cut_str},inf), cone_p0={cone_p0}) in {time.time() - t0:.1f}s"
    )
    return pmp


def build_box_rect_pmp_json(
    s_lo_str: str,
    s_hi_str: str,
    e_lo_str: str,
    e_hi_str: str,
    L: int,
    K: int,
    pole_order: int,
    even_spins,
    odd_spins,
    eq_cache,
    workers: int,
    out_pmp_path: Path,
    cert_mode: bool = True,
    cone_p0: int = None,
    iso_grid: int = 3,
):
    """Build 5-correlator SDPB pmp.json directly certifying macroscopic box [s_lo, s_hi] x [e_lo, e_hi].

    Enforces V_id >= 0.25 at all 4 corners (with V_id(center) = 1), M_iso >= 0 on an iso_grid x iso_grid
    uniform grid across the box, and even + odd continuum + physical-cone positivity at all 4 corners.
    """
    t0 = time.time()
    s_lo, s_hi = D(s_lo_str), D(s_hi_str)
    e_lo, e_hi = D(e_lo_str), D(e_hi_str)
    assert s_lo <= s_hi and e_lo <= e_hi, "Need s_lo <= s_hi and e_lo <= e_hi"
    ds_c = (s_lo + s_hi) / D(2)
    de_c = (e_lo + e_hi) / D(2)

    rho0, dlog, rho_ratio = precompute_rho_taylor(L)
    base = D(4) * rho0
    base_str = _fmt(base)
    alpha_lag = -base.ln()
    if cone_p0 is None:
        cone_p0 = 60 if cert_mode else 0

    odd_keys, even_keys = deriv_basis_keys(L)
    n_comp = len(odd_keys)
    N = 5 * n_comp
    fact = [D(1)] * (L + 1)
    for i in range(1, L + 1):
        fact[i] = fact[i - 1] * D(i)

    g_id = [[D(0)] * (L - 2 * n + 1) for n in range(L // 2 + 1)]
    g_id[0][0] = D(1)

    def v_id_5(ds_val, de_val):
        Sig_v = (ds_val + de_val) / D(2)
        id0, _ = crossing_vec_from_g(g_id, v_pow_taylor(ds_val, L), odd_keys, even_keys, fact, L)
        id1, _ = crossing_vec_from_g(g_id, v_pow_taylor(de_val, L), odd_keys, even_keys, fact, L)
        id3, id4 = crossing_vec_from_g(g_id, v_pow_taylor(Sig_v, L), odd_keys, even_keys, fact, L)
        return id0 + id1 + [D(0)] * n_comp + id3 + id4

    v_id_center = v_id_5(ds_c, de_c)

    corners = []
    for sc in (s_lo, s_hi):
        for ec in (e_lo, e_hi):
            if (sc, ec) not in corners:
                corners.append((sc, ec))

    pmp_blocks = []

    # 1. Identity lower bounds at all 4 corners: alpha . (V_id(corner) - 0.25 * V_id(center)) >= 0
    for sc, ec in corners:
        vid_c = v_id_5(sc, ec)
        diff_v = [vid_c[k] - D("0.25") * v_id_center[k] for k in range(N)]
        row = [[_fmt(v)] for v in diff_v] + ([["0"]] if cert_mode else [])
        pmp_blocks.append({"polynomials": [[row]]})

    # 2. Isolated M_iso 2x2 blocks on iso_grid x iso_grid across the rectangle
    # (clamp strictly above free-scalar pole Delta = 1/2 where b_2 = 1/(2*Delta - 1) diverges)
    pole_floor = D("0.5005")
    s_grid = [s_lo] if (s_lo == s_hi or iso_grid <= 1) else [
        s_lo + (s_hi - s_lo) * D(i) / D(iso_grid - 1) for i in range(iso_grid)
    ]
    e_grid = [e_lo] if (e_lo == e_hi or iso_grid <= 1) else [
        e_lo + (e_hi - e_lo) * D(j) / D(iso_grid - 1) for j in range(iso_grid)
    ]
    s_grid = [max(v, pole_floor) for v in s_grid]
    e_grid = [max(v, pole_floor) for v in e_grid]
    iso_coords = [(max(ds_c, pole_floor), max(de_c, pole_floor))]
    for sg in s_grid:
        for eg in e_grid:
            if (sg, eg) not in iso_coords:
                iso_coords.append((sg, eg))

    iso_tasks = [(idx, str(sg), str(eg), L, K) for idx, (sg, eg) in enumerate(iso_coords)]
    iso_results = {}
    with mp.Pool(processes=workers, initializer=_init_worker, initargs=(PREC_DIGITS,)) as pool:
        for idx, vecs in pool.imap_unordered(_worker_iso_point, iso_tasks):
            iso_results[idx] = vecs

    iso_center_vecs = iso_results[0]
    for idx in range(len(iso_coords)):
        c00, c11, c01 = iso_results[idx]
        p00_c = [[_fmt(v)] for v in c00] + ([["0"]] if cert_mode else [])
        p11_c = [[_fmt(v)] for v in c11] + ([["0"]] if cert_mode else [])
        p01_c = [[_fmt(v)] for v in c01] + ([["0"]] if cert_mode else [])
        pmp_blocks.append({"polynomials": [[p00_c, p01_c], [p01_c, p11_c]]})

    # 3. Z2-even continuum 2x2 blocks at ALL corners from cached delta=0 tables
    corner_vas = [
        (v_pow_taylor(sc, L), v_pow_taylor(ec, L), v_pow_taylor((sc + ec) / D(2), L))
        for sc, ec in corners
    ]
    for ell in even_spins:
        entry = eq_cache[ell]
        nodes = [D(s) for s in entry["nodes"]]
        neg_poles_str = entry["neg_poles"]
        g_tables = entry["g_tables"]

        pprod = D(1)
        for ps in neg_poles_str:
            pprod *= D(1) + abs(D(ps))
        scale_ell = D(max(6, ell)) ** L
        inv_scale = D(1) / (pprod * scale_ell)
        pref = {
            "base": base_str,
            "constant": _fmt(pprod),
            "poles": [_fmt(D(p)) for p in neg_poles_str],
        }
        for va_ds, va_de, va_Sig in corner_vas:
            v00 = [[] for _ in range(N)]
            v11 = [[] for _ in range(N)]
            v01 = [[] for _ in range(N)]
            for g_scaled in g_tables:
                c0, _ = crossing_vec_from_g(g_scaled, va_ds, odd_keys, even_keys, fact, L)
                c1, _ = crossing_vec_from_g(g_scaled, va_de, odd_keys, even_keys, fact, L)
                c3, c4 = crossing_vec_from_g(g_scaled, va_Sig, odd_keys, even_keys, fact, L)
                for j in range(n_comp):
                    v00[0 * n_comp + j].append(c0[j] * inv_scale)
                    v11[1 * n_comp + j].append(c1[j] * inv_scale)
                    v01[3 * n_comp + j].append(D("0.5") * c3[j] * inv_scale)
                    v01[4 * n_comp + j].append(D("0.5") * c4[j] * inv_scale)
            p00, p11, p01 = [], [], []
            for k in range(N):
                p00.append([_fmt(c) for c in poly_from_newton(nodes, v00[k])] if v00[k] else ["0"])
                p11.append([_fmt(c) for c in poly_from_newton(nodes, v11[k])] if v11[k] else ["0"])
                p01.append([_fmt(c) for c in poly_from_newton(nodes, v01[k])] if v01[k] else ["0"])
            if cert_mode:
                p00.append(["0"])
                p11.append(["0"])
                p01.append(["0"])
            pmp_blocks.append({"DampedRational": pref, "polynomials": [[p00, p01], [p01, p11]]})

    # 4. Z2-odd continuum 1x1 blocks at ALL corners in one parallel worker pool
    odd_meta = []
    for ell in odd_spins:
        Delta_min = D(3) if ell == 0 else D(ell + 1)
        has_zero, neg_poles = poles_3d(ell, Delta_min, is_odd_sector=True, pole_order=pole_order)
        deg = len(neg_poles) + (1 if has_zero else 0) + L
        nodes = laguerre_nodes(deg + 1, D(2) * alpha_lag)
        odd_meta.append((ell, str(Delta_min), [str(x) for x in nodes], [str(p) for p in neg_poles], has_zero))

    odd_tasks = []
    for ci, (sc, ec) in enumerate(corners):
        sc_s, ec_s = str(sc), str(ec)
        for ell, dmin_s, nodes_s, npoles_s, has_zero in odd_meta:
            odd_tasks.append((ci, (ell, dmin_s, sc_s, ec_s, L, K, pole_order, nodes_s, npoles_s, has_zero)))

    odd_results = {}
    with mp.Pool(processes=workers, initializer=_init_worker, initargs=(PREC_DIGITS,)) as pool:
        for ci, ell, neg_poles_str, pprod_str, poly_mat in pool.imap_unordered(_worker_odd_spin_tagged, odd_tasks):
            odd_results[(ci, ell)] = (neg_poles_str, pprod_str, poly_mat)

    for ci in range(len(corners)):
        for ell in odd_spins:
            neg_poles_str, pprod_str, poly_mat = odd_results[(ci, ell)]
            if cert_mode:
                poly_mat = [[poly_mat[0][0] + [["0"]]]]
            pmp_blocks.append(
                {
                    "DampedRational": {
                        "base": base_str,
                        "constant": pprod_str,
                        "poles": [_fmt(D(p)) for p in neg_poles_str],
                    },
                    "polynomials": poly_mat,
                }
            )

    # 4b. Physical cone at ALL corners
    if cert_mode:
        for sc, ec in corners:
            pmp_blocks.extend(
                build_physical_cone_pmp_blocks(sc, ec, L, base_str, cone_p0, D(-1) / D(64), cert_mode=True)
            )

    # 5. Norm-box blocks
    if cert_mode:
        iso_00, iso_11, iso_01 = iso_center_vecs
        for k in range(N):
            w_k = max(abs(v_id_center[k]), abs(iso_00[k]), abs(iso_11[k]), abs(iso_01[k]), D(1))
            wk_s = _fmt(w_k)
            nwk_s = _fmt(-w_k)
            row_pos = [["0"]] * (N + 1)
            row_pos[k] = [wk_s]
            row_pos[N] = ["1"]
            row_neg = [["0"]] * (N + 1)
            row_neg[k] = [nwk_s]
            row_neg[N] = ["1"]
            pmp_blocks.append({"polynomials": [[row_pos]]})
            pmp_blocks.append({"polynomials": [[row_neg]]})
        objective = ["0"] * N + ["-1"]
        normalization = [_fmt(v) for v in v_id_center] + ["0"]
    else:
        objective = ["0"] * N
        normalization = [_fmt(v) for v in v_id_center]

    pmp = {
        "objective": objective,
        "normalization": normalization,
        "PositiveMatrixWithPrefactorArray": pmp_blocks,
    }
    out_pmp_path.parent.mkdir(parents=True, exist_ok=True)
    with open(out_pmp_path, "w") as f:
        json.dump(pmp, f)
    print(
        f"[pmp-box] Wrote {out_pmp_path} (N={len(objective)}, blocks={len(pmp_blocks)}, "
        f"box=[{s_lo_str},{s_hi_str}]x[{e_lo_str},{e_hi_str}], corners={len(corners)}, "
        f"iso={len(iso_coords)}, cone_p0={cone_p0}) in {time.time() - t0:.1f}s"
    )
    return pmp


def read_sdpb_z(z_path: Path):
    lines = [ln.strip() for ln in z_path.read_text().splitlines() if ln.strip()]
    header = lines[0].split()
    n = int(header[0])
    vals = [D(ln) for ln in lines[1 : 1 + n]]
    assert len(vals) == n, f"Expected {n} entries in {z_path}, got {len(vals)}"
    return vals


def round_alpha_rational(z_vals, max_bits: int = 220):
    max_den = 1 << max_bits
    rats = []
    for v in z_vals:
        f = Fraction(str(v)).limit_denominator(max_den)
        rats.append((str(f.numerator), str(f.denominator)))
    return rats


def verify_functional_exact(alpha_vals, ds_str: str, de_str: str, L: int, K_check: int = 75):
    """Independently check a functional alpha on exact blocks (id, iso, and dense continuum)."""
    ds, de = D(ds_str), D(de_str)
    Sig = (ds + de) / D(2)
    delta = de - ds
    rho0, dlog, rho_ratio = precompute_rho_taylor(L)
    base = D(4) * rho0
    odd_keys, even_keys = deriv_basis_keys(L)
    n_comp = len(odd_keys)
    fact = [D(1)] * (L + 1)
    for i in range(1, L + 1):
        fact[i] = fact[i - 1] * D(i)

    va_ds = v_pow_taylor(ds, L)
    va_de = v_pow_taylor(de, L)
    va_Sig = v_pow_taylor(Sig, L)
    v_half_delta = v_pow_taylor(delta / D(2), L)
    two_neg_del = D(2) ** (-delta)

    def dot(vec5):
        return sum(alpha_vals[k] * vec5[k] for k in range(5 * n_comp))

    # Identity
    g_id = [[D(0)] * (L - 2 * n + 1) for n in range(L // 2 + 1)]
    g_id[0][0] = D(1)
    id0, _ = crossing_vec_from_g(g_id, va_ds, odd_keys, even_keys, fact, L)
    id1, _ = crossing_vec_from_g(g_id, va_de, odd_keys, even_keys, fact, L)
    id3, id4 = crossing_vec_from_g(g_id, va_Sig, odd_keys, even_keys, fact, L)
    v_id = id0 + id1 + [D(0)] * n_comp + id3 + id4
    id_val = dot(v_id)
    cancel_ratio = sum(abs(alpha_vals[k] * v_id[k]) for k in range(5 * n_comp))
    max_abs_alpha = max(abs(v) for v in alpha_vals[: 5 * n_comp])

    # Quick identity perturbation check at ds +/- 1e-4
    id_pert = []
    for sgn in (D("-0.0001"), D("0.0001")):
        ds_p = ds + sgn
        Sig_p = (ds_p + de) / D(2)
        p0, _ = crossing_vec_from_g(g_id, v_pow_taylor(ds_p, L), odd_keys, even_keys, fact, L)
        p3, p4 = crossing_vec_from_g(g_id, v_pow_taylor(Sig_p, L), odd_keys, even_keys, fact, L)
        id_pert.append(float(dot(p0 + id1 + [D(0)] * n_comp + p3 + p4)))

    # Isolated 2x2
    ls_e = solve_eq_radial(de, 0, K_check)
    g_e = fill_transverse_casimir(
        eval_diagonal_taylor(ls_e, de, rho0, dlog, rho_ratio, L), de * (de - D(3)), D(0), D(0), L
    )
    e00, _ = crossing_vec_from_g(g_e, va_ds, odd_keys, even_keys, fact, L)
    e11, _ = crossing_vec_from_g(g_e, va_de, odd_keys, even_keys, fact, L)
    e3, e4 = crossing_vec_from_g(g_e, va_Sig, odd_keys, even_keys, fact, L)

    ls_s, rp_s = solve_mix_radial(ds, 0, delta, K_check)
    pm_s = [(D(-1) ** k) * rp_s[k] for k in range(len(rp_s))]
    g_s_pm = fill_transverse_casimir(
        eval_diagonal_taylor(pm_s, ds, rho0, dlog, rho_ratio, L),
        ds * (ds - D(3)),
        D(0),
        -delta * delta / D(4),
        L,
    )
    g_s_dd = fill_transverse_casimir(
        eval_diagonal_taylor(ls_s, ds, rho0, dlog, rho_ratio, L),
        ds * (ds - D(3)),
        delta,
        delta * delta / D(4),
        L,
    )
    g_s_rp = [[v * two_neg_del for v in row] for row in mul_2d_taylor(v_half_delta, g_s_dd, L)]
    s2, _ = crossing_vec_from_g(g_s_pm, va_Sig, odd_keys, even_keys, fact, L)
    s3, s4 = crossing_vec_from_g(g_s_rp, va_Sig, odd_keys, even_keys, fact, L)
    rel_scale = base ** (ds - de)

    m00 = dot(e00 + [D(0)] * n_comp + [rel_scale * v for v in s2] + [rel_scale * v for v in s3] + [-rel_scale * v for v in s4])
    m11 = dot([D(0)] * n_comp + e11 + [D(0)] * (3 * n_comp))
    m01 = dot([D(0)] * (3 * n_comp) + [D("0.5") * v for v in e3] + [D("0.5") * v for v in e4])
    tr = m00 + m11
    disc = ((m00 - m11) ** 2 + D(4) * m01 * m01).sqrt()
    iso_min_eig = (tr - disc) / D(2)

    # Spot-check continuum spins including unconstrained gap & asymptotic high spins up to ell=2001
    min_even = None
    min_even_at = None
    min_odd = None
    min_odd_at = None
    test_shifts = [D("0.00137"), D("0.05137"), D("0.50137"), D("2.0137"), D("10.0137"), D("40.0137")]
    even_test_spins = [0, 2, 4, 6, 10, 16, 24, 28, 32, 38, 42, 46, 54, 70, 120, 300, 2000]
    odd_test_spins = [0, 1, 2, 3, 5, 10, 17, 25, 28, 33, 38, 39, 42, 43, 46, 47, 70, 71, 120, 121, 300, 301, 2000, 2001]
    for ell in even_test_spins:
        dmin = D(3) if ell == 0 else D(ell + 1)
        for dx in test_shifts:
            Delta = dmin + dx
            try:
                ls = solve_eq_radial(Delta, ell, K_check)
            except decimal.DivisionByZero:
                Delta = Delta + D("1e-40")
                ls = solve_eq_radial(Delta, ell, K_check)
            C2 = Delta * (Delta - D(3)) + D(ell * (ell + 1))
            g = fill_transverse_casimir(eval_diagonal_taylor(ls, Delta, rho0, dlog, rho_ratio, L), C2, D(0), D(0), L)
            c0, _ = crossing_vec_from_g(g, va_ds, odd_keys, even_keys, fact, L)
            c1, _ = crossing_vec_from_g(g, va_de, odd_keys, even_keys, fact, L)
            c3, c4 = crossing_vec_from_g(g, va_Sig, odd_keys, even_keys, fact, L)
            a00 = dot(c0 + [D(0)] * (4 * n_comp))
            a11 = dot([D(0)] * n_comp + c1 + [D(0)] * (3 * n_comp))
            a01 = dot([D(0)] * (3 * n_comp) + [D("0.5") * v for v in c3] + [D("0.5") * v for v in c4])
            eig = (a00 + a11 - ((a00 - a11) ** 2 + D(4) * a01 * a01).sqrt()) / D(2)
            if min_even is None or eig < min_even:
                min_even = eig
                min_even_at = [ell, float(dx)]

    for ell in odd_test_spins:
        dmin = D(3) if ell == 0 else D(ell + 1)
        s_ell = D(-1) ** ell
        for dx in test_shifts:
            Delta = dmin + dx
            try:
                ls, rp_c = solve_mix_radial(Delta, ell, delta, K_check)
            except decimal.DivisionByZero:
                Delta = Delta + D("1e-40")
                ls, rp_c = solve_mix_radial(Delta, ell, delta, K_check)
            C2 = Delta * (Delta - D(3)) + D(ell * (ell + 1))
            pm_c = [(D(-1) ** k) * rp_c[k] for k in range(len(rp_c))]
            g_pm = fill_transverse_casimir(
                eval_diagonal_taylor(pm_c, Delta, rho0, dlog, rho_ratio, L), C2, D(0), -delta * delta / D(4), L
            )
            g_dd = fill_transverse_casimir(
                eval_diagonal_taylor(ls, Delta, rho0, dlog, rho_ratio, L), C2, delta, delta * delta / D(4), L
            )
            g_rp = [[v * two_neg_del for v in row] for row in mul_2d_taylor(v_half_delta, g_dd, L)]
            pm_m, _ = crossing_vec_from_g(g_pm, va_Sig, odd_keys, even_keys, fact, L)
            rp_m, rp_p = crossing_vec_from_g(g_rp, va_Sig, odd_keys, even_keys, fact, L)
            y = dot([D(0)] * (2 * n_comp) + [s_ell * v for v in pm_m] + rp_m + [-v for v in rp_p])
            if min_odd is None or y < min_odd:
                min_odd = y
                min_odd_at = [ell, float(dx)]

    # Physical-cone verification on w = C/(2 p^2) in [-1/64, 1]: top-degree p^L and finite p = cone_p0
    cone_check = {}
    try:
        m11_wp, m12_wp, m22_wp, op_wp, om_wp = build_cone_wpoly_basis(ds, de, L)

        def _lin_wp(wp_list):
            acc = {}
            for k in range(5 * n_comp):
                ak = alpha_vals[k]
                if ak == 0:
                    continue
                for ij, c in wp_list[k].items():
                    acc[ij] = acc.get(ij, D(0)) + ak * c
            return acc

        p11 = _lin_wp(m11_wp)
        p12 = _lin_wp(m12_wp)
        p22 = _lin_wp(m22_wp)
        pop = _lin_wp(op_wp)
        pom = _lin_wp(om_wp)

        def _dpow(x, e):
            return D(1) if e == 0 else x ** e

        def _ev_top(P, w):
            return sum(v * _dpow(D(2) * w, i) for (i, j), v in P.items() if 2 * i + j == L)

        def _ev_cone(P, w, p_val):
            C_val = D(2) * w * p_val * p_val
            return sum(v * _dpow(C_val, i) * _dpow(p_val, j) for (i, j), v in P.items())

        wmin = D(-1) / D(64)
        ws = [wmin + (D(1) - wmin) * D(k) / D(20) for k in range(21)]
        top_det_min = min(float(_ev_top(p11, w) * _ev_top(p22, w) - _ev_top(p12, w) ** 2) for w in ws)
        top_op_min = min(float(_ev_top(pop, w)) for w in ws)
        top_om_min = min(float(_ev_top(pom, w)) for w in ws)
        cone_check["top_det_min"] = top_det_min
        cone_check["top_odd_pos_min"] = top_op_min
        cone_check["top_odd_neg_min"] = top_om_min
        for p_test in (60, 120):
            pv = D(p_test)
            ev_min = None
            op_min = None
            om_min = None
            for w in ws:
                a11 = float(_ev_cone(p11, w, pv))
                a12 = float(_ev_cone(p12, w, pv))
                a22 = float(_ev_cone(p22, w, pv))
                eig = 0.5 * ((a11 + a22) - math.sqrt(max(0.0, (a11 - a22) ** 2 + 4.0 * a12 * a12)))
                opv = float(_ev_cone(pop, w, pv))
                omv = float(_ev_cone(pom, w, pv))
                ev_min = eig if ev_min is None else min(ev_min, eig)
                op_min = opv if op_min is None else min(op_min, opv)
                om_min = omv if om_min is None else min(om_min, omv)
            cone_check[f"p{p_test}_even_min"] = ev_min
            cone_check[f"p{p_test}_odd_pos_min"] = op_min
            cone_check[f"p{p_test}_odd_neg_min"] = om_min
    except Exception as exc:
        cone_check["error"] = str(exc)

    return {
        "id_val": float(id_val),
        "cancel_ratio": float(cancel_ratio),
        "max_abs_alpha": float(max_abs_alpha),
        "id_ds_pm_1e4": id_pert,
        "iso_min_eig": float(iso_min_eig),
        "min_even_spot_eig": float(min_even),
        "min_even_at": min_even_at,
        "min_odd_spot_val": float(min_odd),
        "min_odd_at": min_odd_at,
        "cone_check": cone_check,
    }


def verify_single_strip_exact(
    alpha_single,
    s_lo_str: str,
    s_hi_str: str,
    e_cut_str: str,
    L: int,
    cone_p0: int = 60,
    K_check: int = 75,
):
    """Independently check 1-correlator strip functional on [s_lo, s_hi] x [e_cut, inf)."""
    s_lo, s_hi, e_cut = D(s_lo_str), D(s_hi_str), D(e_cut_str)
    s_mid = (s_lo + s_hi) / D(2)
    rho0, dlog, rho_ratio = precompute_rho_taylor(L)
    odd_keys, even_keys = deriv_basis_keys(L)
    n_comp = len(odd_keys)
    fact = [D(1)] * (L + 1)
    for i in range(1, L + 1):
        fact[i] = fact[i - 1] * D(i)

    def dot(vec):
        return sum(alpha_single[k] * vec[k] for k in range(n_comp))

    g_id = [[D(0)] * (L - 2 * n + 1) for n in range(L // 2 + 1)]
    g_id[0][0] = D(1)

    s_id_pts = [s_lo] if s_lo == s_hi else [s_lo + (s_hi - s_lo) * D(i) / D(4) for i in range(5)]
    id_vals = []
    for sp in s_id_pts:
        c0, _ = crossing_vec_from_g(g_id, v_pow_taylor(sp, L), odd_keys, even_keys, fact, L)
        id_vals.append(dot(c0))

    c0_mid, _ = crossing_vec_from_g(g_id, v_pow_taylor(s_mid, L), odd_keys, even_keys, fact, L)
    cancel_ratio = sum(abs(alpha_single[k] * c0_mid[k]) for k in range(n_comp))
    max_abs_alpha = max(abs(v) for v in alpha_single[:n_comp])

    s_check = [s_lo] if s_lo == s_hi else [s_lo, s_mid, s_hi]
    va_check = [(sp, v_pow_taylor(sp, L)) for sp in s_check]

    min_scalar = None
    min_scalar_at = None
    for dx in [D(0), D("0.00137"), D("0.05137"), D("0.50137"), D("2.0137"), D("10.0137"), D("40.0137")]:
        Delta = e_cut + dx
        ls = solve_eq_radial(Delta, 0, K_check)
        g = fill_transverse_casimir(
            eval_diagonal_taylor(ls, Delta, rho0, dlog, rho_ratio, L), Delta * (Delta - D(3)), D(0), D(0), L
        )
        for sp, va_s in va_check:
            c0, _ = crossing_vec_from_g(g, va_s, odd_keys, even_keys, fact, L)
            val = dot(c0)
            if min_scalar is None or val < min_scalar:
                min_scalar = val
                min_scalar_at = [float(sp), float(Delta)]

    min_spin = None
    min_spin_at = None
    spin_shifts = [D("0.00137"), D("0.05137"), D("0.50137"), D("2.0137"), D("10.0137"), D("40.0137")]
    for ell in [2, 4, 6, 10, 16, 24, 32, 46, 70, 200, 2000]:
        for dx in spin_shifts:
            Delta = D(ell + 1) + dx
            ls = solve_eq_radial(Delta, ell, K_check)
            C2 = Delta * (Delta - D(3)) + D(ell * (ell + 1))
            g = fill_transverse_casimir(eval_diagonal_taylor(ls, Delta, rho0, dlog, rho_ratio, L), C2, D(0), D(0), L)
            for sp, va_s in va_check:
                c0, _ = crossing_vec_from_g(g, va_s, odd_keys, even_keys, fact, L)
                val = dot(c0)
                if min_spin is None or val < min_spin:
                    min_spin = val
                    min_spin_at = [float(sp), ell, float(dx)]

    cone_check = {}
    try:
        wmin = D(-1) / D(64)
        ws = [wmin + (D(1) - wmin) * D(k) / D(20) for k in range(21)]
        p_tests = sorted(set([cone_p0, 2 * cone_p0])) if cone_p0 > 0 else [60]
        top_min = None
        p_mins = {pt: None for pt in p_tests}
        for sp in ([s_lo] if s_lo == s_hi else [s_lo, s_hi]):
            m11_wp, _, _, _, _ = build_cone_wpoly_basis(sp, D("1.4"), L)
            p11 = {}
            for k in range(n_comp):
                ak = alpha_single[k]
                if ak == 0:
                    continue
                for ij, c in m11_wp[k].items():
                    p11[ij] = p11.get(ij, D(0)) + ak * c

            def _dpow(x, e):
                return D(1) if e == 0 else x ** e

            for w in ws:
                tv = float(sum(v * _dpow(D(2) * w, i) for (i, j), v in p11.items() if 2 * i + j == L))
                top_min = tv if top_min is None else min(top_min, tv)
                for pt in p_tests:
                    pv = D(pt)
                    cv = D(2) * w * pv * pv
                    fv = float(sum(v * _dpow(cv, i) * _dpow(pv, j) for (i, j), v in p11.items()))
                    p_mins[pt] = fv if p_mins[pt] is None else min(p_mins[pt], fv)
        cone_check["top_m11_min"] = top_min
        for pt in p_tests:
            cone_check[f"p{pt}_m11_min"] = p_mins[pt]
    except Exception as exc:
        cone_check["error"] = str(exc)

    return {
        "min_id_val": float(min(id_vals)),
        "id_vals_grid": [float(v) for v in id_vals],
        "cancel_ratio": float(cancel_ratio),
        "max_abs_alpha": float(max_abs_alpha),
        "min_scalar_val": float(min_scalar),
        "min_scalar_at": min_scalar_at,
        "min_spin_val": float(min_spin),
        "min_spin_at": min_spin_at,
        "cone_check": cone_check,
    }


def verify_box_rect_exact(
    alpha_vals,
    s_lo_str: str,
    s_hi_str: str,
    e_lo_str: str,
    e_hi_str: str,
    L: int,
    cone_p0: int = 60,
    K_check: int = 75,
):
    """Independently check 5-correlator box functional across [s_lo, s_hi] x [e_lo, e_hi]."""
    s_lo, s_hi = D(s_lo_str), D(s_hi_str)
    e_lo, e_hi = D(e_lo_str), D(e_hi_str)
    ds_c = (s_lo + s_hi) / D(2)
    de_c = (e_lo + e_hi) / D(2)

    corners = []
    for sc in (s_lo, s_hi):
        for ec in (e_lo, e_hi):
            if (sc, ec) not in corners:
                corners.append((sc, ec))

    center_chk = verify_functional_exact(alpha_vals, str(ds_c), str(de_c), L, K_check=K_check)

    # Check M_iso and V_id across 5x5 grid
    rho0, dlog, rho_ratio = precompute_rho_taylor(L)
    base = D(4) * rho0
    odd_keys, even_keys = deriv_basis_keys(L)
    n_comp = len(odd_keys)
    N = 5 * n_comp
    fact = [D(1)] * (L + 1)
    for i in range(1, L + 1):
        fact[i] = fact[i - 1] * D(i)
    g_id = [[D(0)] * (L - 2 * n + 1) for n in range(L // 2 + 1)]
    g_id[0][0] = D(1)

    def dot(vec5):
        return sum(alpha_vals[k] * vec5[k] for k in range(N))

    pole_floor = D("0.5005")
    s_g = [s_lo] if s_lo == s_hi else [s_lo + (s_hi - s_lo) * D(i) / D(4) for i in range(5)]
    e_g = [e_lo] if e_lo == e_hi else [e_lo + (e_hi - e_lo) * D(j) / D(4) for j in range(5)]
    min_id = None
    min_iso = None
    min_iso_at = None
    for sg in s_g:
        for eg in e_g:
            Sig_g = (sg + eg) / D(2)
            id0, _ = crossing_vec_from_g(g_id, v_pow_taylor(sg, L), odd_keys, even_keys, fact, L)
            id1, _ = crossing_vec_from_g(g_id, v_pow_taylor(eg, L), odd_keys, even_keys, fact, L)
            id3, id4 = crossing_vec_from_g(g_id, v_pow_taylor(Sig_g, L), odd_keys, even_keys, fact, L)
            iv = dot(id0 + id1 + [D(0)] * n_comp + id3 + id4)
            min_id = iv if min_id is None else min(min_id, iv)
            sg_iso = max(sg, pole_floor)
            eg_iso = max(eg, pole_floor)
            c00, c11, c01 = _build_iso_vecs(sg_iso, eg_iso, L, K_check, rho0, dlog, rho_ratio, base, odd_keys, even_keys, fact)
            m00, m11, m01 = dot(c00), dot(c11), dot(c01)
            eig = (m00 + m11 - ((m00 - m11) ** 2 + D(4) * m01 * m01).sqrt()) / D(2)
            if min_iso is None or eig < min_iso:
                min_iso = eig
                min_iso_at = [float(sg_iso), float(eg_iso)]

    # Corner checks (continuum + cone)
    min_even_c = center_chk["min_even_spot_eig"]
    min_odd_c = center_chk["min_odd_spot_val"]
    corner_summaries = []
    for sc, ec in corners:
        cc = verify_functional_exact(alpha_vals, str(max(sc, pole_floor)), str(max(ec, pole_floor)), L, K_check=K_check)
        min_even_c = min(min_even_c, cc["min_even_spot_eig"])
        min_odd_c = min(min_odd_c, cc["min_odd_spot_val"])
        corner_summaries.append(
            {
                "ds": str(sc),
                "de": str(ec),
                "id_val": cc["id_val"],
                "iso_min_eig": cc["iso_min_eig"],
                "min_even_spot_eig": cc["min_even_spot_eig"],
                "min_odd_spot_val": cc["min_odd_spot_val"],
                "cone_check": cc["cone_check"],
            }
        )

    return {
        "min_id_val_5x5": float(min_id),
        "min_iso_eig_5x5": float(min_iso),
        "min_iso_at": min_iso_at,
        "cancel_ratio_center": center_chk["cancel_ratio"],
        "max_abs_alpha": center_chk["max_abs_alpha"],
        "min_even_corner_eig": float(min_even_c),
        "min_odd_corner_val": float(min_odd_c),
        "corners": corner_summaries,
    }


def _parse_sdpb_verdict(out_txt: str, cert_mode: bool):
    m = re.search(r'terminateReason\s*=\s*"([^"]+)"', out_txt)
    reason = m.group(1) if m else "UNKNOWN"
    m_derr = re.search(r"dualError\s*=\s*([0-9eE.+\-]+)", out_txt)
    dual_err = float(m_derr.group(1)) if m_derr else None
    r_low = reason.lower()
    if "primal-dual optimal" in r_low or "dual feasible" in r_low:
        verdict = "EXCLUDED"
    elif "primal feasible" in r_low and not cert_mode:
        verdict = "ALLOWED"
    elif cert_mode and dual_err is not None and dual_err < 1e-20:
        verdict = "EXCLUDED"
    else:
        verdict = "INCONCLUSIVE"
    return reason, dual_err, verdict


def record_sdpb_output(
    point_dir: Path,
    results_dir: Path,
    tag: str,
    ds_str: str,
    de_str: str,
    expected: str,
    L: int,
    precision: int,
    solve_sec: float = 0.0,
    cert_mode: bool = False,
):
    out_txt = (point_dir / "out" / "out.txt").read_text()
    reason, dual_err, verdict = _parse_sdpb_verdict(out_txt, cert_mode)

    rec = {
        "tag": tag,
        "mode": "point",
        "delta_sigma": ds_str,
        "delta_eps": de_str,
        "lambda": L,
        "precision": precision,
        "cert_mode": cert_mode,
        "expected": expected,
        "terminate_reason": reason,
        "verdict": verdict,
        "solve_seconds": round(solve_sec, 2),
    }
    if dual_err is not None:
        rec["dual_error"] = dual_err

    z_path = point_dir / "out" / "z.txt"
    if verdict == "EXCLUDED" and z_path.exists():
        odd_keys, _ = deriv_basis_keys(L)
        N = 5 * len(odd_keys)
        z_full = read_sdpb_z(z_path)
        if len(z_full) == N + 1:
            rec["min_R"] = float(z_full[N])
            z_vals = z_full[:N]
        else:
            assert len(z_full) == N, f"Unexpected z length {len(z_full)} (expected {N} or {N + 1})"
            z_vals = z_full
        rats = round_alpha_rational(z_vals, max_bits=220)
        rat_dec = [D(int(n)) / D(int(d)) for n, d in rats]
        checks = verify_functional_exact(rat_dec, ds_str, de_str, L)
        rec["exact_check_220bit"] = checks
        rec["alpha_rational_220bit"] = rats
        print(f"[check 220-bit] {tag}: {checks}")

    cert_path = results_dir / f"{tag}_L{L}.json"
    cert_path.write_text(json.dumps(rec, indent=2))
    print(f"[result] {tag:20s} ({ds_str}, {de_str}): {verdict:10s} [{reason}]")
    return rec


def record_single_strip_output(
    point_dir: Path,
    results_dir: Path,
    tag: str,
    s_lo_str: str,
    s_hi_str: str,
    e_cut_str: str,
    L: int,
    precision: int,
    solve_sec: float = 0.0,
    cert_mode: bool = True,
    cone_p0: int = 60,
):
    out_txt = (point_dir / "out" / "out.txt").read_text()
    reason, dual_err, verdict = _parse_sdpb_verdict(out_txt, cert_mode)

    rec = {
        "tag": tag,
        "mode": "single_strip",
        "s_lo": s_lo_str,
        "s_hi": s_hi_str,
        "e_cut": e_cut_str,
        "delta_sigma": f"[{s_lo_str},{s_hi_str}]",
        "delta_eps": f"[{e_cut_str},inf)",
        "lambda": L,
        "precision": precision,
        "cert_mode": cert_mode,
        "cone_p0": cone_p0,
        "terminate_reason": reason,
        "verdict": verdict,
        "solve_seconds": round(solve_sec, 2),
    }
    if dual_err is not None:
        rec["dual_error"] = dual_err

    z_path = point_dir / "out" / "z.txt"
    if verdict == "EXCLUDED" and z_path.exists():
        odd_keys, _ = deriv_basis_keys(L)
        n_comp = len(odd_keys)
        z_full = read_sdpb_z(z_path)
        if len(z_full) == n_comp + 1:
            rec["min_R"] = float(z_full[n_comp])
            z_vals = z_full[:n_comp]
        else:
            assert len(z_full) == n_comp, f"Unexpected z length {len(z_full)} (expected {n_comp} or {n_comp + 1})"
            z_vals = z_full
        rats_single = round_alpha_rational(z_vals, max_bits=220)
        rat_dec = [D(int(n)) / D(int(d)) for n, d in rats_single]
        checks = verify_single_strip_exact(rat_dec, s_lo_str, s_hi_str, e_cut_str, L, cone_p0=cone_p0)
        rec["exact_check_220bit"] = checks
        rec["alpha_single_rational_220bit"] = rats_single
        rec["alpha_rational_220bit"] = rats_single + [("0", "1")] * (4 * n_comp)
        print(f"[check-single 220-bit] {tag}: {checks}")

    cert_path = results_dir / f"{tag}_L{L}.json"
    cert_path.write_text(json.dumps(rec, indent=2))
    print(f"[result-single] {tag:20s} ([{s_lo_str},{s_hi_str}] x [{e_cut_str},inf)): {verdict:10s} [{reason}]")
    return rec


def record_box_rect_output(
    point_dir: Path,
    results_dir: Path,
    tag: str,
    s_lo_str: str,
    s_hi_str: str,
    e_lo_str: str,
    e_hi_str: str,
    L: int,
    precision: int,
    solve_sec: float = 0.0,
    cert_mode: bool = True,
    cone_p0: int = 60,
):
    out_txt = (point_dir / "out" / "out.txt").read_text()
    reason, dual_err, verdict = _parse_sdpb_verdict(out_txt, cert_mode)

    rec = {
        "tag": tag,
        "mode": "box_rect",
        "s_lo": s_lo_str,
        "s_hi": s_hi_str,
        "e_lo": e_lo_str,
        "e_hi": e_hi_str,
        "delta_sigma": f"[{s_lo_str},{s_hi_str}]",
        "delta_eps": f"[{e_lo_str},{e_hi_str}]",
        "lambda": L,
        "precision": precision,
        "cert_mode": cert_mode,
        "cone_p0": cone_p0,
        "terminate_reason": reason,
        "verdict": verdict,
        "solve_seconds": round(solve_sec, 2),
    }
    if dual_err is not None:
        rec["dual_error"] = dual_err

    z_path = point_dir / "out" / "z.txt"
    if verdict == "EXCLUDED" and z_path.exists():
        odd_keys, _ = deriv_basis_keys(L)
        N = 5 * len(odd_keys)
        z_full = read_sdpb_z(z_path)
        if len(z_full) == N + 1:
            rec["min_R"] = float(z_full[N])
            z_vals = z_full[:N]
        else:
            assert len(z_full) == N, f"Unexpected z length {len(z_full)} (expected {N} or {N + 1})"
            z_vals = z_full
        rats = round_alpha_rational(z_vals, max_bits=220)
        rat_dec = [D(int(n)) / D(int(d)) for n, d in rats]
        checks = verify_box_rect_exact(rat_dec, s_lo_str, s_hi_str, e_lo_str, e_hi_str, L, cone_p0=cone_p0)
        rec["exact_check_220bit"] = checks
        rec["alpha_rational_220bit"] = rats
        print(f"[check-box 220-bit] {tag}: min_id={checks['min_id_val_5x5']:.4g}, "
              f"min_iso={checks['min_iso_eig_5x5']:.4g}, min_even={checks['min_even_corner_eig']:.4g}, "
              f"min_odd={checks['min_odd_corner_val']:.4g}")

    cert_path = results_dir / f"{tag}_L{L}.json"
    cert_path.write_text(json.dumps(rec, indent=2))
    print(f"[result-box] {tag:20s} ([{s_lo_str},{s_hi_str}] x [{e_lo_str},{e_hi_str}]): {verdict:10s} [{reason}]")
    return rec


def run_sdpb_docker(
    point_dir: Path,
    precision: int,
    cores: int,
    docker_image: str,
    max_iterations: int,
    cert_mode: bool = False,
    duality_gap: str = "0.15",
):
    """Run pmp2sdp + sdpb inside bootstrapcollaboration/sdpb Docker container."""
    host_dir = str(point_dir.resolve())
    sdp_rel = "/work/sdp"
    out_rel = "/work/out"
    pmp_rel = "/work/pmp.json"

    cmd_pmp2sdp = [
        "docker", "run", "--rm",
        "--shm-size=2g",
        "-e", "OMP_NUM_THREADS=1",
        "-e", "OPENBLAS_NUM_THREADS=1",
        "-v", f"{host_dir}:/work",
        docker_image,
        "mpirun", "--allow-run-as-root", "--oversubscribe", "-n", str(cores),
        "pmp2sdp",
        f"--precision={precision}",
        f"--input={pmp_rel}",
        f"--output={sdp_rel}",
    ]
    print(f"[pmp2sdp] Running on {cores} MPI ranks (precision={precision})...")
    t0 = time.time()
    subprocess.run(cmd_pmp2sdp, check=True)
    print(f"[pmp2sdp] Done in {time.time() - t0:.1f}s")

    sdpb_opts = [
        f"--precision={precision}",
        f"--sdpDir={sdp_rel}",
        f"--outDir={out_rel}",
        "--writeSolution=x,y,z",
        "--noFinalCheckpoint",
        f"--maxIterations={max_iterations}",
        "--dualErrorThreshold=1e-30",
    ]
    if cert_mode:
        sdpb_opts += [
            f"--dualityGapThreshold={duality_gap}",
            "--primalErrorThreshold=1e-6",
        ]
    else:
        sdpb_opts += [
            "--findPrimalFeasible",
            "--findDualFeasible",
            "--detectPrimalFeasibleJump",
            "--detectDualFeasibleJump",
            "--primalErrorThreshold=1e-30",
        ]

    cmd_sdpb = [
        "docker", "run", "--rm",
        "--shm-size=2g",
        "-e", "OMP_NUM_THREADS=1",
        "-e", "OPENBLAS_NUM_THREADS=1",
        "-v", f"{host_dir}:/work",
        docker_image,
        "mpirun", "--allow-run-as-root", "--oversubscribe", "-n", str(cores),
        "sdpb",
    ] + sdpb_opts
    print(f"[sdpb] Solving on {cores} MPI ranks (precision={precision}, cert_mode={cert_mode})...")
    t1 = time.time()
    subprocess.run(cmd_sdpb, check=True)
    return time.time() - t1


def verify_p9_self_test(work_dir: Path, workers: int):
    """Built-in self-test: generate Lambda=3 pmp.json (standard + cert_mode + single_strip + box_rect)."""
    print("[self-test] Verifying Lambda=3 pmp.json against Lean mixedCert1Alpha...")
    L, K, pole_order = 3, 45, 8
    even_spins = [0, 2, 4, 6, 100]
    odd_spins = [0, 1, 2, 3, 4, 5, 100, 101]
    eq_cache = get_or_build_eq_cache(even_spins, L, K, pole_order, work_dir / "cache_test_L3.pkl", workers)
    pmp_path = work_dir / "self_test_L3" / "pmp.json"
    pmp = build_pmp_json("0.51815", "1", L, K, pole_order, even_spins, odd_spins, eq_cache, workers, pmp_path)

    alpha = [
        D(-10), D("0.73"), D(0),
        D("3.43"), D("0.18"), D("0.01"),
        D("1.39"), D("0.64"), D("-0.01"),
        D("2.44"), D("0.67"), D("0.02"),
        D("-0.81"), D("-0.12"), D(0),
    ]
    norm = [D(s) for s in pmp["normalization"]]
    id_val = sum(alpha[i] * norm[i] for i in range(15))
    exact_id = D(53615564062303) / D(10**14)
    assert abs(id_val - exact_id) < D("1e-160"), f"id mismatch: {id_val}"

    def eval_p(cs, x):
        acc = D(0)
        for c in reversed(cs):
            acc = acc * x + D(c)
        return acc

    for bi, blk in enumerate(pmp["PositiveMatrixWithPrefactorArray"]):
        polys = blk["polynomials"]
        m = len(polys)
        xs = [D(0)] if len(polys[0][0][0]) == 1 else [D("0.01"), D("0.5"), D("5.0"), D("20.0")]
        for x in xs:
            mat = [[sum(alpha[k] * eval_p(polys[r][c][k], x) for k in range(15)) for c in range(m)] for r in range(m)]
            if m == 1:
                assert mat[0][0] > 0, f"Block {bi} failed at x={x}: {mat[0][0]}"
            else:
                det = mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
                assert mat[0][0] > 0 and mat[1][1] > 0 and det > 0, f"Block {bi} failed at x={x}: {mat}"

    # Also test cert_mode PMP generation (N+1 = 16 variables with multi-corner M_iso, physical-cone, & norm-box blocks)
    pmp_cert_path = work_dir / "self_test_L3_cert" / "pmp.json"
    pmp_cert = build_pmp_json(
        "0.51815", "1", L, K, pole_order, even_spins, odd_spins, eq_cache, workers, pmp_cert_path,
        cert_mode=True, cone_p0=10, iso_box=(D("0.00005"), D("0.0005")),
    )
    assert len(pmp_cert["objective"]) == 16 and pmp_cert["objective"][-1] == "-1"
    assert len(pmp_cert["normalization"]) == 16 and pmp_cert["normalization"][-1] == "0"
    z_test = [a / id_val for a in alpha] + [D("1e9")]
    for bi, blk in enumerate(pmp_cert["PositiveMatrixWithPrefactorArray"]):
        polys = blk["polynomials"]
        m = len(polys)
        assert len(polys[0][0]) == 16, f"cert_mode block {bi} has {len(polys[0][0])} vars"
        xs = [D(0)] if len(polys[0][0][0]) == 1 else [D("0.01"), D("5.0")]
        for x in xs:
            mat = [[sum(z_test[k] * eval_p(polys[r][c][k], x) for k in range(16)) for c in range(m)] for r in range(m)]
            if m == 1:
                assert mat[0][0] > 0, f"cert_mode block {bi} failed at x={x}: {mat[0][0]}"
            else:
                det = mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
                assert mat[0][0] > 0 and mat[1][1] > 0 and det > 0, f"cert_mode block {bi} failed at x={x}: {mat}"

    # Smoke-test single_strip and box_rect PMP builders at L=3
    pmp_single = build_single_strip_pmp_json(
        "0.5170", "0.5184", "1.4250", L, K, pole_order, even_spins, eq_cache,
        work_dir / "self_test_L3_single" / "pmp.json", cert_mode=True, cone_p0=10,
    )
    assert len(pmp_single["objective"]) == 4 and len(pmp_single["normalization"]) == 4
    pmp_box = build_box_rect_pmp_json(
        "0.51810", "0.51820", "0.999", "1.001", L, K, pole_order, even_spins, odd_spins, eq_cache, workers,
        work_dir / "self_test_L3_box" / "pmp.json", cert_mode=True, cone_p0=10, iso_grid=3,
    )
    assert len(pmp_box["objective"]) == 16 and len(pmp_box["normalization"]) == 16
    for bi, blk in enumerate(pmp_box["PositiveMatrixWithPrefactorArray"]):
        polys = blk["polynomials"]
        m = len(polys)
        xs = [D(0)] if len(polys[0][0][0]) == 1 else [D("0.01"), D("5.0")]
        for x in xs:
            mat = [[sum(z_test[k] * eval_p(polys[r][c][k], x) for k in range(16)) for c in range(m)] for r in range(m)]
            if m == 1:
                assert mat[0][0] > 0, f"box_rect block {bi} failed at x={x}: {mat[0][0]}"
            else:
                det = mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
                assert mat[0][0] > 0 and mat[1][1] > 0 and det > 0, f"box_rect block {bi} failed at x={x}: {mat}"

    print(
        f"[self-test] PASS! Lean mixedCert1Alpha verified on ALL {len(pmp['PositiveMatrixWithPrefactorArray'])} "
        f"standard + {len(pmp_cert['PositiveMatrixWithPrefactorArray'])} cert_mode + "
        f"{len(pmp_box['PositiveMatrixWithPrefactorArray'])} box_rect PMP blocks "
        f"(plus {len(pmp_single['PositiveMatrixWithPrefactorArray'])} single_strip blocks)!"
    )


def default_spin_lists(dense: bool, L: int = 15):
    if dense:
        if L >= 15:
            even_spins = list(range(0, 37, 2)) + [40, 44, 50, 60, 80, 100, 150, 250, 500, 1000, 5000]
            odd_spins = list(range(0, 38)) + [
                40, 41, 44, 45, 50, 51, 60, 61, 80, 81, 100, 101, 150, 151, 250, 251, 500, 501, 1000, 1001, 5000, 5001
            ]
        else:
            max_gap = max(18, 2 * L + 6)
            even_spins = list(range(0, max_gap + 1, 2)) + [
                s for s in [24, 30, 36, 44, 60, 100, 250, 1000, 5000] if s > max_gap
            ]
            odd_spins = list(range(0, max_gap + 2)) + [
                s for s in [24, 25, 30, 31, 36, 37, 44, 45, 60, 61, 100, 101, 250, 251, 1000, 1001, 5000, 5001]
                if s > max_gap + 1
            ]
    else:
        even_spins = list(range(0, 27, 2)) + [30, 36, 44]
        odd_spins = list(range(0, 26)) + [30, 31, 36, 37, 44, 45]
    return even_spins, odd_spins


def main():
    ap = argparse.ArgumentParser(description="P46-C1 Phase A/B 3D Ising Mixed-Correlator SDPB Runner")
    ap.add_argument("--lambda", dest="lam", type=int, default=15, help="Derivative order Lambda (odd, default 15)")
    ap.add_argument("--precision", type=int, default=512, help="SDPB bit precision (default 512)")
    ap.add_argument("--cores", type=int, default=min(12, os.cpu_count() or 4), help="MPI/worker cores (default 12)")
    ap.add_argument("--radial-order", type=int, default=68, help="Radial truncation K (default 68)")
    ap.add_argument("--pole-order", type=int, default=18, help="Pole truncation order (default 18)")
    ap.add_argument("--work-dir", type=Path, default=Path("./p46c1_work"), help="Working & output directory")
    ap.add_argument("--docker-image", default="bootstrapcollaboration/sdpb:3.1.0", help="SDPB Docker image")
    ap.add_argument("--max-iterations", type=int, default=500, help="SDPB max iterations")
    ap.add_argument("--points", nargs="*", help="Optional subset of point tags to run")
    ap.add_argument(
        "--custom-point",
        nargs=3,
        metavar=("TAG", "DS", "DE"),
        action="append",
        help="Run custom (tag, delta_sigma, delta_eps) point(s) (repeatable)",
    )
    ap.add_argument(
        "--single-strip",
        nargs=4,
        metavar=("TAG", "S_LO", "S_HI", "E_CUT"),
        action="append",
        help="Run 1-correlator (<ssss>) strip [s_lo, s_hi] x [e_cut, inf) (repeatable)",
    )
    ap.add_argument(
        "--box-rect",
        nargs=5,
        metavar=("TAG", "S_LO", "S_HI", "E_LO", "E_HI"),
        action="append",
        help="Run 5-correlator macroscopic box [s_lo, s_hi] x [e_lo, e_hi] (repeatable)",
    )
    ap.add_argument(
        "--box-iso-grid",
        type=int,
        default=3,
        help="Grid size G (GxG) for M_iso sampling inside --box-rect (default 3)",
    )
    ap.add_argument(
        "--cert-mode",
        action="store_true",
        help="Bounded min-R max-margin mode + gapless/asymptotic spins + physical-cone blocks for Lean certificates",
    )
    ap.add_argument(
        "--dense-spins",
        action="store_true",
        help="Use gapless spins + high-spin anchors up to 5001 (automatically enabled by --cert-mode)",
    )
    ap.add_argument(
        "--duality-gap",
        default="0.25",
        help="SDPB dualityGapThreshold in --cert-mode (default 0.25 for fat interior margin + small norm)",
    )
    ap.add_argument(
        "--cone-p0",
        type=int,
        default=60,
        help="Finite-p physical-cone cutoff p0 in --cert-mode (default 60; 0 for top-degree cone only)",
    )
    ap.add_argument(
        "--iso-box",
        nargs=2,
        metavar=("HS", "HE"),
        default=["0.00005", "0.0005"],
        help="Half-widths (hs, he) of 4-corner M_iso box in --cert-mode (default 0.00005 0.0005; 0 0 to disable)",
    )
    ap.add_argument("--force", action="store_true", help="Re-run points even if result JSON exists")
    ap.add_argument("--build-only", action="store_true", help="Build pmp.json only (no docker calls)")
    ap.add_argument("--verify-only", action="store_true", help="Parse SDPB outputs & verify 220-bit rationals only")
    ap.add_argument("--list-points", action="store_true", help="Print point tags and exit")
    ap.add_argument("--verify-p9", action="store_true", help="Run built-in Lambda=3 Lean mixedCert1Alpha self-test")
    args = ap.parse_args()

    if args.list_points:
        for tag, ds_str, de_str, expected in PHASE_A_POINTS:
            print(tag)
        return

    args.work_dir.mkdir(parents=True, exist_ok=True)
    if args.verify_p9:
        verify_p9_self_test(args.work_dir, args.cores)
        return

    L = args.lam
    assert L % 2 == 1 and L >= 3, "Lambda must be odd >= 3"
    dense = args.dense_spins or args.cert_mode
    even_spins, odd_spins = default_spin_lists(dense, L=L)
    results_dir = args.work_dir / "results"
    results_dir.mkdir(parents=True, exist_ok=True)

    # Mode A: --single-strip
    if args.single_strip:
        if args.verify_only:
            for tag, s_lo_s, s_hi_s, e_cut_s in args.single_strip:
                point_dir = args.work_dir / f"{tag}_L{L}"
                cert_path = results_dir / f"{tag}_L{L}.json"
                if (point_dir / "out" / "out.txt").exists() and (args.force or not cert_path.exists()):
                    record_single_strip_output(
                        point_dir, results_dir, tag, s_lo_s, s_hi_s, e_cut_s, L, args.precision,
                        cert_mode=args.cert_mode, cone_p0=args.cone_p0,
                    )
            return

        cache_path = args.work_dir / f"cache_eq_L{L}_K{args.radial_order}_P{args.pole_order}.pkl"
        eq_cache = get_or_build_eq_cache(even_spins, L, args.radial_order, args.pole_order, cache_path, args.cores)
        summary = []
        for tag, s_lo_s, s_hi_s, e_cut_s in args.single_strip:
            cert_path = results_dir / f"{tag}_L{L}.json"
            if cert_path.exists() and not args.force and not args.build_only:
                prev = json.loads(cert_path.read_text())
                print(f"[skip] {tag} already done: {prev['verdict']} ({prev['terminate_reason']})")
                summary.append(prev)
                continue
            print(
                f"\n=== [SINGLE {tag}] [{s_lo_s}, {s_hi_s}] x [{e_cut_s}, inf) Lambda={L} "
                f"cert_mode={args.cert_mode} cone_p0={args.cone_p0} ==="
            )
            point_dir = args.work_dir / f"{tag}_L{L}"
            build_single_strip_pmp_json(
                s_lo_s, s_hi_s, e_cut_s, L, args.radial_order, args.pole_order,
                even_spins, eq_cache, point_dir / "pmp.json",
                cert_mode=args.cert_mode, cone_p0=args.cone_p0,
            )
            if args.build_only:
                continue
            solve_sec = run_sdpb_docker(
                point_dir, args.precision, args.cores, args.docker_image, args.max_iterations,
                cert_mode=args.cert_mode, duality_gap=args.duality_gap,
            )
            rec = record_single_strip_output(
                point_dir, results_dir, tag, s_lo_s, s_hi_s, e_cut_s, L, args.precision,
                solve_sec, cert_mode=args.cert_mode, cone_p0=args.cone_p0,
            )
            summary.append(rec)
        return

    # Mode B: --box-rect
    if args.box_rect:
        if args.verify_only:
            for tag, s_lo_s, s_hi_s, e_lo_s, e_hi_s in args.box_rect:
                point_dir = args.work_dir / f"{tag}_L{L}"
                cert_path = results_dir / f"{tag}_L{L}.json"
                if (point_dir / "out" / "out.txt").exists() and (args.force or not cert_path.exists()):
                    record_box_rect_output(
                        point_dir, results_dir, tag, s_lo_s, s_hi_s, e_lo_s, e_hi_s, L, args.precision,
                        cert_mode=args.cert_mode, cone_p0=args.cone_p0,
                    )
            return

        cache_path = args.work_dir / f"cache_eq_L{L}_K{args.radial_order}_P{args.pole_order}.pkl"
        eq_cache = get_or_build_eq_cache(even_spins, L, args.radial_order, args.pole_order, cache_path, args.cores)
        summary = []
        for tag, s_lo_s, s_hi_s, e_lo_s, e_hi_s in args.box_rect:
            cert_path = results_dir / f"{tag}_L{L}.json"
            if cert_path.exists() and not args.force and not args.build_only:
                prev = json.loads(cert_path.read_text())
                print(f"[skip] {tag} already done: {prev['verdict']} ({prev['terminate_reason']})")
                summary.append(prev)
                continue
            print(
                f"\n=== [BOX {tag}] [{s_lo_s}, {s_hi_s}] x [{e_lo_s}, {e_hi_s}] Lambda={L} "
                f"cert_mode={args.cert_mode} iso_grid={args.box_iso_grid} cone_p0={args.cone_p0} ==="
            )
            point_dir = args.work_dir / f"{tag}_L{L}"
            build_box_rect_pmp_json(
                s_lo_s, s_hi_s, e_lo_s, e_hi_s, L, args.radial_order, args.pole_order,
                even_spins, odd_spins, eq_cache, args.cores, point_dir / "pmp.json",
                cert_mode=args.cert_mode, cone_p0=args.cone_p0, iso_grid=args.box_iso_grid,
            )
            if args.build_only:
                continue
            solve_sec = run_sdpb_docker(
                point_dir, args.precision, args.cores, args.docker_image, args.max_iterations,
                cert_mode=args.cert_mode, duality_gap=args.duality_gap,
            )
            rec = record_box_rect_output(
                point_dir, results_dir, tag, s_lo_s, s_hi_s, e_lo_s, e_hi_s, L, args.precision,
                solve_sec, cert_mode=args.cert_mode, cone_p0=args.cone_p0,
            )
            summary.append(rec)
        return

    # Mode C: standard point / --custom-point
    if args.custom_point:
        selected = [(tag, ds_s, de_s, "EXCLUDED") for tag, ds_s, de_s in args.custom_point]
    else:
        selected = [p for p in PHASE_A_POINTS if not args.points or p[0] in args.points]

    if args.verify_only:
        for tag, ds_str, de_str, expected in selected:
            point_dir = args.work_dir / f"{tag}_L{L}"
            cert_path = results_dir / f"{tag}_L{L}.json"
            if (point_dir / "out" / "out.txt").exists() and (args.force or not cert_path.exists()):
                record_sdpb_output(
                    point_dir, results_dir, tag, ds_str, de_str, expected, L, args.precision, cert_mode=args.cert_mode
                )
        summary = []
        seen = set()
        ordered_paths = []
        for tag, _, _, _ in list(PHASE_A_POINTS) + list(selected):
            p = results_dir / f"{tag}_L{L}.json"
            if p.exists() and p.name not in seen:
                seen.add(p.name)
                ordered_paths.append(p)
        for p in sorted(results_dir.glob(f"*_L{L}.json")):
            if p.name.startswith("phase_a_summary") or p.name in seen:
                continue
            seen.add(p.name)
            ordered_paths.append(p)
        for cert_path in ordered_paths:
            rec = json.loads(cert_path.read_text())
            summary.append(
                {k: v for k, v in rec.items() if k not in ("alpha_rational_220bit", "alpha_single_rational_220bit")}
            )
        (results_dir / f"phase_a_summary_L{L}.json").write_text(json.dumps(summary, indent=2))
        return

    cache_path = args.work_dir / f"cache_eq_L{L}_K{args.radial_order}_P{args.pole_order}.pkl"
    eq_cache = get_or_build_eq_cache(even_spins, L, args.radial_order, args.pole_order, cache_path, args.cores)
    iso_box = (D(args.iso_box[0]), D(args.iso_box[1])) if args.cert_mode else (D(0), D(0))

    summary = []
    for tag, ds_str, de_str, expected in selected:
        cert_path = results_dir / f"{tag}_L{L}.json"
        if cert_path.exists() and not args.force and not args.build_only:
            prev = json.loads(cert_path.read_text())
            print(f"[skip] {tag} ({ds_str}, {de_str}) already done: {prev['verdict']} ({prev['terminate_reason']})")
            summary.append(prev)
            continue

        print(
            f"\n=== [{tag}] (Delta_sigma={ds_str}, Delta_eps={de_str}) Lambda={L} "
            f"cert_mode={args.cert_mode} spins=({len(even_spins)}e,{len(odd_spins)}o) expected={expected} ==="
        )
        point_dir = args.work_dir / f"{tag}_L{L}"
        pmp_path = point_dir / "pmp.json"
        build_pmp_json(
            ds_str, de_str, L, args.radial_order, args.pole_order,
            even_spins, odd_spins, eq_cache, args.cores, pmp_path,
            cert_mode=args.cert_mode, cone_p0=args.cone_p0, iso_box=iso_box,
        )
        if args.build_only:
            continue

        solve_sec = run_sdpb_docker(
            point_dir,
            args.precision,
            args.cores,
            args.docker_image,
            args.max_iterations,
            cert_mode=args.cert_mode,
            duality_gap=args.duality_gap,
        )
        rec = record_sdpb_output(
            point_dir, results_dir, tag, ds_str, de_str, expected, L, args.precision, solve_sec, cert_mode=args.cert_mode
        )
        summary.append(rec)
        (results_dir / f"phase_a_summary_L{L}.json").write_text(
            json.dumps([{k: v for k, v in r.items() if k != "alpha_rational_220bit"} for r in summary], indent=2)
        )

    if summary:
        print("\n=== SUMMARY ===")
        for r in summary:
            print(f"  {r['tag']:20s} ({r['delta_sigma']}, {r['delta_eps']}): {r['verdict']:10s} [{r['terminate_reason']}] ({r.get('solve_seconds', 0)}s)")


if __name__ == "__main__":
    main()
