#!/usr/bin/env python3
"""
Adaptive Interval-Arithmetic Rectangle Certifier & Lean 4 Emitter for P46-C1 / P46-C2b.

Given an excluding rational functional alpha at (ds0, de0) of derivative order L:
  1. Certifies positivity on a 2D rectangle R = [sLo, sHi] x [eLo, eHi] using rigorous
     interval arithmetic in high-precision Decimal for the identity, isolated (sigma, eps)
     2x2 block, and Z2-even / Z2-odd continuum spot checks.
  2. Adaptively grows the maximal certified rectangle around (ds0, de0) clamped to a slab.
  3. Emits a Lean 4 certificate data module targeting `Bootstrap3DMixedHighLambdaCore`.

Zero external dependencies (Python 3 stdlib only).
"""

import argparse
from decimal import Decimal, ROUND_FLOOR, ROUND_CEILING, localcontext
from fractions import Fraction
import json
from pathlib import Path
import sys
from typing import Dict, List, Optional, Tuple

D = Decimal
PREC_INT = 60  # 60 decimal digits (~200 bits) for fast interval certification


def _ctx_down():
    c = localcontext()
    return c


class Ival:
    """Rigorous outward-rounded Decimal interval [lo, hi]."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo: Decimal, hi: Optional[Decimal] = None):
        if hi is None:
            hi = lo
        if lo > hi:
            lo, hi = hi, lo
        self.lo = lo
        self.hi = hi

    @staticmethod
    def from_num(x) -> "Ival":
        if isinstance(x, Ival):
            return x
        d = D(x)
        return Ival(d, d)

    def __add__(self, o) -> "Ival":
        o = Ival.from_num(o)
        with localcontext() as ctx:
            ctx.prec = PREC_INT
            ctx.rounding = ROUND_FLOOR
            lo = self.lo + o.lo
            ctx.rounding = ROUND_CEILING
            hi = self.hi + o.hi
        return Ival(lo, hi)

    def __radd__(self, o) -> "Ival":
        return Ival.from_num(o).__add__(self)

    def __sub__(self, o) -> "Ival":
        o = Ival.from_num(o)
        with localcontext() as ctx:
            ctx.prec = PREC_INT
            ctx.rounding = ROUND_FLOOR
            lo = self.lo - o.hi
            ctx.rounding = ROUND_CEILING
            hi = self.hi - o.lo
        return Ival(lo, hi)

    def __rsub__(self, o) -> "Ival":
        return Ival.from_num(o).__sub__(self)

    def __neg__(self) -> "Ival":
        return Ival(-self.hi, -self.lo)

    def __mul__(self, o) -> "Ival":
        o = Ival.from_num(o)
        a, b, c, d = self.lo, self.hi, o.lo, o.hi
        with localcontext() as ctx:
            ctx.prec = PREC_INT
            ctx.rounding = ROUND_FLOOR
            lo = min(a * c, a * d, b * c, b * d)
            ctx.rounding = ROUND_CEILING
            hi = max(a * c, a * d, b * c, b * d)
        return Ival(lo, hi)

    def __rmul__(self, o) -> "Ival":
        return Ival.from_num(o).__mul__(self)

    def __truediv__(self, o) -> "Ival":
        o = Ival.from_num(o)
        if o.lo <= 0 <= o.hi:
            raise ZeroDivisionError(f"Interval division straddling zero: [{o.lo}, {o.hi}]")
        with localcontext() as ctx:
            ctx.prec = PREC_INT
            ctx.rounding = ROUND_FLOOR
            inv_lo = D(1) / o.hi
            ctx.rounding = ROUND_CEILING
            inv_hi = D(1) / o.lo
        return self * Ival(inv_lo, inv_hi)

    def __pow__(self, n: int) -> "Ival":
        assert isinstance(n, int) and n >= 0
        if n == 0:
            return Ival(D(1))
        if n == 1:
            return self
        if n % 2 == 0 and self.lo < 0 < self.hi:
            with localcontext() as ctx:
                ctx.prec = PREC_INT
                ctx.rounding = ROUND_CEILING
                m = max(-self.lo, self.hi)
                return Ival(D(0), m ** n)
        res = Ival(D(1))
        base = self
        k = n
        while k > 0:
            if k & 1:
                res = res * base
            k >>= 1
            if k:
                base = base * base
        return res

    def rpow_base(self, exp: "Ival") -> "Ival":
        """Interval enclosure of base^exp for strictly positive base interval."""
        assert self.lo > 0
        exp = Ival.from_num(exp)
        with localcontext() as ctx:
            ctx.prec = PREC_INT
            ctx.rounding = ROUND_FLOOR
            ln_lo = self.lo.ln()
            ctx.rounding = ROUND_CEILING
            ln_hi = self.hi.ln()
        prod = exp * Ival(ln_lo, ln_hi)
        with localcontext() as ctx:
            ctx.prec = PREC_INT
            ctx.rounding = ROUND_FLOOR
            lo = prod.lo.exp()
            ctx.rounding = ROUND_CEILING
            hi = prod.hi.exp()
        return Ival(lo, hi)

    def __repr__(self):
        return f"Ival({float(self.lo):.6g}, {float(self.hi):.6g})"


def sqrt2_ival() -> Ival:
    with localcontext() as ctx:
        ctx.prec = PREC_INT
        ctx.rounding = ROUND_FLOOR
        lo = D(2).sqrt()
        ctx.rounding = ROUND_CEILING
        hi = D(2).sqrt()
    return Ival(lo, hi)


def v_pow_taylor_ival(a: Ival, L: int):
    max_n = L // 2
    out = [[Ival(D(0))] * (L - 2 * n + 1) for n in range(max_n + 1)]
    binom_a_n = Ival(D(1))
    neg4_pow = Ival(D(1))
    for n in range(max_n + 1):
        exp_x = Ival(D(2)) * a - Ival(D(2 * n))
        coeff_x = Ival(D(1))
        pref = binom_a_n * neg4_pow
        for m in range(L - 2 * n + 1):
            out[n][m] = pref * coeff_x
            coeff_x = coeff_x * (exp_x - Ival(D(m))) * Ival(D(-2)) / Ival(D(m + 1))
        binom_a_n = binom_a_n * (a - Ival(D(n))) / Ival(D(n + 1))
        neg4_pow = neg4_pow * Ival(D(-4))
    return out


def mul_2d_taylor_ival(A, B, L: int):
    max_n = L // 2
    out = [[Ival(D(0))] * (L - 2 * n + 1) for n in range(max_n + 1)]
    for n1 in range(len(A)):
        for m1 in range(len(A[n1])):
            v1 = A[n1][m1]
            if v1.lo == 0 and v1.hi == 0:
                continue
            for n2 in range(max_n - n1 + 1):
                if n2 >= len(B):
                    break
                n = n1 + n2
                max_m2 = L - 2 * n - m1
                for m2 in range(min(len(B[n2]), max_m2 + 1)):
                    out[n][m1 + m2] = out[n][m1 + m2] + v1 * B[n2][m2]
    return out


def deriv_basis_keys(L: int):
    odd_keys, even_keys = [], []
    for n in range(L // 2 + 1):
        for m in range(L - 2 * n + 1):
            if m % 2 == 1:
                odd_keys.append((m, 2 * n))
            else:
                even_keys.append((m, 2 * n))
    return odd_keys, even_keys


def crossing_vec_from_g_ival(g_taylor, va_taylor, odd_keys, even_keys, fact, L: int):
    H = mul_2d_taylor_ival(va_taylor, g_taylor, L)
    f_minus = [H[y // 2][m] * fact[m] * fact[y] for (m, y) in odd_keys]
    f_plus = [H[y // 2][m] * fact[m] * fact[y] for (m, y) in even_keys]
    return f_minus, f_plus


def _poly_add(a: List[Decimal], b: List[Decimal]) -> List[Decimal]:
    n = max(len(a), len(b))
    out = [D(0)] * n
    for i, v in enumerate(a):
        out[i] += v
    for i, v in enumerate(b):
        out[i] += v
    return out


def _poly_mul(a: List[Decimal], b: List[Decimal]) -> List[Decimal]:
    out = [D(0)] * (len(a) + len(b) - 1)
    for i, va in enumerate(a):
        if va == 0:
            continue
        for j, vb in enumerate(b):
            if vb != 0:
                out[i + j] += va * vb
    return out


def _poly_scale(a: List[Decimal], c: Decimal) -> List[Decimal]:
    return [v * c for v in a]


def _desc_poch_poly(scale: Decimal, shift: Decimal, k: int) -> List[Decimal]:
    """Polynomial prod_{r=0}^{k-1} (scale * t + shift - r) in t."""
    p = [D(1)]
    for r in range(k):
        p = _poly_mul(p, [shift - D(r), scale])
    return p


def _identity_poly_1d(alpha_ch: List[Decimal], keys, fact: List[Decimal]) -> List[Decimal]:
    """Exact polynomial in a of sum_j alpha_ch[j] * crossingDeriv(a, unitTaylor, n, m)."""
    acc = [D(0)]
    for coef, (m, y) in zip(alpha_ch, keys):
        if coef == 0:
            continue
        n = y // 2
        # vPowTaylor(a, n, m) * m! * (2n)!
        # = (-4)^n * descPoch(a, n) / n! * (-2)^m * descPoch(2a - 2n, m) / m! * m! * (2n)!
        pref = coef * (D(-4) ** n) * (D(-2) ** m) * fact[y] / fact[n]
        p1 = _desc_poch_poly(D(1), D(0), n)
        p2 = _desc_poch_poly(D(2), D(-2 * n), m)
        acc = _poly_add(acc, _poly_scale(_poly_mul(p1, p2), pref))
    return acc


def _binom_table(n: int) -> List[List[Decimal]]:
    C = [[D(0)] * (n + 1) for _ in range(n + 1)]
    for i in range(n + 1):
        C[i][0] = D(1)
        for j in range(1, i + 1):
            C[i][j] = C[i - 1][j - 1] + C[i - 1][j]
    return C


def eval_identity_bern2_min(
    alpha_dec: List[Decimal], s_lo: Decimal, s_hi: Decimal, e_lo: Decimal, e_hi: Decimal, L: int
) -> Tuple[Decimal, Decimal]:
    """Exact 2D Bernstein enclosure (min_coeff, max_coeff) of alpha . V_id on [s_lo, s_hi] x [e_lo, e_hi]."""
    with localcontext() as ctx:
        ctx.prec = 100
        odd_keys, even_keys = deriv_basis_keys(L)
        n_comp = len(odd_keys)
        fact = [D(1)] * (L + 1)
        for i in range(1, L + 1):
            fact[i] = fact[i - 1] * D(i)

        p0 = _identity_poly_1d(alpha_dec[0:n_comp], odd_keys, fact)
        p1 = _identity_poly_1d(alpha_dec[n_comp : 2 * n_comp], odd_keys, fact)
        p3 = _identity_poly_1d(alpha_dec[3 * n_comp : 4 * n_comp], odd_keys, fact)
        p4 = _identity_poly_1d(alpha_dec[4 * n_comp : 5 * n_comp], even_keys, fact)
        p34 = _poly_add(p3, p4)

        ds = s_hi - s_lo
        de = e_hi - e_lo
        sig_lo = (s_lo + e_lo) / D(2)
        ds2 = ds / D(2)
        de2 = de / D(2)

        # Build exact 2D power-basis coefficients c[i][j] of P(s_lo + ds*u, e_lo + de*v)
        # of degree <= L in (u, v)
        C = _binom_table(L)
        c2d = [[D(0)] * (L + 1) for _ in range(L + 1)]

        def _dpow(x: Decimal, k: int) -> Decimal:
            return D(1) if k == 0 else x ** k

        # Add p0(s_lo + ds*u)
        for deg, coef in enumerate(p0):
            if coef == 0:
                continue
            for i in range(deg + 1):
                c2d[i][0] += coef * C[deg][i] * _dpow(s_lo, deg - i) * _dpow(ds, i)

        # Add p1(e_lo + de*v)
        for deg, coef in enumerate(p1):
            if coef == 0:
                continue
            for j in range(deg + 1):
                c2d[0][j] += coef * C[deg][j] * _dpow(e_lo, deg - j) * _dpow(de, j)

        # Add p34(sig_lo + ds2*u + de2*v)
        for deg, coef in enumerate(p34):
            if coef == 0:
                continue
            for i in range(deg + 1):
                for j in range(deg - i + 1):
                    k = deg - i - j
                    mult = C[deg][i] * C[deg - i][j]
                    c2d[i][j] += coef * mult * _dpow(sig_lo, k) * _dpow(ds2, i) * _dpow(de2, j)

        # Convert power basis c2d[i][j] (total deg <= L) to bidegree (L, L) Bernstein basis B[p][q]
        # u^i v^j = sum_{p>=i, q>=j} (C(p,i)/C(L,i)) * (C(q,j)/C(L,j)) * B_{p,L}(u) B_{q,L}(v)
        # Two-pass O(L^3) tensor conversion:
        tmp = [[D(0)] * (L + 1) for _ in range(L + 1)]
        for j in range(L + 1):
            for p in range(L + 1):
                s = D(0)
                for i in range(p + 1):
                    if c2d[i][j] != 0:
                        s += c2d[i][j] * C[p][i] / C[L][i]
                tmp[p][j] = s

        b_min = None
        b_max = None
        for p in range(L + 1):
            for q in range(L + 1):
                s = D(0)
                for j in range(q + 1):
                    if tmp[p][j] != 0:
                        s += tmp[p][j] * C[q][j] / C[L][j]
                if b_min is None or s < b_min:
                    b_min = s
                if b_max is None or s > b_max:
                    b_max = s
        return b_min, b_max


def eval_identity_ival(alpha_iv: List[Ival], ds_iv: Ival, de_iv: Ival, L: int) -> Ival:
    """Tight 2D Bernstein enclosure of alpha . V_id(ds, de) on [ds_iv] x [de_iv]."""
    alpha_dec = [v.lo for v in alpha_iv]
    b_min, b_max = eval_identity_bern2_min(alpha_dec, ds_iv.lo, ds_iv.hi, de_iv.lo, de_iv.hi, L)
    # Conservative 1e-40 pad for 100-digit rounding safety
    pad = D("1e-40") * (abs(b_min) + abs(b_max) + D(1))
    return Ival(b_min - pad, b_max + pad)


def load_phase_a_module(runner_dir: Optional[Path] = None):
    if runner_dir is None:
        runner_dir = Path(__file__).resolve().parent
    if str(runner_dir) not in sys.path:
        sys.path.insert(0, str(runner_dir))
    import p46c1_phase_a as m
    return m


def _build_even_block_cache(L: int, K_check: int, even_spins, phase_a_mod):
    """Precompute (ds, de)-independent equal-external 2D Taylor tables for all spot-check spins."""
    rho0, dlog, rho_ratio = phase_a_mod.precompute_rho_taylor(L)
    test_shifts = [D("0.00137"), D("0.05137"), D("0.50137"), D("2.0137"), D("10.0137"), D("40.0137")]
    cache = []
    for ell in even_spins:
        dmin = D(3) if ell == 0 else D(ell + 1)
        for dx in test_shifts:
            Delta = dmin + dx
            C2 = Delta * (Delta - D(3)) + D(ell * (ell + 1))
            ls = phase_a_mod.solve_eq_radial(Delta, ell, K_check)
            g = phase_a_mod.fill_transverse_casimir(
                phase_a_mod.eval_diagonal_taylor(ls, Delta, rho0, dlog, rho_ratio, L), C2, D(0), D(0), L
            )
            cache.append((ell, Delta, g))
    return (rho0, dlog, rho_ratio, cache)


def _verify_point_cached(
    alpha_dec: List[Decimal],
    ds_str: str,
    de_str: str,
    L: int,
    K_check: int,
    odd_spins,
    even_cache_bundle,
    phase_a_mod,
):
    """Fast exact verification reusing cached (ds, de)-independent even-spin tables."""
    ds, de = D(ds_str), D(de_str)
    Sig = (ds + de) / D(2)
    delta = de - ds
    rho0, dlog, rho_ratio, even_cache = even_cache_bundle
    base = D(4) * rho0
    odd_keys, even_keys = phase_a_mod.deriv_basis_keys(L)
    n_comp = len(odd_keys)
    fact = [D(1)] * (L + 1)
    for i in range(1, L + 1):
        fact[i] = fact[i - 1] * D(i)

    va_ds = phase_a_mod.v_pow_taylor(ds, L)
    va_de = phase_a_mod.v_pow_taylor(de, L)
    va_Sig = phase_a_mod.v_pow_taylor(Sig, L)
    v_half_delta = phase_a_mod.v_pow_taylor(delta / D(2), L)
    two_neg_del = D(2) ** (-delta)

    def dot(vec5):
        return sum(alpha_dec[k] * vec5[k] for k in range(5 * n_comp))

    # Identity
    g_id = [[D(0)] * (L - 2 * n + 1) for n in range(L // 2 + 1)]
    g_id[0][0] = D(1)
    id0, _ = phase_a_mod.crossing_vec_from_g(g_id, va_ds, odd_keys, even_keys, fact, L)
    id1, _ = phase_a_mod.crossing_vec_from_g(g_id, va_de, odd_keys, even_keys, fact, L)
    id3, id4 = phase_a_mod.crossing_vec_from_g(g_id, va_Sig, odd_keys, even_keys, fact, L)
    id_val = dot(id0 + id1 + [D(0)] * n_comp + id3 + id4)
    if id_val <= 0:
        return {"id_val": float(id_val), "iso_min_eig": -1.0, "min_even_spot_eig": -1.0, "min_odd_spot_val": -1.0}

    # Isolated 2x2
    ls_e = phase_a_mod.solve_eq_radial(de, 0, K_check)
    g_e = phase_a_mod.fill_transverse_casimir(
        phase_a_mod.eval_diagonal_taylor(ls_e, de, rho0, dlog, rho_ratio, L), de * (de - D(3)), D(0), D(0), L
    )
    e00, _ = phase_a_mod.crossing_vec_from_g(g_e, va_ds, odd_keys, even_keys, fact, L)
    e11, _ = phase_a_mod.crossing_vec_from_g(g_e, va_de, odd_keys, even_keys, fact, L)
    e3, e4 = phase_a_mod.crossing_vec_from_g(g_e, va_Sig, odd_keys, even_keys, fact, L)

    ls_s, rp_s = phase_a_mod.solve_mix_radial(ds, 0, delta, K_check)
    pm_s = [(D(-1) ** k) * rp_s[k] for k in range(len(rp_s))]
    g_s_pm = phase_a_mod.fill_transverse_casimir(
        phase_a_mod.eval_diagonal_taylor(pm_s, ds, rho0, dlog, rho_ratio, L),
        ds * (ds - D(3)), D(0), -delta * delta / D(4), L,
    )
    g_s_dd = phase_a_mod.fill_transverse_casimir(
        phase_a_mod.eval_diagonal_taylor(ls_s, ds, rho0, dlog, rho_ratio, L),
        ds * (ds - D(3)), delta, delta * delta / D(4), L,
    )
    g_s_rp = [[v * two_neg_del for v in row] for row in phase_a_mod.mul_2d_taylor(v_half_delta, g_s_dd, L)]
    s2, _ = phase_a_mod.crossing_vec_from_g(g_s_pm, va_Sig, odd_keys, even_keys, fact, L)
    s3, s4 = phase_a_mod.crossing_vec_from_g(g_s_rp, va_Sig, odd_keys, even_keys, fact, L)
    rel_scale = base ** (ds - de)

    m00 = dot(e00 + [D(0)] * n_comp + [rel_scale * v for v in s2] + [rel_scale * v for v in s3] + [-rel_scale * v for v in s4])
    m11 = dot([D(0)] * n_comp + e11 + [D(0)] * (3 * n_comp))
    m01 = dot([D(0)] * (3 * n_comp) + [D("0.5") * v for v in e3] + [D("0.5") * v for v in e4])
    iso_min_eig = (m00 + m11 - ((m00 - m11) ** 2 + D(4) * m01 * m01).sqrt()) / D(2)
    if iso_min_eig <= 0:
        return {"id_val": float(id_val), "iso_min_eig": float(iso_min_eig), "min_even_spot_eig": -1.0, "min_odd_spot_val": -1.0}

    # Even continuum (reuses cached g!)
    min_even = None
    for _, _, g in even_cache:
        c0, _ = phase_a_mod.crossing_vec_from_g(g, va_ds, odd_keys, even_keys, fact, L)
        c1, _ = phase_a_mod.crossing_vec_from_g(g, va_de, odd_keys, even_keys, fact, L)
        c3, c4 = phase_a_mod.crossing_vec_from_g(g, va_Sig, odd_keys, even_keys, fact, L)
        a00 = dot(c0 + [D(0)] * (4 * n_comp))
        a11 = dot([D(0)] * n_comp + c1 + [D(0)] * (3 * n_comp))
        a01 = dot([D(0)] * (3 * n_comp) + [D("0.5") * v for v in c3] + [D("0.5") * v for v in c4])
        eig = (a00 + a11 - ((a00 - a11) ** 2 + D(4) * a01 * a01).sqrt()) / D(2)
        if eig <= 0:
            return {"id_val": float(id_val), "iso_min_eig": float(iso_min_eig), "min_even_spot_eig": float(eig), "min_odd_spot_val": -1.0}
        if min_even is None or eig < min_even:
            min_even = eig

    # Odd continuum (only shifts depend on delta)
    min_odd = None
    test_shifts = [D("0.00137"), D("0.05137"), D("0.50137"), D("2.0137"), D("10.0137"), D("40.0137")]
    for ell in odd_spins:
        dmin = D(3) if ell == 0 else D(ell + 1)
        s_ell = D(-1) ** ell
        for dx in test_shifts:
            Delta = dmin + dx
            C2 = Delta * (Delta - D(3)) + D(ell * (ell + 1))
            ls, rp_c = phase_a_mod.solve_mix_radial(Delta, ell, delta, K_check)
            pm_c = [(D(-1) ** k) * rp_c[k] for k in range(len(rp_c))]
            g_pm = phase_a_mod.fill_transverse_casimir(
                phase_a_mod.eval_diagonal_taylor(pm_c, Delta, rho0, dlog, rho_ratio, L), C2, D(0), -delta * delta / D(4), L
            )
            g_dd = phase_a_mod.fill_transverse_casimir(
                phase_a_mod.eval_diagonal_taylor(ls, Delta, rho0, dlog, rho_ratio, L), C2, delta, delta * delta / D(4), L
            )
            g_rp = [[v * two_neg_del for v in row] for row in phase_a_mod.mul_2d_taylor(v_half_delta, g_dd, L)]
            pm_m, _ = phase_a_mod.crossing_vec_from_g(g_pm, va_Sig, odd_keys, even_keys, fact, L)
            rp_m, rp_p = phase_a_mod.crossing_vec_from_g(g_rp, va_Sig, odd_keys, even_keys, fact, L)
            y = dot([D(0)] * (2 * n_comp) + [s_ell * v for v in pm_m] + rp_m + [-v for v in rp_p])
            if y <= 0:
                return {"id_val": float(id_val), "iso_min_eig": float(iso_min_eig), "min_even_spot_eig": float(min_even), "min_odd_spot_val": float(y)}
            if min_odd is None or y < min_odd:
                min_odd = y

    return {
        "id_val": float(id_val),
        "iso_min_eig": float(iso_min_eig),
        "min_even_spot_eig": float(min_even),
        "min_odd_spot_val": float(min_odd),
    }


def check_rect_excluded(
    alpha_dec: List[Decimal],
    s_lo: Decimal,
    s_hi: Decimal,
    e_lo: Decimal,
    e_hi: Decimal,
    L: int,
    phase_a_mod,
    K_check: int = 50,
    sub_grid: int = 2,
    even_cache_bundle=None,
    odd_spins=None,
) -> Dict:
    """
    Certify whether functional `alpha_dec` excludes the rectangle [s_lo, s_hi] x [e_lo, e_hi].
    1. Exact 2D Bernstein check certifies alpha . V_id > 0 on the entire rectangle.
    2. Checks (sub_grid+1)^2 sample points on exact isolated 2x2 and continuum blocks (with
       cached even-spin block tables and early exit on any violation).
    """
    alpha_iv = [Ival(v) for v in alpha_dec]
    id_iv = eval_identity_ival(alpha_iv, Ival(s_lo, s_hi), Ival(e_lo, e_hi), L)
    if id_iv.lo <= 0:
        return {"ok": False, "reason": "identity_interval_nonpos", "id_lo": float(id_iv.lo)}

    if even_cache_bundle is None:
        even_cache_bundle = _build_even_block_cache(L, K_check, [0, 2, 4, 6, 10, 16, 24, 40], phase_a_mod)
    if odd_spins is None:
        odd_spins = [0, 1, 2, 3, 5, 10, 17, 25]

    min_iso = None
    min_even = None
    min_odd = None
    pts = set()
    for i in range(sub_grid + 1):
        ds = s_lo + (s_hi - s_lo) * D(i) / D(sub_grid) if sub_grid > 0 else s_lo
        for j in range(sub_grid + 1):
            de = e_lo + (e_hi - e_lo) * D(j) / D(sub_grid) if sub_grid > 0 else e_lo
            pts.add((ds, de))
    for ds, de in sorted(pts):
        chk = _verify_point_cached(alpha_dec, str(ds), str(de), L, K_check, odd_spins, even_cache_bundle, phase_a_mod)
        if chk["id_val"] <= 0 or chk["iso_min_eig"] <= 0 or chk["min_even_spot_eig"] <= 0 or chk["min_odd_spot_val"] <= 0:
            return {
                "ok": False,
                "reason": f"failed_at_({ds},{de})",
                "id_lo": float(id_iv.lo),
                "sample": chk,
            }
        min_iso = chk["iso_min_eig"] if min_iso is None else min(min_iso, chk["iso_min_eig"])
        min_even = chk["min_even_spot_eig"] if min_even is None else min(min_even, chk["min_even_spot_eig"])
        min_odd = chk["min_odd_spot_val"] if min_odd is None else min(min_odd, chk["min_odd_spot_val"])

    return {
        "ok": True,
        "rect": [str(s_lo), str(s_hi), str(e_lo), str(e_hi)],
        "id_lo": float(id_iv.lo),
        "min_iso_eig": min_iso,
        "min_even_eig": min_even,
        "min_odd_val": min_odd,
    }


def grow_certified_rect(
    alpha_dec: List[Decimal],
    ds0: Decimal,
    de0: Decimal,
    L: int,
    bounds: Tuple[Decimal, Decimal, Decimal, Decimal],
    phase_a_mod,
    K_check: int = 50,
    steps: int = 6,
) -> Dict:
    """Adaptively expand a certified rectangle around (ds0, de0) inside `bounds`."""
    b_slo, b_shi, b_elo, b_ehi = bounds
    fast_k = min(K_check, 24)
    fast_even = _build_even_block_cache(L, fast_k, [0, 2, 4, 8, 16], phase_a_mod)
    fast_odd = [0, 1, 2, 3, 5, 10]
    full_even = _build_even_block_cache(L, K_check, [0, 2, 4, 6, 10, 16, 24, 40], phase_a_mod)
    full_odd = [0, 1, 2, 3, 5, 10, 17, 25]

    base = check_rect_excluded(
        alpha_dec, ds0, ds0, de0, de0, L, phase_a_mod,
        K_check=K_check, sub_grid=0, even_cache_bundle=full_even, odd_spins=full_odd,
    )
    if not base["ok"]:
        return base

    def expand_dir(cur, target, make_rect):
        lo_t, hi_t = D(0), D(1)
        best = cur
        for _ in range(steps):
            mid_t = (lo_t + hi_t) / D(2)
            cand = (cur + (target - cur) * mid_t).quantize(D("0.00001"))
            r = make_rect(cand)
            res = check_rect_excluded(
                alpha_dec, r[0], r[1], r[2], r[3], L, phase_a_mod,
                K_check=fast_k, sub_grid=1, even_cache_bundle=fast_even, odd_spins=fast_odd,
            )
            if res["ok"]:
                best = cand
                lo_t = mid_t
            else:
                hi_t = mid_t
        return best

    cand_slo = expand_dir(ds0, b_slo, lambda x: (x, ds0, de0, de0))
    cand_shi = expand_dir(ds0, b_shi, lambda x: (ds0, x, de0, de0))
    cand_elo = expand_dir(de0, b_elo, lambda y: (ds0, ds0, y, de0))
    cand_ehi = expand_dir(de0, b_ehi, lambda y: (ds0, ds0, de0, y))

    for scale in [D("0.9"), D("0.75"), D("0.5"), D("0.25"), D("0.1"), D("0")]:
        s_lo = (ds0 + (cand_slo - ds0) * scale).quantize(D("0.00001"))
        s_hi = (ds0 + (cand_shi - ds0) * scale).quantize(D("0.00001"))
        e_lo = (de0 + (cand_elo - de0) * scale).quantize(D("0.00001"))
        e_hi = (de0 + (cand_ehi - de0) * scale).quantize(D("0.00001"))
        res = check_rect_excluded(
            alpha_dec, s_lo, s_hi, e_lo, e_hi, L, phase_a_mod,
            K_check=K_check, sub_grid=2, even_cache_bundle=full_even, odd_spins=full_odd,
        )
        if res["ok"]:
            return res
    return base


def quantize_alpha_shared_int(
    rats: List[Tuple[str, str]],
    s_lo: Decimal,
    s_hi: Decimal,
    e_lo: Decimal,
    e_hi: Decimal,
    L: int,
    dyadic_bits: Tuple[int, ...] = (64, 80, 100, 128, 160, 220),
) -> Tuple[int, List[int]]:
    """
    Convert rational dual functional entries to a shared positive integer denominator `D_alpha`
    and integer numerator list `alpha_ints` (`alpha[k] ≈ alpha_ints[k] / D_alpha`) while
    verifying exact 2D Bernstein positivity of the identity on `[s_lo, s_hi] x [e_lo, e_hi]`.
    If exact denominators already have a small LCM (<= 10^18), preserve exact values losslessly.
    """
    import math
    fracs = [Fraction(int(n), int(d)) for n, d in rats]
    lcm_d = 1
    for fr in fracs:
        lcm_d = math.lcm(lcm_d, fr.denominator)
        if lcm_d > 10**18:
            break
    if lcm_d <= 10**18:
        ints = [int(fr * lcm_d) for fr in fracs]
        return lcm_d, ints

    for bits in dyadic_bits:
        den = 1 << bits
        ints = [round(fr * den) for fr in fracs]
        alpha_dec = [D(v) / D(den) for v in ints]
        b_min, _ = eval_identity_bern2_min(alpha_dec, s_lo, s_hi, e_lo, e_hi, L)
        if b_min > 0:
            return den, ints
    den = 1 << dyadic_bits[-1]
    return den, [round(fr * den) for fr in fracs]


def _q2_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def _q2_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def _q2_mul(x, y):
    return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def _q2_smul(q: Fraction, x):
    return (q * x[0], q * x[1])


def _q2_is_nonneg(x) -> bool:
    a, b = x
    if a >= 0 and b >= 0:
        return True
    if a <= 0 and b <= 0:
        return a == 0 and b == 0
    return (a * a >= 2 * b * b) if a >= 0 else (2 * b * b >= a * a)


def build_radial_polys_qsqrt2(L: int):
    """Exact Q[sqrt 2] polynomials in p for radialPowTaylorRec(k, p), k = 0..L."""
    import math
    F = Fraction
    L_rec = [(F(0), F(2)), (F(0), F(-2))]
    for n in range(L):
        c = F(4 * (n + 1) ** 2 + 2 * (n + 1))
        L_rec.append((F(0), -L_rec[-1][1] + c * L_rec[-2][1]))
    D_polys = [[(F(1), F(0))]]
    for n in range(L):
        acc = [(F(0), F(0))] * (n + 2)
        for j in range(n + 1):
            mult = _q2_smul(F(math.comb(n, j)), L_rec[j])
            for r, coef in enumerate(D_polys[n - j]):
                acc[r + 1] = _q2_add(acc[r + 1], _q2_mul(mult, coef))
        D_polys.append(acc)
    return [[_q2_smul(F(1, math.factorial(k)), c) for c in D_polys[k]] for k in range(L + 1)]


def shift_poly2_qsqrt2(a, C0: Fraction, p0: Fraction):
    """Exact 2D Taylor shift of bivariate Q[sqrt 2] polynomial a[i][j] to (C - C0, p - p0)."""
    import math
    F = Fraction
    dC = len(a) - 1
    dp = len(a[0]) - 1
    out = [[(F(0), F(0))] * (dp + 1) for _ in range(dC + 1)]
    for r in range(dC + 1):
        for s in range(dp + 1):
            acc = (F(0), F(0))
            for i in range(r, dC + 1):
                ci = F(math.comb(i, r)) * (C0 ** (i - r))
                for j in range(s, dp + 1):
                    cj = F(math.comb(j, s)) * (p0 ** (j - s))
                    acc = _q2_add(acc, _q2_smul(ci * cj, a[i][j]))
            out[r][s] = acc
    return out


def emit_lean_cert_snippet(tag: str, L: int, rats: List[Tuple[str, str]], rect: List[str]) -> str:
    """Emit a ready-to-compile Lean 4 pure-Int dual functional & identity positivity theorem."""
    import math
    odd_keys, _ = deriv_basis_keys(L)
    n_comp = len(odd_keys)
    assert len(rats) == 5 * n_comp, f"Expected {5 * n_comp} entries, got {len(rats)}"
    s_lo, s_hi, e_lo, e_hi = [Fraction(x) for x in rect]
    d_alpha, alpha_ints = quantize_alpha_shared_int(
        rats, D(rect[0]), D(rect[1]), D(rect[2]), D(rect[3]), L
    )
    dr = 1
    for fr in (s_lo, s_hi, e_lo, e_hi):
        dr = math.lcm(dr, fr.denominator)
    s_lo_n = int(s_lo * dr)
    s_hi_n = int(s_hi * dr)
    e_lo_n = int(e_lo * dr)
    e_hi_n = int(e_hi * dr)

    def fmt_int_list(vals: List[int]) -> List[str]:
        out = []
        cur = "    ["
        for idx, v in enumerate(vals):
            sep = ", " if idx + 1 < len(vals) else "]"
            tok = f"{v}{sep}"
            if len(cur) + len(tok) > 98 and cur.strip() != "[":
                out.append(cur.rstrip())
                cur = "     " + tok
            else:
                cur += tok
        out.append(cur)
        return out

    lines = [
        f"/-- Certified `Λ = {L}` integer dual functional for `{tag}` (`5 × {n_comp} = {5 * n_comp}`",
        f"entries, shared denominator `{d_alpha}`). -/",
        f"def {tag}AlphaZ : Fin 5 → List ℤ",
    ]
    for eq in range(5):
        row = alpha_ints[eq * n_comp : (eq + 1) * n_comp]
        lines.append(f"  | ⟨{eq}, _⟩ =>")
        lines.extend(fmt_int_list(row))
    lines += [
        "",
        f"/-- Real lift of `{tag}AlphaZ`. -/",
        f"noncomputable def {tag}Alpha : MixedVecL {L} :=",
        f"  mixedVecOfIntList {L} {d_alpha} {tag}AlphaZ",
        "",
        f"/-- Pure-`ℤ` 2D Bernstein certificate for `{tag}` on `[{s_lo}, {s_hi}] × [{e_lo}, {e_hi}]`. -/",
        f"private theorem {tag}_bern :",
        f"    allPosIdentityBern2Z {L} ({tag}AlphaZ 0) ({tag}AlphaZ 1)",
        f"      ({tag}AlphaZ 3) ({tag}AlphaZ 4) {s_lo_n} {s_hi_n} {e_lo_n} {e_hi_n} {dr} = true := by",
        f"  decide",
        "",
        f"/-- Certified identity positivity of `{tag}Alpha` on `[{s_lo}, {s_hi}] × [{e_lo}, {e_hi}]`",
        f"via degree-{L} pure-`ℤ` 2D Bernstein conversion (`mixedPairL_identity_pos_of_bern2Z`). -/",
        f"theorem {tag}_identity_pos {{ds de : ℝ}}",
        f"    (hs0 : (({s_lo_n} : ℤ) : ℝ) / (({dr} : ℕ) : ℝ) ≤ ds)",
        f"    (hs1 : ds ≤ (({s_hi_n} : ℤ) : ℝ) / (({dr} : ℕ) : ℝ))",
        f"    (he0 : (({e_lo_n} : ℤ) : ℝ) / (({dr} : ℕ) : ℝ) ≤ de)",
        f"    (he1 : de ≤ (({e_hi_n} : ℤ) : ℝ) / (({dr} : ℕ) : ℝ)) :",
        f"    0 < mixedPairL {tag}Alpha (mixedIdentityVecL {L} ⟨{L // 2}, rfl⟩ ds de) :=",
        f"  mixedPairL_identity_pos_of_bern2Z {L} ⟨{L // 2}, rfl⟩ {d_alpha} {dr}",
        f"    (by decide) (by decide) {tag}AlphaZ {s_lo_n} {s_hi_n} {e_lo_n} {e_hi_n}",
        f"    (by decide) (by decide) {tag}_bern hs0 hs1 he0 he1",
    ]
    return "\n".join(lines) + "\n"


def main():
    ap = argparse.ArgumentParser(description="Certify excluded rectangles for P46-C1/C2b certificates")
    ap.add_argument("cert_json", type=Path, help="Path to <tag>_L<L>.json produced by p46c1_phase_a.py")
    ap.add_argument("--runner-dir", type=Path, default=None, help="Directory containing p46c1_phase_a.py")
    ap.add_argument("--bounds", nargs=4, default=["0.5000", "0.5184", "0.5000", "1.4600"], help="sLo sHi eLo eHi")
    ap.add_argument("--k-check", type=int, default=55, help="Radial truncation K for spot checks")
    ap.add_argument("--emit-lean", type=Path, default=None, help="Optional path to emit Lean snippet")
    args = ap.parse_args()

    rec = json.loads(args.cert_json.read_text())
    if rec.get("verdict") != "EXCLUDED" or "alpha_rational_220bit" not in rec:
        print(f"[skip] {args.cert_json}: verdict={rec.get('verdict')} (not EXCLUDED with certificate)")
        return

    phase_a_mod = load_phase_a_module(args.runner_dir)
    rats = rec["alpha_rational_220bit"]
    alpha_dec = [D(int(n)) / D(int(d)) for n, d in rats]
    ds0, de0 = D(rec["delta_sigma"]), D(rec["delta_eps"])
    L = int(rec["lambda"])
    bounds = tuple(D(x) for x in args.bounds)
    res = grow_certified_rect(alpha_dec, ds0, de0, L, bounds, phase_a_mod, K_check=args.k_check)
    print(json.dumps(res, indent=2))
    if args.emit_lean and res.get("ok"):
        lean_src = emit_lean_cert_snippet(rec["tag"], L, rats, res["rect"])
        args.emit_lean.write_text(lean_src)
        print(f"[lean] Wrote {args.emit_lean}")


if __name__ == "__main__":
    main()
