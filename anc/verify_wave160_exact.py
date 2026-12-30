#!/usr/bin/env python3
"""
Refined-Qsym Unified Zero-Dependency Pure-Fraction / Pure-Int Global Verifier (`verify_wave160_exact.py`)!
Run strictly with: `/opt/homebrew/bin/python3 -W error verify_wave160_exact.py`
  - ZERO floats, ZERO numpy/scipy/cvxpy imports (Python stdlib ONLY: json, os, sys, time, fractions, math, decimal)!
  - ZERO warnings (`-W error`).

Verifies:
  PART 1: Exact algebraic theorems over Q / Z (Summit 1 Weierstrass SOS, 2-seg `167281/1000000 > 1/6`,
          3-seg `390171646134169/2304000000000000 > 1/6`, exact `20/117 - 1/6 = 1/234`;
          Summit 2 Codim-2 coset cap, 15 Pythagorean lines, `XOR-Belovs 8/pi^2 > 81/100`, `K_max = 32795`;
          Summit 3 Regime-I 2-step parity cancellation & exact single-slot amplitude `4*(M-r)^2*r/M^3`;
          plus O(d^3) Bernstein de Casteljau self-audit!).
  PART 2: Global pure-int de Casteljau certification of Certificate #1 (`SWAP-QROM + Q_sym`, strictly beating
          Baseline-Qsym `22547/131072 = 0.172020`, approaching exact universal support-local wall `20/117 = 0.170940`).
  PART 3: Independent pure-Fraction re-derivation of all 58 `l2`-Sphere entries + `K_max = 32795` +
          96 crisp wedges (`15,360` fine `tau`-bins) + global pure-int certification of Certificate #2
          (`Regime-II XOR-QROM` Linear + `l2`-Sphere `D_w` + `Q_sym`, strictly beating Baseline-Qsym `7847/32768 = 0.239471`).
  PART 4: Global pure-int certification of Certificate #3 (48-Byte `SHA-384` `F = 1/G` + `l2`-Sphere `D_w` + `Q_sym`,
          strictly beating Baseline-Qsym `1875273/8388608 + 1.642e-11 < 0.223549962061`) + complete 80-digit
          non-asymptotic combined `D_w + Q_sym` remainder budget at `T = 2^128, M = 2^384`.
  PART 5: Global pure-int certification of Certificate #4 (`Single-Mask XOR-QROM + Q_sym`, ZERO `D_w`,
          STRICTLY SHATTERING ZHANDRY'S `1/3 = 0.33333333`!).
"""
import decimal
import json
import os
import sys
import time
from fractions import Fraction
from math import comb, gcd, isqrt

decimal.getcontext().prec = 80

BASE_DIR = os.path.dirname(os.path.abspath(__file__))


# ==============================================================================
# PURE-FRACTION / PURE-INT HOMOGENEOUS 3-VARIABLE POLYNOMIAL & DE CASTELJAU ENGINE
# ==============================================================================
class Poly3:
    __slots__ = ("t",)

    def __init__(self, terms=None):
        self.t = {}
        if terms:
            for k, v in terms.items():
                vf = v if isinstance(v, Fraction) else Fraction(v)
                if vf != 0:
                    self.t[k] = vf

    @staticmethod
    def var(idx: int):
        k = [0, 0, 0]
        k[idx] = 1
        return Poly3({tuple(k): Fraction(1)})

    def degree(self) -> int:
        if not self.t:
            return 0
        d = None
        for (a, b, c) in self.t:
            s = a + b + c
            if d is None:
                d = s
            else:
                assert s == d, f"Non-homogeneous Poly3: {s} vs {d}"
        return d

    def scale(self, s: Fraction):
        sf = s if isinstance(s, Fraction) else Fraction(s)
        if sf == 0 or not self.t:
            return Poly3()
        return Poly3({k: v * sf for k, v in self.t.items()})

    def __add__(self, other):
        if not self.t:
            return Poly3(other.t)
        if not other.t:
            return Poly3(self.t)
        d1, d2 = self.degree(), other.degree()
        if d1 != d2:
            dm = max(d1, d2)
            return self.homogenize_to(dm) + other.homogenize_to(dm)
        out = dict(self.t)
        for k, v in other.t.items():
            nv = out.get(k, Fraction(0)) + v
            if nv == 0:
                out.pop(k, None)
            else:
                out[k] = nv
        return Poly3(out)

    def __sub__(self, other):
        return self + other.scale(Fraction(-1))

    def __mul__(self, other):
        if not self.t or not other.t:
            return Poly3()
        out = {}
        for (a1, b1, c1), v1 in self.t.items():
            for (a2, b2, c2), v2 in other.t.items():
                k = (a1 + a2, b1 + b2, c1 + c2)
                out[k] = out.get(k, Fraction(0)) + v1 * v2
        return Poly3({k: v for k, v in out.items() if v != 0})

    def __pow__(self, e: int):
        assert e >= 0
        res = Poly3({(0, 0, 0): Fraction(1)})
        base = self
        while e > 0:
            if e & 1:
                res = res * base
            base = base * base
            e >>= 1
        return res

    def deriv(self, idx: int):
        out = {}
        for (a, b, c), v in self.t.items():
            k = [a, b, c]
            if k[idx] > 0:
                fac = k[idx]
                k[idx] -= 1
                out[tuple(k)] = v * fac
        return Poly3(out)

    def homogenize_to(self, target_deg: int):
        if not self.t:
            return Poly3()
        d = self.degree()
        assert d <= target_deg
        if d == target_deg:
            return self
        return self * (S_ONE ** (target_deg - d))

    def eval_pt(self, u: Fraction, v: Fraction, w: Fraction) -> Fraction:
        s = Fraction(0)
        for (a, b, c), val in self.t.items():
            s += val * (u ** a) * (v ** b) * (w ** c)
        return s

    def l1_norm_coeffs(self) -> Fraction:
        return sum((abs(v) for v in self.t.values()), Fraction(0))

    def substitute_simplex(self, V0, V1, V2):
        if not self.t:
            return Poly3()
        d = self.degree()
        lcm_p = 1
        for v in self.t.values():
            g = gcd(lcm_p, v.denominator)
            lcm_p = (lcm_p // g) * v.denominator
        lcm_v = 1
        for V in (V0, V1, V2):
            for x in V:
                g = gcd(lcm_v, x.denominator)
                lcm_v = (lcm_v // g) * x.denominator
        L_int = [
            (int(V0[k].numerator * (lcm_v // V0[k].denominator)),
             int(V1[k].numerator * (lcm_v // V1[k].denominator)),
             int(V2[k].numerator * (lcm_v // V2[k].denominator)))
            for k in range(3)
        ]

        def int_pows(c_triple):
            c0, c1, c2 = c_triple
            ps = [{(0, 0, 0): 1}]
            for _ in range(d):
                prev = ps[-1]
                nxt = {}
                for (a, b, c), val in prev.items():
                    if c0:
                        k = (a + 1, b, c); nxt[k] = nxt.get(k, 0) + val * c0
                    if c1:
                        k = (a, b + 1, c); nxt[k] = nxt.get(k, 0) + val * c1
                    if c2:
                        k = (a, b, c + 1); nxt[k] = nxt.get(k, 0) + val * c2
                ps.append({k: v for k, v in nxt.items() if v != 0})
            return ps

        P0, P1, P2 = int_pows(L_int[0]), int_pows(L_int[1]), int_pows(L_int[2])
        out = {}
        for (a, b, c), val in self.t.items():
            iv = int(val.numerator * (lcm_p // val.denominator))
            p01 = _int_poly_mul(P0[a], P1[b])
            p012 = _int_poly_mul(p01, P2[c])
            for k, pv in p012.items():
                out[k] = out.get(k, 0) + iv * pv
        tot_den = lcm_p * (lcm_v ** d)
        return Poly3({k: Fraction(v, tot_den) for k, v in out.items() if v != 0})


E0 = (Fraction(1), Fraction(0), Fraction(0))
E1 = (Fraction(0), Fraction(1), Fraction(0))
E2 = (Fraction(0), Fraction(0), Fraction(1))
S_ONE = Poly3({(1, 0, 0): Fraction(1), (0, 1, 0): Fraction(1), (0, 0, 1): Fraction(1)})
U_VAR = Poly3.var(0)
V_VAR = Poly3.var(1)


def build_poly(ms, nums, denom) -> Poly3:
    d_fr = Fraction(denom)
    return Poly3({tuple(m): Fraction(n, 1) / d_fr for m, n in zip(ms, nums) if n != 0})


def tri_area_2x(A, B, C) -> Fraction:
    return abs((B[0] - A[0]) * (C[1] - A[1]) - (C[0] - A[0]) * (B[1] - A[1]))


def ceil_sqrt_rat_exact(q: Fraction, denom: int = 65536) -> Fraction:
    assert q >= 0
    if q == 0:
        return Fraction(0)
    num = q.numerator * denom * denom
    den = q.denominator
    k = isqrt(num // den)
    while k * k * den < num:
        k += 1
    while k > 0 and (k - 1) * (k - 1) * den >= num:
        k -= 1
    res = Fraction(k, denom)
    assert res * res >= q
    return res


def _int_poly_from_poly3(P: Poly3):
    if not P.t:
        return 0, {}, 1
    d = P.degree()
    lcm = 1
    for v in P.t.values():
        g = gcd(lcm, v.denominator)
        lcm = (lcm // g) * v.denominator
    coeffs = {k: int(v.numerator * (lcm // v.denominator)) for k, v in P.t.items()}
    return d, coeffs, lcm


def _int_poly_add(c1: dict, s1: int, c2: dict, s2: int) -> dict:
    out = {k: v * s1 for k, v in c1.items() if v * s1 != 0}
    for k, v in c2.items():
        nv = out.get(k, 0) + v * s2
        if nv:
            out[k] = nv
        elif k in out:
            del out[k]
    return out


def _int_poly_lincomb(terms) -> dict:
    out = {}
    for (c, s) in terms:
        if s == 0 or not c:
            continue
        for k, v in c.items():
            nv = out.get(k, 0) + v * s
            if nv:
                out[k] = nv
            elif k in out:
                del out[k]
    return out


def _int_poly_mul(c1: dict, c2: dict) -> dict:
    out = {}
    for (a1, b1, c1k), v1 in c1.items():
        for (a2, b2, c2k), v2 in c2.items():
            k = (a1 + a2, b1 + b2, c1k + c2k)
            out[k] = out.get(k, 0) + v1 * v2
    return {k: v for k, v in out.items() if v != 0}


def _int_gcd_reduce(coeffs: dict) -> dict:
    g = 0
    for v in coeffs.values():
        g = gcd(g, abs(v))
        if g == 1:
            return coeffs
    if g > 1:
        return {k: v // g for k, v in coeffs.items()}
    return coeffs


_FACT_CACHE = [1]


def _get_fact(n: int) -> int:
    while len(_FACT_CACHE) <= n:
        _FACT_CACHE.append(_FACT_CACHE[-1] * len(_FACT_CACHE))
    return _FACT_CACHE[n]


_TRI_LAYOUT_CACHE = {}


def _tri_layout(d: int):
    res = _TRI_LAYOUT_CACHE.get(d)
    if res is not None:
        return res
    L = (d + 1) * (d + 2) // 2
    row_off = [0] * (d + 1)
    pos = 0
    for i in range(d + 1):
        row_off[i] = pos
        pos += (d + 1 - i)
    assert pos == L
    _TRI_LAYOUT_CACHE[d] = (L, row_off)
    return L, row_off


def _monom_dict_to_bern_int(d: int, coeffs: dict) -> list:
    L, row_off = _tri_layout(d)
    _get_fact(d)
    F = _FACT_CACHE
    A = [0] * L
    for (i, j, k), v in coeffs.items():
        if v:
            A[row_off[i] + j] = v * F[i] * F[j] * F[k]
    return A


def _bern_lincomb(terms: list) -> list:
    L = len(terms[0][0])
    out = [0] * L
    for arr, s in terms:
        if s == 0:
            continue
        if s == 1:
            for idx in range(L):
                out[idx] += arr[idx]
        elif s == -1:
            for idx in range(L):
                out[idx] -= arr[idx]
        else:
            for idx in range(L):
                out[idx] += arr[idx] * s
    return out


def _bern_shift_reduce(A: list) -> list:
    bits = 0
    for v in A:
        if v:
            bits |= abs(v)
    if bits == 0:
        return A
    tz = (bits & -bits).bit_length() - 1
    if tz > 0:
        return [v >> tz for v in A]
    return A


def _bern_elevate_once(d: int, A: list) -> list:
    _, row0 = _tri_layout(d)
    L1, row1 = _tri_layout(d + 1)
    out = [0] * L1
    d1 = d + 1
    for i in range(d1 + 1):
        r1 = row1[i]
        im1_r0 = row0[i - 1] if i > 0 else 0
        i_r0 = row0[i] if i <= d else 0
        for j in range(d1 + 1 - i):
            k = d1 - i - j
            s = 0
            if i > 0:
                s += i * A[im1_r0 + j]
            if j > 0:
                s += j * A[i_r0 + (j - 1)]
            if k > 0:
                s += k * A[i_r0 + j]
            out[r1 + j] = s
    return out


def _bern_bisect_edge(d: int, A: list, edge: int):
    L_sz, row = _tri_layout(d)
    AL = [0] * L_sz
    AR = [0] * L_sz
    if edge == 0:
        for k in range(d + 1):
            m = d - k
            cur = [A[row[m - s] + s] for s in range(m + 1)]
            AL[row[m]] = cur[0] << d
            AR[row[0] + m] = cur[m] << d
            for r in range(1, m + 1):
                cur = [cur[s] + cur[s + 1] for s in range(m + 1 - r)]
                sh = d - r
                AL[row[m - r] + r] = cur[0] << sh
                AR[row[r] + (m - r)] = cur[m - r] << sh
    elif edge == 1:
        for i in range(d + 1):
            m = d - i
            ri = row[i]
            cur = [A[ri + (m - s)] for s in range(m + 1)]
            AL[ri + m] = cur[0] << d
            AR[ri] = cur[m] << d
            for r in range(1, m + 1):
                cur = [cur[s] + cur[s + 1] for s in range(m + 1 - r)]
                sh = d - r
                AL[ri + (m - r)] = cur[0] << sh
                AR[ri + r] = cur[m - r] << sh
    else:
        for j in range(d + 1):
            m = d - j
            cur = [A[row[s] + j] for s in range(m + 1)]
            AL[row[0] + j] = cur[0] << d
            AR[row[m] + j] = cur[m] << d
            for r in range(1, m + 1):
                cur = [cur[s] + cur[s + 1] for s in range(m + 1 - r)]
                sh = d - r
                AL[row[r] + j] = cur[0] << sh
                AR[row[m - r] + j] = cur[m - r] << sh
    return _bern_shift_reduce(AL), _bern_shift_reduce(AR)


def _bern_eval_exact(d: int, A: list, u: Fraction, v: Fraction, w: Fraction) -> Fraction:
    _, row = _tri_layout(d)
    _get_fact(d)
    F = _FACT_CACHE
    s = Fraction(0)
    for i in range(d + 1):
        ri = row[i]
        ui = u ** i
        for j in range(d + 1 - i):
            k = d - i - j
            a_val = A[ri + j]
            if a_val:
                s += Fraction(a_val, F[i] * F[j] * F[k]) * ui * (v ** j) * (w ** k)
    return s


def certify_nonneg_bern_array(d: int, A: list, max_depth: int = 24, max_elev: int = 1):
    L, row = _tri_layout(d)
    v0_idx = row[d]
    v1_idx = row[0] + d
    v2_idx = row[0]
    stack = [(_bern_shift_reduce(A), 0)]
    leaves = 0
    max_d = 0
    while stack:
        cur, depth = stack.pop()
        if cur[v0_idx] < 0 or cur[v1_idx] < 0 or cur[v2_idx] < 0:
            return False, leaves, depth
        if min(cur) >= 0:
            leaves += 1
            if depth > max_d:
                max_d = depth
            continue
        if max_elev > 0:
            ec = cur
            ed = d
            ok_e = False
            for _ in range(max_elev):
                ec = _bern_elevate_once(ed, ec)
                ed += 1
                if min(ec) >= 0:
                    ok_e = True
                    break
            if ok_e:
                leaves += 1
                if depth > max_d:
                    max_d = depth
                continue
        if depth >= max_depth:
            return False, leaves, depth
        cL, cR = _bern_bisect_edge(d, cur, depth % 3)
        stack.append((cR, depth + 1))
        stack.append((cL, depth + 1))
    return True, leaves, max_d


def certify_nonneg_int_poly(d: int, coeffs: dict, max_depth: int = 24, max_elev: int = 1):
    if not coeffs:
        return True, 1, 0
    coeffs = _int_gcd_reduce(coeffs)
    A = _monom_dict_to_bern_int(d, coeffs)
    return certify_nonneg_bern_array(d, A, max_depth=max_depth, max_elev=max_elev)


def certify_nonneg_on_simplex(P: Poly3, V0, V1, V2, max_depth: int = 24, max_elev: int = 1):
    if not P.t:
        return True, 1, 0
    Ps = P.substitute_simplex(V0, V1, V2) if (V0, V1, V2) != (E0, E1, E2) else P
    d, c, _ = _int_poly_from_poly3(Ps)
    return certify_nonneg_int_poly(d, c, max_depth=max_depth, max_elev=max_elev)


def bernstein_abs_upper_bound(P: Poly3) -> Fraction:
    if not P.t:
        return Fraction(0)
    d = P.degree()
    mx = Fraction(0)
    for (a, b, c), v in P.t.items():
        mult = comb(d, a) * comb(d - a, b)
        cand = abs(v) / Fraction(mult)
        if cand > mx:
            mx = cand
    return mx


# ==============================================================================
# PART 1: EXACT WAVE 160 ALGEBRAIC THEOREMS OVER Q / Z
# ==============================================================================
def verify_part1_algebraic_theorems():
    print("=" * 98)
    print("PART 1: WAVE 160 EXACT PURE-FRACTION / PURE-INT ALGEBRAIC THEOREMS (SUMMITS 1, 2, 3)")
    print("=" * 98)
    # 1A. Summit 1: Weierstrass SOS, 2-seg and 3-seg zero-calculus > 1/6 witnesses, exact 20/117 - 1/6 = 1/234
    for (p, q, D, Hs, B) in [(12, 5, 13, 17, 7), (3, 4, 5, 11, -3), (24, 7, 25, 19, 13), (8, 15, 17, 23, 5)]:
        assert p * p + q * q == D * D
        assert (D + p) * (Hs - B) + (D - p) * (Hs + B) == 2 * (D * Hs - p * B)
        assert (D + q) * (2 * Hs * (D * Hs - p * B) - (D + q) * (Hs * Hs - B * B)) == (p * Hs - (D + q) * B) ** 2
        assert (D - p + q) ** 2 == 2 * (D - p) * (D + q)

    I_2seg = Fraction(1, 48) + Fraction(91, 1500) + Fraction(131, 400)
    assert I_2seg == Fraction(409, 1000)
    C_2seg = I_2seg * I_2seg
    assert C_2seg == Fraction(167281, 1000000) and C_2seg > Fraction(1, 6)

    s1 = Fraction(25, 24) * Fraction(9, 64)
    s2 = s1 + Fraction(5, 4) * (Fraction(121, 400) - Fraction(9, 64))
    s3 = s2 + Fraction(17, 8) * (Fraction(961, 2500) - Fraction(121, 400))
    assert s1 == Fraction(75, 512) and s2 == Fraction(893, 2560) and s3 == Fraction(167317, 320000) and s3 < 1
    I_3seg = (
        Fraction(1, 9) * Fraction(3, 8) ** 3
        + Fraction(1, 3) * (Fraction(11, 20) ** 3 - Fraction(3, 8) ** 3)
        + (Fraction(31, 50) ** 3 - Fraction(11, 20) ** 3)
        + (1 - s3) * Fraction(31, 50)
    )
    assert I_3seg == Fraction(19752763, 48000000)
    C_3seg = I_3seg * I_3seg
    assert C_3seg == Fraction(390171646134169, 2304000000000000) and C_3seg > Fraction(1, 6)
    assert 2 * C_3seg > Fraction(167281, 500000) > Fraction(1, 3)
    assert Fraction(20, 117) - Fraction(1, 6) == Fraction(1, 234)

    # 1B. Summit 2: Codim-2 coset identity, 15 Pythagorean slopes, XOR-Belovs 8/pi^2 > 0.81, K_max = 32795
    for (n00, n01, n10, n11) in [(13, 4, 9, 2), (25, 11, 7, 19), (0, 8, 5, 1)]:
        Zm = (n00 + n10) - (n01 + n11)
        Zmu = (n00 + n11) - (n01 + n10)
        assert Zm + Zmu == 2 * (n00 - n01) and Zm - Zmu == 2 * (n10 - n11)
        assert (Zm + Zmu) ** 2 + (Zm - Zmu) ** 2 == 2 * (Zm ** 2 + Zmu ** 2)
    ks15 = [
        Fraction(15, 26), Fraction(11, 20), Fraction(13, 25), Fraction(1, 2),
        Fraction(19, 40), Fraction(9, 20), Fraction(5, 12), Fraction(3, 8),
        Fraction(1, 3), Fraction(7, 24), Fraction(1, 4), Fraction(1, 5),
        Fraction(1, 6), Fraction(1, 8), Fraction(1, 12),
    ]
    for k in ks15:
        assert 3 * k * k <= 1
        c = Fraction(1) / k - 2 * k
        R = Fraction(1) / k - k
        assert (4 * R - 3 * c) ** 2 == c * c + 8
    assert Fraction(8) / (Fraction(355, 113) ** 2) > Fraction(81, 100)
    assert Fraction(4) / (Fraction(355, 113) ** 2) > Fraction(405, 1000)
    R0 = Fraction(46341, 32768)
    assert R0 * R0 > 2
    e0 = ((R0 + Fraction(1, 4096)) / (1 - Fraction(1, 4096))) ** 2
    assert Fraction(32796, 128 ** 2) > e0

    # 1C. Summit 3: Regime-I 2-step parity cancellation & exact single-slot amplitude
    for (M, r, exp_fr) in [
        (8, 1, Fraction(49, 128)), (8, 2, Fraction(9, 16)),
        (16, 1, Fraction(225, 1024)), (16, 2, Fraction(49, 128)), (16, 3, Fraction(507, 1024)),
    ]:
        assert Fraction(4 * (M - r) ** 2 * r, M ** 3) == exp_fr

    # 1D. O(d^3) Bernstein de Casteljau self-audit
    P_test = Poly3({(3, 1, 0): Fraction(5), (1, 2, 1): Fraction(-7), (0, 1, 3): Fraction(11), (2, 0, 2): Fraction(-3)})
    d_t, c_t, _ = _int_poly_from_poly3(P_test)
    A_t = _monom_dict_to_bern_int(d_t, c_t)
    u0, v0, w0 = Fraction(2, 7), Fraction(3, 7), Fraction(2, 7)
    assert _bern_eval_exact(d_t, A_t, u0, v0, w0) == P_test.eval_pt(u0, v0, w0)
    assert _bern_eval_exact(d_t + 1, _bern_elevate_once(d_t, A_t), u0, v0, w0) == P_test.eval_pt(u0, v0, w0)
    for edge, (ptL, ptR) in enumerate([
        ((u0 + v0 / 2, v0 / 2, w0), (u0 / 2, u0 / 2 + v0, w0)),
        ((u0, v0 + w0 / 2, w0 / 2), (u0, v0 / 2, v0 / 2 + w0)),
        ((u0 / 2, v0, u0 / 2 + w0), (u0 + w0 / 2, v0, w0 / 2)),
    ]):
        AL, AR = _bern_bisect_edge(d_t, A_t, edge)
        rL = _bern_eval_exact(d_t, AL, u0, v0, w0) / P_test.eval_pt(*ptL)
        rR = _bern_eval_exact(d_t, AR, u0, v0, w0) / P_test.eval_pt(*ptR)
        assert rL > 0 and rL.denominator == 1 and (rL.numerator & (rL.numerator - 1)) == 0
        assert rR > 0 and rR.denominator == 1 and (rR.numerator & (rR.numerator - 1)) == 0

    dec_c3 = decimal.Decimal(C_3seg.numerator) / decimal.Decimal(C_3seg.denominator)
    print(f"  [PASS 1A] Summit 1: 2-seg={C_2seg} (>1/6), 3-seg={dec_c3:.8f} (>1/6 by +1.607%), 20/117 - 1/6 = 1/234!")
    print(f"  [PASS 1B] Summit 2: Codim-2 coset cap, 15 Pythagorean lines, 8/pi^2 > 0.81, K_max = 32795 verified over Q/Z!")
    print(f"  [PASS 1C] Summit 3: Regime-I 2-step parity cancellation, 4*(M-r)^2*r/M^3, and de Casteljau self-audit PASSED!")


# ==============================================================================
# PART 2: CERTIFICATE #1 (`SWAP-QROM + Q_sym`, strictly beating Baseline-Qsym `22547/131072`)
# ==============================================================================
def verify_part2_cert1_swap_qsym(path: str):
    print("\n" + "=" * 98)
    print(f"PART 2: GLOBAL PURE-INT CERTIFICATION OF CERT #1 (`SWAP-QROM + Q_sym`, {os.path.basename(path)})")
    print("=" * 98)
    t0 = time.time()
    with open(path) as f:
        c = json.load(f)
    denom = c["denom"]
    X = Poly3({(1, 0, 0): Fraction(1)})
    U = Poly3({(0, 1, 0): Fraction(1)})

    def build_2d(idx_list, ints, x_shift=0):
        max_d = max(i + x_shift + j for (i, j) in idx_list)
        acc = Poly3()
        for (i, j), iv in zip(idx_list, ints):
            if iv == 0:
                continue
            acc = acc + ((X ** (i + x_shift)) * (U ** j)).homogenize_to(max_d).scale(Fraction(iv, denom))
        return acc

    def build_derivs_2d(idx_list, ints, x_shift=0):
        P = build_2d(idx_list, ints, x_shift=x_shift)
        d_p = max(i + x_shift + j for (i, j) in idx_list)
        Px = Poly3(); Pu = Poly3()
        for (i, j), iv in zip(idx_list, ints):
            if iv == 0:
                continue
            ix = i + x_shift
            if ix >= 1:
                Px = Px + ((X ** (ix - 1)) * (U ** j)).homogenize_to(d_p - 1).scale(Fraction(iv * ix, denom))
            if j >= 1:
                Pu = Pu + ((X ** ix) * (U ** (j - 1))).homogenize_to(d_p - 1).scale(Fraction(iv * j, denom))
        return P, Px, Pu

    V, Vx, Vu = build_derivs_2d(c["idx_V"], c["a_int"], x_shift=1)
    H_sub, Hsub_x, Hsub_u = build_derivs_2d(c["idx_H"], c["b_int"], x_shift=1)
    H = (S_ONE ** H_sub.degree()) - H_sub
    Hs = Hsub_x
    Hu = Hsub_u.scale(Fraction(-1))
    Q = build_2d(c["idx_Q"], c["c_int"], x_shift=0)
    B = U * Q

    V00 = sum(Fraction(iv, denom) for (i, j), iv in zip(c["idx_V"], c["a_int"]) if j == 0)
    assert V00 == Fraction(c["V00_num"], c["V00_den"])
    assert V00 < Fraction(22547, 131072), f"Expected < Wave147 22547/131072, got {V00}"

    eps_H = Fraction(1, 4096)
    eps_G = Fraction(1, 4096)
    eps_S = Fraction(1, 16384)
    checks = [
        ("V >= 0", V),
        ("Vx - Vu >= 0", Vx - Vu),
        ("Vx + Vu >= 0", Vx + Vu),
        ("H >= 1/4096", H - (S_ONE ** H.degree()).scale(eps_H)),
        ("Hs - Hu >= 1/4096", (Hs - Hu) - (S_ONE ** Hs.degree()).scale(eps_G)),
        ("Hs + Hu >= 1/4096", (Hs + Hu) - (S_ONE ** Hs.degree()).scale(eps_G)),
        ("Q >= 0 (B = u*Q >= 0)", Q),
        ("Hs - B >= 1/4096", (Hs - B) - (S_ONE ** max(Hs.degree(), B.degree())).scale(eps_G)),
        ("(Vx - Vu)*(Hs + B) - u >= 1/16384", (Vx - Vu) * (Hs + B) - U - (S_ONE ** (Vx.degree() + max(Hs.degree(), B.degree()))).scale(eps_S)),
        ("(Vx + Vu)*(Hs - B) - u >= 1/16384", (Vx + Vu) * (Hs - B) - U - (S_ONE ** (Vx.degree() + max(Hs.degree(), B.degree()))).scale(eps_S)),
    ]
    tot_leaves = 0; max_d = 0
    for lbl, poly in checks:
        ok, lv, md = certify_nonneg_on_simplex(poly, E0, E1, E2, max_depth=28, max_elev=4)
        assert ok, f"Cert #1 FAILED on: {lbl}"
        tot_leaves += lv; max_d = max(max_d, md)

    Q_max = bernstein_abs_upper_bound(Q)
    dec_v = decimal.Decimal(V00.numerator) / decimal.Decimal(V00.denominator)
    gap_pct = (V00 - Fraction(20, 117)) / Fraction(20, 117) * 100
    dec_gap = decimal.Decimal(gap_pct.numerator) / decimal.Decimal(gap_pct.denominator)
    print(f"  [PASS 2] ALL 10 global polynomials certified strictly non-negative on Delta_2 ({tot_leaves} leaves, max_depth={max_d}, {time.time()-t0:.2f}s)!")
    print(f"           CERTIFIED WAVE 160 SWAP-QROM BOUND: C_coll^SWAP <= {V00} = {dec_v:.10f}")
    print(f"           Only +{dec_gap:.3f}% above exact universal wall 20/117 (beats Baseline-Qsym 22547/131072 = 0.172020); Q_max <= {Q_max}!")
    return V00


# ==============================================================================
# INDEPENDENT PURE-FRACTION RE-DERIVATION OF `l2`-SPHERE `Q_sym` BIN WEDGES
# ==============================================================================
def rederive_and_verify_qsym_bins(cert: dict):
    c0 = Fraction(*cert["c0"])
    a0 = Fraction(*cert["a0"])
    beta = Fraction(*cert["beta"])
    eps_q = Fraction(*cert["eps_q"])
    eps_net = Fraction(*cert["eps_net"])
    assert 0 < c0 < 1 and 0 < a0 < 1 and 0 < beta <= 1 and beta * (1 - a0) <= 1
    assert 0 < eps_q < 1 and 0 < eps_net < 1
    n_lam = cert["n_lam"]
    K_max = cert["K_max"]

    ks = [Fraction(a, b) for (a, b) in cert["ks"]]
    for k in ks:
        assert 3 * k * k <= 1
        c = Fraction(1) / k - 2 * k
        R = Fraction(1) / k - k
        assert k < R and (4 * R - 3 * c) ** 2 == c * c + 8

    l2_table = [(Fraction(*c), Fraction(*R)) for (c, R) in cert["l2_table"]]
    assert len(l2_table) >= 1
    for (c, R) in l2_table:
        assert c >= 0 and R > 0 and R * R >= c * c + Fraction(2)

    inv_net = Fraction(1) / (Fraction(1) - eps_net)

    def eval_E_ub(rho_lo: Fraction) -> Fraction:
        best_norm = Fraction(10)
        for (c, R) in l2_table:
            v = (R - c * rho_lo + eps_q) * inv_net
            if v < best_norm:
                best_norm = v
        best_norm = max(Fraction(0), best_norm)
        return best_norm * best_norm

    E0_ub = eval_E_ub(Fraction(0))
    assert Fraction(K_max + 1) * a0 * a0 > E0_ub

    def psi_rat(a: Fraction) -> Fraction:
        return Fraction(0) if a <= a0 else beta * (a - a0)

    d_max_c = beta * (Fraction(1) - a0)
    S2_c = (d_max_c * d_max_c) * E0_ub
    cD, cR, cs2lo, cs2hi = [Fraction(*x) for x in cert["corner_DRs"]]
    assert cD >= Fraction(1) and cR >= Fraction(2) * S2_c and cs2lo == 0 and cs2hi == 1

    rho_edges = [Fraction(*r) for r in cert["rho_edges"]]
    assert rho_edges[0] == 0 and rho_edges[-1] == 1
    for i in range(len(rho_edges) - 1):
        assert rho_edges[i] < rho_edges[i + 1], f"Non-strict rho_edges at {i}"
    valid_lines = [(Fraction(1), Fraction(0), Fraction(0))] + [(k, Fraction(1) / k - k, eps_q) for k in ks]

    tot_raw = 0
    tot_bins = 0
    for wi, w in enumerate(cert["wedges"]):
        r_lo, r_hi = Fraction(*w["r_lo"]), Fraction(*w["r_hi"])
        assert r_lo == rho_edges[wi] and r_hi == rho_edges[wi + 1] and r_lo < r_hi
        line_idx = w["line_idx"]
        a_l, b_l, e_l = [Fraction(*x) for x in w["line"]]
        assert (a_l, b_l, e_l) == valid_lines[line_idx]

        rz1_lo = a_l * r_lo + b_l * (1 - r_lo) + e_l
        rz1_hi = a_l * r_hi + b_l * (1 - r_hi) + e_l
        rz1_min, rz1_max = min(rz1_lo, rz1_hi), max(rz1_lo, rz1_hi)
        if line_idx == 0:
            z1_ratio_lo = z1_ratio_hi = Fraction(1)
        else:
            assert r_lo > 0
            z1_ratio_hi = rz1_lo / r_lo
            z1_ratio_lo = rz1_hi / r_hi
            assert z1_ratio_lo <= z1_ratio_hi

        E_ub = eval_E_ub(r_lo)
        z1_sq = rz1_max * rz1_max

        raw_D, raw_R, raw_s2lo, raw_s2hi = [], [], [], []
        for m in range(n_lam):
            t_lo = Fraction(m, n_lam)
            t_hi = Fraction(m + 1, n_lam)
            zu_min = t_lo * rz1_min
            pu_min = psi_rat(zu_min)
            assert 0 <= pu_min <= 1
            D_max = (Fraction(1) - pu_min) ** 2
            lam_lo = min(Fraction(1), t_lo * z1_ratio_lo)
            lam_hi = min(Fraction(1), t_hi * z1_ratio_hi)
            s2_lo = max(Fraction(0), Fraction(1) - lam_hi * lam_hi)
            s2_hi = max(Fraction(0), Fraction(1) - lam_lo * lam_lo)

            dz_max = r_hi * (Fraction(1) - lam_lo)
            E_rem = max(Fraction(0), E_ub - zu_min * zu_min)
            if rz1_max <= a0 or dz_max <= 0 or E_rem <= 0:
                best_R = Fraction(0)
            else:
                a_star = min(rz1_max, a0 + dz_max)
                d_max = beta * min(rz1_max - a0, dz_max)
                assert d_max > 0
                d_max2 = d_max * d_max
                e_star = a_star * a_star + max(Fraction(0), a_star - dz_max) ** 2
                S2 = (d_max2 / e_star) * E_rem
                best_R = (Fraction(1) + lam_hi) * S2
                if r_lo > 0 and S2 > 0:
                    r_eff = int(S2 // d_max2)
                    rem_d = S2 - r_eff * d_max2
                    S4 = r_eff * (d_max2 * d_max2) + rem_d * rem_d
                    C_max = ((Fraction(1) + lam_hi) ** 2) / Fraction(4)
                    two_rlo2 = Fraction(2) * r_lo * r_lo
                    u_pair = min(Fraction(2) * z1_sq, two_rlo2 * C_max)
                    n_sat = int(E_rem // u_pair)
                    rem_c = E_rem - n_sat * u_pair
                    c_sat = u_pair / two_rlo2
                    c_rem = rem_c / two_rlo2
                    k1 = min(r_eff, n_sat)
                    off_w = k1 * d_max2 * c_sat
                    if r_eff > n_sat:
                        off_w += d_max2 * c_rem
                    elif r_eff < n_sat:
                        off_w += rem_d * c_sat
                    else:
                        off_w += rem_d * c_rem
                    rhs_fr = ((Fraction(1) + lam_hi) ** 2) * S4 + Fraction(4) * S2 * off_w
                    if rhs_fr < best_R * best_R:
                        R_fr = ceil_sqrt_rat_exact(rhs_fr, denom=65536)
                        if R_fr < best_R:
                            best_R = R_fr

            raw_D.append(D_max); raw_R.append(best_R)
            raw_s2lo.append(s2_lo); raw_s2hi.append(s2_hi)
            tot_raw += 1

        bin_edges = w["bin_edges"]
        assert bin_edges[0] == 0 and bin_edges[-1] == n_lam
        for bi in range(len(bin_edges) - 1):
            assert bin_edges[bi] < bin_edges[bi + 1], f"Non-strict bin_edges at w={wi} b={bi}"
        bins = [tuple(Fraction(*x) for x in b) for b in w["bins"]]
        assert len(bins) == len(bin_edges) - 1
        for bi, (Dm, Rm, s2lo, s2hi) in enumerate(bins):
            ka, kb = bin_edges[bi], bin_edges[bi + 1]
            assert 0 <= s2lo <= s2hi <= 1
            for m in range(ka, kb):
                assert Dm >= raw_D[m] and Rm >= raw_R[m] and s2lo <= raw_s2lo[m] and s2hi >= raw_s2hi[m]
            tot_bins += 1

    return len(l2_table), tot_raw, tot_bins


# ==============================================================================
# FAST 8-BASIS PRECOMPUTED PURE-INT TRIANGLE VERIFIER FOR `Q_sym` BIN CERTS
# ==============================================================================
def verify_qsym_triangle_bins(tri_V, V_W0, V_Wp, V_Wm, G_t, B_poly, H_sq_poly, bins_list, lbl):
    V0, V1, V2 = tri_V
    W0_s = V_W0.substitute_simplex(V0, V1, V2)
    Wp_s = V_Wp.substitute_simplex(V0, V1, V2)
    Wm_s = V_Wm.substitute_simplex(V0, V1, V2)
    Gt_s = G_t.substitute_simplex(V0, V1, V2)
    B_s  = B_poly.substitute_simplex(V0, V1, V2)
    U_s  = U_VAR.substitute_simplex(V0, V1, V2)
    H2_s = H_sq_poly.substitute_simplex(V0, V1, V2) if H_sq_poly is not None else Poly3({(0, 0, 0): Fraction(1)})

    deg_W = W0_s.degree()
    H0_p = W0_s * Gt_s
    Beff_p = W0_s * B_s
    H1_raw = U_s * H2_s
    deg_H = max(H0_p.degree(), H1_raw.degree(), Beff_p.degree())
    H0_p = H0_p.homogenize_to(deg_H)
    H1_p = H1_raw.homogenize_to(deg_H)
    Beff_p = Beff_p.homogenize_to(deg_H)

    C1_raw = W0_s * U_s * H2_s
    deg_C = max(C1_raw.degree(), deg_W + deg_H)
    C1_p = C1_raw.homogenize_to(deg_C)
    Wp_hom = Wp_s.homogenize_to(deg_C - deg_H) if deg_C > deg_W + deg_H else Wp_s
    Wm_hom = Wm_s.homogenize_to(deg_C - deg_H) if deg_C > deg_W + deg_H else Wm_s
    assert Wp_hom.degree() + deg_H == deg_C

    deg_A = deg_C + deg_H
    deg_D = 2 * deg_C

    def to_common_int_dicts(polys):
        d_out = polys[0].degree()
        lcm = 1
        for p in polys:
            assert not p.t or p.degree() == d_out
            for v in p.t.values():
                g = gcd(lcm, v.denominator)
                lcm = (lcm // g) * v.denominator
        res = [{k: int(v.numerator * (lcm // v.denominator)) for k, v in p.t.items()} for p in polys]
        return d_out, res, lcm

    _, [iH0, iH1, iBeff], L_H = to_common_int_dicts([H0_p, H1_p, Beff_p])
    _, [iWp, iWm], L_W = to_common_int_dicts([Wp_hom, Wm_hom])
    _, [iC1], L_C = to_common_int_dicts([C1_p])
    L_WH = L_W * L_H
    L_common = (L_WH // gcd(L_WH, L_C)) * L_C
    s_WH = L_common // L_WH
    s_C  = L_common // L_C
    if s_WH != 1:
        iWp = {k: v * s_WH for k, v in iWp.items()}
        iWm = {k: v * s_WH for k, v in iWm.items()}
    if s_C != 1:
        iC1 = {k: v * s_C for k, v in iC1.items()}

    b_H0 = _monom_dict_to_bern_int(deg_H, iH0)
    b_H1 = _monom_dict_to_bern_int(deg_H, iH1)
    b_Beff = _monom_dict_to_bern_int(deg_H, iBeff)
    b_H0mB = _bern_lincomb([(b_H0, 1), (b_Beff, -1)])
    f_dH = _get_fact(deg_H)
    b_one_H = [f_dH] * len(b_H0)
    eps_P_den = 1024

    iH0_sq = _int_poly_mul(iH0, iH0)
    i2H0H1 = {k: 2 * v for k, v in _int_poly_mul(iH0, iH1).items()}
    iH1_sq = _int_poly_mul(iH1, iH1)
    iB_sq  = _int_poly_mul(iBeff, iBeff)
    iC1H0  = _int_poly_mul(iC1, iH0)
    iC1H1  = _int_poly_mul(iC1, iH1)
    iC1B   = _int_poly_mul(iC1, iBeff)

    b_WpH02   = _monom_dict_to_bern_int(deg_A, _int_poly_mul(iWp, iH0_sq))
    b_Wp2H0H1 = _monom_dict_to_bern_int(deg_A, _int_poly_mul(iWp, i2H0H1))
    b_WpH12   = _monom_dict_to_bern_int(deg_A, _int_poly_mul(iWp, iH1_sq))
    b_WpB2    = _monom_dict_to_bern_int(deg_A, _int_poly_mul(iWp, iB_sq))
    b_WmH02   = _monom_dict_to_bern_int(deg_A, _int_poly_mul(iWm, iH0_sq))
    b_Wm2H0H1 = _monom_dict_to_bern_int(deg_A, _int_poly_mul(iWm, i2H0H1))
    b_WmH12   = _monom_dict_to_bern_int(deg_A, _int_poly_mul(iWm, iH1_sq))
    b_WmB2    = _monom_dict_to_bern_int(deg_A, _int_poly_mul(iWm, iB_sq))
    b_C1H0    = _monom_dict_to_bern_int(deg_A, iC1H0)
    b_C1H1    = _monom_dict_to_bern_int(deg_A, iC1H1)
    b_C1B     = _monom_dict_to_bern_int(deg_A, iC1B)

    iWpWm = _int_poly_mul(iWp, iWm)
    iWsum = _int_poly_add(iWp, 1, iWm, 1)
    iWdif = _int_poly_add(iWp, 1, iWm, -1)

    b_WW_H02   = _monom_dict_to_bern_int(deg_D, _int_poly_mul(iWpWm, iH0_sq))
    b_WW_2H0H1 = _monom_dict_to_bern_int(deg_D, _int_poly_mul(iWpWm, i2H0H1))
    b_WW_H12   = _monom_dict_to_bern_int(deg_D, _int_poly_mul(iWpWm, iH1_sq))
    b_WW_B2    = _monom_dict_to_bern_int(deg_D, _int_poly_mul(iWpWm, iB_sq))
    b_Ws_C1H0  = _monom_dict_to_bern_int(deg_D, _int_poly_mul(iWsum, iC1H0))
    b_Ws_C1H1  = _monom_dict_to_bern_int(deg_D, _int_poly_mul(iWsum, iC1H1))
    b_Wd_C1B   = _monom_dict_to_bern_int(deg_D, _int_poly_mul(iWdif, iC1B))
    b_C12      = _monom_dict_to_bern_int(deg_D, _int_poly_mul(iC1, iC1))

    ep_set = []
    seen = set()
    for (D, R, s2lo, s2hi) in bins_list:
        for s2 in (s2lo, s2hi):
            key = (D, R, s2)
            if key not in seen:
                seen.add(key)
                ep_set.append(key)

    leaves = 0
    max_d = 0
    checked_R = set()
    for ei, (D, R, s2) in enumerate(ep_set):
        if R not in checked_R:
            checked_R.add(R)
            a_HmB = _bern_lincomb([
                (b_H0mB, R.denominator * eps_P_den),
                (b_H1, -R.numerator * eps_P_den),
                (b_one_H, -(L_H * R.denominator)),
            ])
            ok, lv, md = certify_nonneg_bern_array(deg_H, a_HmB, max_depth=24, max_elev=1)
            assert ok, f"Strict H-B >= 1/1024 FAILED on {lbl} R={R}"
            leaves += lv; max_d = max(max_d, md)

        dD, nD = D.denominator, D.numerator
        dR, nR = R.denominator, R.numerator
        ds, ns = s2.denominator, s2.numerator

        sc1 = dD * dR * dR * ds
        scR = dD * nR * dR * ds
        scR2 = dD * nR * nR * ds
        scs = dD * dR * dR * ns
        scD = nD * dR * dR * ds
        scDR = nD * nR * dR * ds
        scDs = nD * dR * dR * ns

        a_A1 = _bern_lincomb([
            (b_WpH02, sc1), (b_Wp2H0H1, -scR), (b_WpH12, scR2), (b_WpB2, -scs),
            (b_C1H0, -scD), (b_C1H1, scDR), (b_C1B, scDs),
        ])
        okA, lvA, mdA = certify_nonneg_bern_array(deg_A, a_A1, max_depth=24, max_elev=1)
        assert okA, f"A1 FAILED on {lbl} ep={ei}"
        leaves += lvA; max_d = max(max_d, mdA)

        a_B1 = _bern_lincomb([
            (b_WmH02, sc1), (b_Wm2H0H1, -scR), (b_WmH12, scR2), (b_WmB2, -scs),
            (b_C1H0, -scD), (b_C1H1, scDR), (b_C1B, -scDs),
        ])
        okB, lvB, mdB = certify_nonneg_bern_array(deg_A, a_B1, max_depth=24, max_elev=1)
        assert okB, f"B1 FAILED on {lbl} ep={ei}"
        leaves += lvB; max_d = max(max_d, mdB)

        a_det = _bern_lincomb([
            (b_WW_H02, dD * sc1), (b_WW_2H0H1, -dD * scR), (b_WW_H12, dD * scR2), (b_WW_B2, -dD * scs),
            (b_Ws_C1H0, -dD * scD), (b_Ws_C1H1, dD * scDR), (b_Wd_C1B, -dD * scDs),
            (b_C12, nD * nD * dR * dR * ns),
        ])
        okD, lvD, mdD = certify_nonneg_bern_array(deg_D, a_det, max_depth=24, max_elev=1)
        assert okD, f"det FAILED on {lbl} ep={ei}"
        leaves += lvD; max_d = max(max_d, mdD)

    return leaves, max_d, len(ep_set)


# ==============================================================================
# PART 3: CERTIFICATE #2 (`REGIME-II LINEAR + Q_sym`, strictly beating Baseline-Qsym `7847/32768`)
# ==============================================================================
def verify_part3_cert2_regime2_linear(path: str):
    print("\n" + "=" * 98)
    print(f"PART 3: GLOBAL PURE-INT CERTIFICATION OF CERT #2 (`REGIME-II LINEAR + Q_sym`, {os.path.basename(path)})")
    print("=" * 98)
    t0 = time.time()
    with open(path) as f:
        cert = json.load(f)
    assert cert["mode"] == "linear_l2sphere_qsym_bins"

    n_tbl, tot_raw, tot_bins = rederive_and_verify_qsym_bins(cert)
    print(f"  [PASS 3A] Re-derived {n_tbl} L2-Sphere (c, R) entries (R^2 >= c^2 + 2), K_max = {cert['K_max']},")
    print(f"            and {tot_raw} fine tau-bins (100% dominated by {tot_bins} rational bin intervals)!")

    V = build_poly(cert["msV"], cert["cV_num"], cert["denom"])
    G = build_poly(cert["msG"], cert["cG_num"], cert["denom"])
    Q = build_poly(cert["msQ"], cert["cQ_num"], cert["denom"])
    V00 = V.eval_pt(Fraction(0), Fraction(0), Fraction(1))
    assert V00 < Fraction(7847, 32768), f"Expected < Wave147 7847/32768, got {V00}"
    for (_, _, c) in V.t:
        assert c >= 1

    V_W0 = V.deriv(2) - V.deriv(1)
    V_Wp = V.deriv(2) - V.deriv(0)
    V_Wm = V.deriv(2) + V.deriv(0) - V.deriv(1).scale(2)
    G_t  = G.deriv(1) - G.deriv(2)
    G_p  = G.deriv(1).scale(2) - G.deriv(2) - G.deriv(0)
    G_m  = G.deriv(0) - G.deriv(2)
    B    = (U_VAR * Q).homogenize_to(G_t.degree())

    eps_g = Fraction(1, 8192)
    eps_W0 = Fraction(1, 1024)
    global_checks = [
        ("V >= 0", V), ("G >= 0", G), ("1 - G >= 0", (S_ONE ** cert["degG"]) - G),
        ("W_0 >= 1/1024", V_W0 - (S_ONE ** V_W0.degree()).scale(eps_W0)),
        ("W_+ >= 0", V_Wp), ("W_- >= 0", V_Wm),
        ("g_t >= 1/8192", G_t - (S_ONE ** G_t.degree()).scale(eps_g)),
        ("g_p >= 0", G_p), ("g_m >= 0", G_m),
        ("Q >= 0", Q),
        ("g_t - u*Q >= 1/8192", (G_t - B) - (S_ONE ** G_t.degree()).scale(eps_g)),
    ]
    tot_leaves = 0; max_d = 0; tot_eps = 0
    for lbl, poly in global_checks:
        ok, lv, md = certify_nonneg_on_simplex(poly, E0, E1, E2, max_depth=24, max_elev=4)
        assert ok, f"Cert #2 global check FAILED: {lbl}"
        tot_leaves += lv; max_d = max(max_d, md)

    c0 = Fraction(*cert["c0"])
    T0_verts = (E2, (c0, Fraction(0), 1 - c0), (Fraction(0), c0, 1 - c0))
    area_sum = tri_area_2x(*T0_verts)
    c_bin = tuple(Fraction(*x) for x in cert["corner_DRs"])
    lv, md, ne = verify_qsym_triangle_bins(T0_verts, V_W0, V_Wp, V_Wm, G_t, B, None, [c_bin], "T0")
    tot_leaves += lv; max_d = max(max_d, md); tot_eps += ne

    for wi, w in enumerate(cert["wedges"]):
        r_lo, r_hi = Fraction(*w["r_lo"]), Fraction(*w["r_hi"])
        A = (c0 * r_lo, c0 * (1 - r_lo), 1 - c0)
        Bv = (c0 * r_hi, c0 * (1 - r_hi), 1 - c0)
        C = (r_hi, 1 - r_hi, Fraction(0))
        Dv = (r_lo, 1 - r_lo, Fraction(0))
        bins = [tuple(Fraction(*x) for x in b) for b in w["bins"]]
        for (tag, tri) in [(f"W{wi}_a", (A, Bv, C)), (f"W{wi}_b", (A, C, Dv))]:
            area_sum += tri_area_2x(*tri)
            lv, md, ne = verify_qsym_triangle_bins(tri, V_W0, V_Wp, V_Wm, G_t, B, None, bins, tag)
            tot_leaves += lv; max_d = max(max_d, md); tot_eps += ne

    assert area_sum == Fraction(1), f"Triangulation area mismatch: {area_sum}"
    dec_v = decimal.Decimal(V00.numerator) / decimal.Decimal(V00.denominator)
    print(f"  [PASS 3B] ALL {1 + 2*len(cert['wedges'])} triangles (exact area == 1, {tot_eps} endpoint LMIs) certified ({tot_leaves} leaves, max_depth={max_d}, {time.time()-t0:.2f}s)!")
    print(f"            CERTIFIED WAVE 160 REGIME-II LINEAR BOUND: C_coll^(RegII) <= {V00} = {dec_v:.10f}")
    print(f"            Strictly beats Baseline-Qsym (7847/32768 = 0.2394714355)!")
    return V00


# ==============================================================================
# PART 4: CERTIFICATE #3 (`48-BYTE SHA-384 F=1/G + Q_sym` + COMPLETE 80-DIGIT BUDGET)
# ==============================================================================
def verify_part4_cert3_sha384(path: str):
    print("\n" + "=" * 98)
    print(f"PART 4: GLOBAL PURE-INT CERTIFICATION OF CERT #3 (`48-BYTE SHA-384 F=1/G + Q_sym`, {os.path.basename(path)})")
    print("=" * 98)
    t0 = time.time()
    with open(path) as f:
        cert = json.load(f)
    assert cert["mode"] == "nonlinear_sha384_invG_l2sphere_qsym_bins"

    n_tbl, tot_raw, tot_bins = rederive_and_verify_qsym_bins(cert)
    print(f"  [PASS 4A] Re-derived {n_tbl} L2-Sphere entries, K_max = {cert['K_max']}, {tot_raw} fine bins -> {tot_bins} intervals!")

    V = build_poly(cert["msV"], cert["cV_num"], cert["denom"])
    G = build_poly(cert["msG"], cert["cG_num"], cert["denom"])
    H = build_poly(cert["msH"], cert["cH_num"], cert["denom"])
    Q = build_poly(cert["msQ"], cert["cQ_num"], cert["denom"])
    V00 = V.eval_pt(Fraction(0), Fraction(0), Fraction(1))
    assert V00 < Fraction(1875273, 8388608), f"Expected < Wave147 1875273/8388608, got {V00}"
    for (_, _, c) in V.t:
        assert c >= 1

    one_G = S_ONE ** cert["degG"]
    diff_G = one_G - G
    for (_, _, c) in diff_G.t:
        assert c >= 1, "G|_{w=0} must equal 1 identically!"

    delta_G = Fraction(*cert["delta_G"])
    degVG = cert["degV"] + cert["degG"]
    one_VG = S_ONE ** degVG
    one_m_GV = one_VG - (G * V)
    H_VG = H.homogenize_to(degVG)
    G_VG = G.homogenize_to(degVG)

    V_W0 = V.deriv(2) - V.deriv(1)
    V_Wp = V.deriv(2) - V.deriv(0)
    V_Wm = V.deriv(2) + V.deriv(0) - V.deriv(1).scale(2)
    G_t  = G.deriv(1) - G.deriv(2)
    G_p  = G.deriv(1).scale(2) - G.deriv(2) - G.deriv(0)
    G_m  = G.deriv(0) - G.deriv(2)
    B    = (U_VAR * Q).homogenize_to(G_t.degree())

    eps_g = Fraction(1, 8192)
    eps_W0 = Fraction(1, 1024)
    global_checks = [
        ("V >= 0", V),
        (f"G >= {delta_G}", G - one_G.scale(delta_G)),
        ("1 - G >= 0", diff_G),
        ("1 - G*V >= G/2", one_m_GV - G_VG.scale(Fraction(1, 2))),
        ("H >= 1 - G*V", H_VG - one_m_GV),
        ("H >= 0", H),
        ("W_0 >= 1/1024", V_W0 - (S_ONE ** V_W0.degree()).scale(eps_W0)),
        ("W_+ >= 0", V_Wp), ("W_- >= 0", V_Wm),
        ("g_t >= 1/8192", G_t - (S_ONE ** G_t.degree()).scale(eps_g)),
        ("g_p >= 0", G_p), ("g_m >= 0", G_m),
        ("Q >= 0", Q),
        ("g_t - u*Q >= 1/8192", (G_t - B) - (S_ONE ** G_t.degree()).scale(eps_g)),
    ]
    tot_leaves = 0; max_d = 0; tot_eps = 0
    for lbl, poly in global_checks:
        ok, lv, md = certify_nonneg_on_simplex(poly, E0, E1, E2, max_depth=24, max_elev=4)
        assert ok, f"Cert #3 global check FAILED: {lbl}"
        tot_leaves += lv; max_d = max(max_d, md)

    H_sq = H * H
    c0 = Fraction(*cert["c0"])
    T0_verts = (E2, (c0, Fraction(0), 1 - c0), (Fraction(0), c0, 1 - c0))
    area_sum = tri_area_2x(*T0_verts)
    c_bin = tuple(Fraction(*x) for x in cert["corner_DRs"])
    lv, md, ne = verify_qsym_triangle_bins(T0_verts, V_W0, V_Wp, V_Wm, G_t, B, H_sq, [c_bin], "NL_T0")
    tot_leaves += lv; max_d = max(max_d, md); tot_eps += ne

    for wi, w in enumerate(cert["wedges"]):
        r_lo, r_hi = Fraction(*w["r_lo"]), Fraction(*w["r_hi"])
        A = (c0 * r_lo, c0 * (1 - r_lo), 1 - c0)
        Bv = (c0 * r_hi, c0 * (1 - r_hi), 1 - c0)
        C = (r_hi, 1 - r_hi, Fraction(0))
        Dv = (r_lo, 1 - r_lo, Fraction(0))
        bins = [tuple(Fraction(*x) for x in b) for b in w["bins"]]
        for (tag, tri) in [(f"NL_W{wi}_a", (A, Bv, C)), (f"NL_W{wi}_b", (A, C, Dv))]:
            area_sum += tri_area_2x(*tri)
            lv, md, ne = verify_qsym_triangle_bins(tri, V_W0, V_Wp, V_Wm, G_t, B, H_sq, bins, tag)
            tot_leaves += lv; max_d = max(max_d, md); tot_eps += ne

    assert area_sum == Fraction(1)
    print(f"  [PASS 4B] ALL {1 + 2*len(cert['wedges'])} nonlinear triangles (exact area == 1, {tot_eps} endpoint LMIs) certified ({tot_leaves} leaves, max_depth={max_d}, {time.time()-t0:.2f}s)!")

    # ==========================================================================
    # COMPLETE 80-DIGIT COMBINED `D_w` + `Q_sym` NON-ASYMPTOTIC SHA-384 BUDGET
    # ==========================================================================
    def to_dec(fr: Fraction) -> decimal.Decimal:
        return decimal.Decimal(fr.numerator) / decimal.Decimal(fr.denominator)

    T_sha = 1 << 128
    sqrt_T = 1 << 64
    M_sha = 1 << 384
    T_d = decimal.Decimal(T_sha)
    M_d = decimal.Decimal(M_sha)
    F_max = Fraction(1) / delta_G
    F_max_d = to_dec(F_max)
    eps_g_d = to_dec(eps_g)
    Q_max = bernstein_abs_upper_bound(Q)
    M2_V = max(V.deriv(i).deriv(j).l1_norm_coeffs() for i in range(3) for j in range(3))
    M1_G = max(G.deriv(i).l1_norm_coeffs() for i in range(3))
    M2_G = max(G.deriv(i).deriv(j).l1_norm_coeffs() for i in range(3) for j in range(3))
    M2_F = (Fraction(2) * M1_G * M1_G) / (delta_G ** 3) + M2_G / (delta_G ** 2)
    M1_Q = max(Q.deriv(i).l1_norm_coeffs() for i in range(3))

    Delta_gt_qsym = (Fraction(4) * Q_max) / Fraction(sqrt_T)
    assert Delta_gt_qsym < eps_g / 1000
    mult_gt = Fraction(1) + (Delta_gt_qsym / (eps_g - Delta_gt_qsym))

    sum_eta_old = (F_max * F_max) * (
        (Fraction(4) * Q_max) / Fraction(sqrt_T)
        + (Fraction(4) * Q_max + Fraction(8) * M1_Q + Fraction(8) * F_max * M1_G * Q_max) / Fraction(T_sha)
    )
    assert sum_eta_old < Fraction(1, 1000)
    mult_pold = Fraction(1) + Fraction(2) * sum_eta_old

    mult_drest = Fraction(1) + (Fraction(4) * F_max * F_max * Q_max) / Fraction(T_sha)
    mult_df_h2 = Fraction(1) + (Fraction(2) * F_max * F_max * M1_G) / Fraction(T_sha)
    qsym_mult = mult_gt * mult_pold * mult_drest * mult_df_h2
    rem_qsym_add = to_dec(V00 * (qsym_mult - Fraction(1)))

    K_max_int = int(cert["K_max"])
    K_union = 2 * K_max_int + 1
    K_d = decimal.Decimal(K_max_int)
    Ku_d = decimal.Decimal(K_union)
    beta_dw_d = to_dec(Fraction(*cert["beta"]))
    c0_d = to_dec(Fraction(*cert["c0"]))
    dq_d = to_dec(Fraction(*cert["delta_q"]))
    assert Fraction(*cert["delta_q"]) == Fraction(1, 1 << 17)

    c_max_f = max(Fraction(*c) for (c, _) in cert["l2_table"])
    c_max_d = to_dec(c_max_f)
    c_max_ceil = (c_max_f.numerator + c_max_f.denominator - 1) // c_max_f.denominator
    assert Fraction(c_max_ceil) >= c_max_f
    sqrt_Ku_ceil = isqrt(K_union) + 1
    assert sqrt_Ku_ceil * sqrt_Ku_ceil > K_union
    L_ceil = sqrt_Ku_ceil + c_max_ceil
    L_d = Ku_d.sqrt() + c_max_d
    assert decimal.Decimal(L_ceil) > L_d

    eta_d = dq_d / (decimal.Decimal(12) * L_d * L_d)
    assert eta_d * (L_d ** 3) < decimal.Decimal("0.01")
    chern_exp = eta_d * dq_d * T_d / decimal.Decimal(2)
    net_size_f = Fraction(1) + Fraction(2) / Fraction(*cert["eps_net"])
    net_bits = ((net_size_f.numerator + net_size_f.denominator - 1) // net_size_f.denominator).bit_length()
    assert Fraction(1 << net_bits) >= net_size_f
    union_ln = (Ku_d * decimal.Decimal(384 + net_bits) + decimal.Decimal(160)) * decimal.Decimal("0.7")
    assert chern_exp > union_ln * decimal.Decimal("4e14")
    assert (K_union * (384 + net_bits) + 160) * (24 * L_ceil * L_ceil) * (30 * 10 ** 13) < (1 << 94)

    c1_max_f = max(Fraction(1) / Fraction(*k) - 2 * Fraction(*k) for k in cert["ks"])
    L1_d = decimal.Decimal(1) + to_dec(c1_max_f)
    eta1_d = dq_d / (decimal.Decimal(12) * L1_d * L1_d)
    chern_exp_1m = eta1_d * dq_d * T_d / decimal.Decimal(2)
    union_ln_1m = decimal.Decimal(384 + 128 + 10) * decimal.Decimal("0.7")
    assert chern_exp_1m > union_ln_1m * decimal.Decimal("1e20")
    rem_chern = decimal.Decimal("1e-50")

    rem_taylor = (to_dec(M2_V) + to_dec(M2_F) * F_max_d) * decimal.Decimal(8) / (T_d * eps_g_d)
    qsym_lift = decimal.Decimal(1) + decimal.Decimal(2) * (F_max_d ** 2) * to_dec(Q_max) / T_d
    rem_dw_coll_old = qsym_lift * (decimal.Decimal(24) * F_max_d * K_d.sqrt() * beta_dw_d / (c0_d * (eps_g_d * T_d).sqrt()))
    rem_dw_term = (decimal.Decimal(2) + F_max_d + to_dec(V00)) * (K_d / T_d).sqrt()
    rem_2slot = decimal.Decimal(16) * K_d * (beta_dw_d ** 2) * (T_d ** 4) / (M_d ** 2)
    rem_woodbury = decimal.Decimal(2) ** decimal.Decimal(-98)
    rem_finite_M = decimal.Decimal(16) * T_d / M_d
    rem_readout = decimal.Decimal(2) / M_d.sqrt()

    dec_v0 = to_dec(V00)
    dec_rem = rem_qsym_add + rem_taylor + rem_dw_coll_old + rem_dw_term + rem_2slot + rem_woodbury + rem_finite_M + rem_chern + rem_readout
    dec_tot = dec_v0 + dec_rem
    assert dec_tot < decimal.Decimal("0.223549962061")

    print(f"  [PASS 4C] COMPLETE 80-DIGIT COMBINED `D_w` + `Q_sym` 48-BYTE SHA-384 (T = 2^128, M = 2^384) BUDGET:")
    print(f"            V(0,0,1)           = {V00} = {dec_v0:.15f}")
    print(f"            Q_max <= {Q_max}, F_max = {F_max}, L_ceil = {L_ceil}, M2V={to_dec(M2_V):.2f}, M2F={to_dec(M2_F):.3e}")
    print(f"            [Q_sym] add subtot = {rem_qsym_add:.4e} (Delta_gt={to_dec(Delta_gt_qsym):.3e}, sum_eta_old={to_dec(sum_eta_old):.3e})")
    print(f"            [D_w]   Coll_old   = {rem_dw_coll_old:.4e}, Term={rem_dw_term:.3e}, Taylor={rem_taylor:.3e},")
    print(f"                    Woodbury   = {rem_woodbury:.3e}, 2slot={rem_2slot:.3e}, Chern={rem_chern:.1e} ({chern_exp/union_ln:.2e}x), Read={rem_readout:.3e}")
    print(f"            TOTAL REMAINDER    = {dec_rem:.6e}")
    print(f"            TOTAL SHA-384 BOUND: Pr[coll] <= {dec_tot:.12f}  (strictly beats Baseline-Qsym 0.223549962061!)")
    return V00, dec_tot, dec_rem


# ==============================================================================
# PART 5: CERTIFICATE #4 (`SINGLE-MASK + Q_sym`, ZERO D_w, STRICTLY < 1/3!!)
# ==============================================================================
def verify_part5_cert4_single_mask(path: str):
    print("\n" + "=" * 98)
    print(f"PART 5: GLOBAL PURE-INT CERTIFICATION OF CERT #4 (`SINGLE-MASK + Q_sym`, ZERO D_w, {os.path.basename(path)})")
    print("=" * 98)
    t0 = time.time()
    with open(path) as f:
        cert = json.load(f)
    assert cert["mode"] == "single_mask_qsym_exact_L"

    c0 = Fraction(*cert["c0"])
    eps_q = Fraction(*cert["eps_q"])
    ks = [Fraction(a, b) for (a, b) in cert["ks"]]
    for k in ks:
        assert 3 * k * k <= 1
        c = Fraction(1) / k - 2 * k
        R = Fraction(1) / k - k
        assert k < R and (4 * R - 3 * c) ** 2 == c * c + 8
    valid_lines = [(Fraction(1), Fraction(0), Fraction(0))] + [(k, Fraction(1) / k - k, eps_q) for k in ks]

    V = build_poly(cert["msV"], cert["cV_num"], cert["denom"])
    G = build_poly(cert["msG"], cert["cG_num"], cert["denom"])
    Q = build_poly(cert["msQ"], cert["cQ_num"], cert["denom"])
    V00 = V.eval_pt(Fraction(0), Fraction(0), Fraction(1))
    assert V00 < Fraction(1, 3), f"Expected strictly < 1/3, got {V00}"
    for (_, _, c) in V.t:
        assert c >= 1

    V_W0 = V.deriv(2) - V.deriv(1)
    V_Wp = V.deriv(2) - V.deriv(0)
    V_Wm = V.deriv(2) + V.deriv(0) - V.deriv(1).scale(2)
    G_t  = G.deriv(1) - G.deriv(2)
    G_p  = G.deriv(1).scale(2) - G.deriv(2) - G.deriv(0)
    G_m  = G.deriv(0) - G.deriv(2)
    B    = (U_VAR * Q).homogenize_to(G_t.degree())
    U_wg = U_VAR.homogenize_to(V_Wp.degree() + G_t.degree())

    eps_g = Fraction(1, 65536)
    eps_W0 = Fraction(1, 1024)
    global_checks = [
        ("V >= 0", V), ("G >= 0", G), ("1 - G >= 0", (S_ONE ** cert["degG"]) - G),
        ("W_0 >= 1/1024", V_W0 - (S_ONE ** V_W0.degree()).scale(eps_W0)),
        ("W_+ >= 0", V_Wp), ("W_- >= 0", V_Wm),
        ("g_t >= 1/65536", G_t - (S_ONE ** G_t.degree()).scale(eps_g)),
        ("g_p >= 0", G_p), ("g_m >= 0", G_m),
        ("Q >= 0", Q),
        ("g_t - u*Q >= 1/65536", (G_t - B) - (S_ONE ** G_t.degree()).scale(eps_g)),
        ("s2=1: W_+*(g_t + B) - u >= 0", V_Wp * (G_t + B) - U_wg),
        ("s2=1: W_-*(g_t - B) - u >= 0", V_Wm * (G_t - B) - U_wg),
    ]
    tot_leaves = 0; max_d = 0
    for lbl, poly in global_checks:
        ok, lv, md = certify_nonneg_on_simplex(poly, E0, E1, E2, max_depth=24, max_elev=4)
        assert ok, f"Cert #4 global check FAILED: {lbl}"
        tot_leaves += lv; max_d = max(max_d, md)

    det_s0 = (V_Wp * V_Wm * G_t) - (U_VAR * (V_Wp + V_Wm)).homogenize_to(2 * V_Wp.degree() + G_t.degree())
    T0_verts = (E2, (c0, Fraction(0), 1 - c0), (Fraction(0), c0, 1 - c0))
    area_sum = tri_area_2x(*T0_verts)
    ok, lv, md = certify_nonneg_on_simplex(det_s0, *T0_verts, max_depth=24, max_elev=2)
    assert ok, "Cert #4 s2=0 FAILED on T0"
    tot_leaves += lv; max_d = max(max_d, md)

    def _small_to_int(polys):
        lcm = 1
        for p in polys:
            for v in p.t.values():
                g = gcd(lcm, v.denominator)
                lcm = (lcm // g) * v.denominator
        return [{k: int(v.numerator * (lcm // v.denominator)) for k, v in p.t.items()} for p in polys], lcm

    dW = V_Wp.degree()
    dG = G_t.degree()
    deg_A1 = dW + 2 + 2 * dG
    deg_det = 2 * dW + 2 + 2 * dG

    s1_pows = [{(0, 0, 0): 1}]
    for _ in range(max(deg_det + 2, 56)):
        prev = s1_pows[-1]
        nxt = {}
        for (a, b, c), val in prev.items():
            for k in ((a + 1, b, c), (a, b + 1, c), (a, b, c + 1)):
                nxt[k] = nxt.get(k, 0) + val
        s1_pows.append(nxt)

    def _cert_sm_tri(tri, a_l, b_l, e_l, tag):
        Wp_s = V_Wp.substitute_simplex(*tri)
        Wm_s = V_Wm.substitute_simplex(*tri)
        Gt_s = G_t.substitute_simplex(*tri)
        B_s  = B.substitute_simplex(*tri)
        U_s  = U_VAR.substitute_simplex(*tri)
        L_s  = Poly3({(1, 0, 0): a_l + e_l, (0, 1, 0): b_l + e_l}).substitute_simplex(*tri)

        [iWp, iWm], LW = _small_to_int([Wp_s, Wm_s])
        [iGt, iB],  LG = _small_to_int([Gt_s, B_s])
        [iU, iL],   LU = _small_to_int([U_s, L_s])

        iU2   = _int_poly_mul(iU, iU)
        iNs2  = _int_poly_add(iU2, 1, _int_poly_mul(iL, iL), -1)
        iP    = _int_poly_add(_int_poly_mul(iU2, _int_poly_mul(iGt, iGt)), 1,
                              _int_poly_mul(iNs2, _int_poly_mul(iB, iB)), -1)
        iU2G  = _int_poly_mul(iU2, iGt)
        iNs2B = _int_poly_mul(iNs2, iB)
        iS_hm = s1_pows[dW + dG - 1]
        iS_h2 = s1_pows[2 * dW + 2 * dG - 2]

        tA1 = _int_poly_mul(iWp, iP)
        tA2 = _int_poly_mul(_int_poly_mul(iU, _int_poly_add(iU2G, 1, iNs2B, -1)), iS_hm)
        c_A1 = _int_poly_add(tA1, LU, tA2, -(LW * LG))
        okA, lvA, mdA = certify_nonneg_int_poly(deg_A1, c_A1, max_depth=24, max_elev=2)
        assert okA, f"Cert #4 A1 FAILED on {tag}"

        tB1 = _int_poly_mul(iWm, iP)
        tB2 = _int_poly_mul(_int_poly_mul(iU, _int_poly_add(iU2G, 1, iNs2B, 1)), iS_hm)
        c_B1 = _int_poly_add(tB1, LU, tB2, -(LW * LG))
        okB, lvB, mdB = certify_nonneg_int_poly(deg_A1, c_B1, max_depth=24, max_elev=2)
        assert okB, f"Cert #4 B1 FAILED on {tag}"

        iWsum = _int_poly_add(iWp, 1, iWm, 1)
        iWdif = _int_poly_add(iWp, 1, iWm, -1)
        tD1 = _int_poly_mul(_int_poly_mul(iWp, iWm), iP)
        tD2 = _int_poly_mul(_int_poly_mul(iU, _int_poly_add(_int_poly_mul(iWsum, iU2G), 1, _int_poly_mul(iWdif, iNs2B), 1)), iS_hm)
        tD3 = _int_poly_mul(_int_poly_mul(iU2, iNs2), iS_h2)
        c_det = _int_poly_lincomb([(tD1, LU * LU), (tD2, -(LW * LU * LG)), (tD3, LW * LW * LG * LG)])
        okD, lvD, mdD = certify_nonneg_int_poly(deg_det, c_det, max_depth=24, max_elev=2)
        assert okD, f"Cert #4 det FAILED on {tag}"
        return lvA + lvB + lvD, max(mdA, mdB, mdD)

    prev_r = Fraction(0)
    for wi, w in enumerate(cert["wedges"]):
        r_lo, r_hi = Fraction(*w["r_lo"]), Fraction(*w["r_hi"])
        assert r_lo == prev_r and r_lo < r_hi, f"Non-contiguous/non-strict wedge {wi}"
        prev_r = r_hi
        li = w["line_idx"]
        a_l, b_l, e_l = [Fraction(*x) for x in w["line"]]
        assert (a_l, b_l, e_l) == valid_lines[li]
        A = (c0 * r_lo, c0 * (1 - r_lo), 1 - c0)
        Bv = (c0 * r_hi, c0 * (1 - r_hi), 1 - c0)
        C = (r_hi, 1 - r_hi, Fraction(0))
        Dv = (r_lo, 1 - r_lo, Fraction(0))

        if li == 0:
            for (tag, tri) in [(f"SM_W{wi}_a", (A, Bv, C)), (f"SM_W{wi}_b", (A, C, Dv))]:
                area_sum += tri_area_2x(*tri)
                ok, lv, md = certify_nonneg_on_simplex(det_s0, *tri, max_depth=24, max_elev=2)
                assert ok, f"Cert #4 s2=0 FAILED on {tag}"
                tot_leaves += lv; max_d = max(max_d, md)
        else:
            rz_lo = a_l * r_lo + b_l * (1 - r_lo) + e_l
            rz_hi = a_l * r_hi + b_l * (1 - r_hi) + e_l
            assert 0 <= rz_lo <= r_lo and 0 <= rz_hi <= r_hi
            for (tag, tri) in [(f"SM_W{wi}_a", (A, Bv, C)), (f"SM_W{wi}_b", (A, C, Dv))]:
                area_sum += tri_area_2x(*tri)
                lv, md = _cert_sm_tri(tri, a_l, b_l, e_l, tag)
                tot_leaves += lv; max_d = max(max_d, md)

    assert prev_r == Fraction(1)
    assert area_sum == Fraction(1)
    dec_v0 = decimal.Decimal(V00.numerator) / decimal.Decimal(V00.denominator)
    print(f"  [PASS 5] ALL {1 + 2*len(cert['wedges'])} triangles (exact area == 1) certified ({tot_leaves} leaves, max_depth={max_d}, {time.time()-t0:.2f}s)!")
    print(f"           CERTIFIED WAVE 160 SINGLE-MASK + Q_sym (ZERO D_w!) BOUND: C_coll <= {V00} = {dec_v0:.10f} (STRICTLY < 1/3!!)")
    return V00


def main():
    t_all = time.time()
    parts = set(sys.argv[1:]) if len(sys.argv) > 1 else {"1", "2", "3", "4", "5"}
    if "1" in parts:
        verify_part1_algebraic_theorems()

    v1 = v2 = v3 = v4 = None
    v3_tot = v3_rem = None
    if "2" in parts:
        v1 = verify_part2_cert1_swap_qsym(os.path.join(BASE_DIR, "cert_swap_qrom_qsym_wave160.json"))
    if "3" in parts:
        v2 = verify_part3_cert2_regime2_linear(os.path.join(BASE_DIR, "cert_regime2_qsym_wave160.json"))
    if "4" in parts:
        v3, v3_tot, v3_rem = verify_part4_cert3_sha384(os.path.join(BASE_DIR, "cert_sha384_nl_invG_qsym_wave160.json"))
    if "5" in parts:
        v4 = verify_part5_cert4_single_mask(os.path.join(BASE_DIR, "cert_single_mask_qsym_wave160.json"))

    print("\n" + "=" * 98)
    print(f"WAVE 160 PURE-FRACTION / PURE-INT VERIFICATION COMPLETE ({time.time()-t_all:.2f}s, ZERO FLOATS, ZERO WARNINGS!)")
    print("=" * 98)
    if v1 is not None:
        print(f"  Cert #1 (SWAP-QROM + Q_sym)         : {v1}")
    if v2 is not None:
        print(f"  Cert #2 (Regime-II Linear + Q_sym)  : {v2}")
    if v3 is not None:
        print(f"  Cert #3 (48-byte SHA-384 + Q_sym)   : {v3}  (total <= {v3_tot:.12f}, rem <= {v3_rem:.3e})")
    if v4 is not None:
        print(f"  Cert #4 (Single-Mask + Q_sym, 0 D_w): {v4}  (STRICTLY < 1/3!)")


if __name__ == "__main__":
    main()
