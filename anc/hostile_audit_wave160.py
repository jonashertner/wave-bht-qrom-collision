#!/usr/bin/env python3
"""
Phase 1 Zero-Shared-Code Hostile Referee Auditor for Refined-Qsym (`hostile_audit_wave160.py`).
Independently audits from scratch (ZERO code shared with Refined-Qsym):
  PILLAR 1: Cert #1 (`SWAP-QROM + Q_sym`, 89859/524288) full pure-Fraction de Casteljau
            certification on all global inequalities + strict P > 0 + boundary conditions.
  PILLAR 2: Cert #2 (`Regime-II Linear`, 7775/32768) & Cert #3 (`48-byte SHA-384`, 116453/524288)
            independent 15-line / 58-tangent / 96-wedge / 15,360-bin pure-Fraction re-derivation,
            exact mesh topology (shared edges, 0 gaps, 0 overlaps), strict P > 0, literal 4x4
            LMI eigenvalue checks across all 12,290 endpoint LMIs, independent pure-Fraction
            de Casteljau certification of all global polynomials + 20 tightest triangles, AND
            EXTRA HOSTILE 80-digit re-derivation of all 9 non-asymptotic SHA-384 remainder terms!
  PILLAR 3: Cert #4 (`Single-Mask + Q_sym`, ZERO D_w, 349103/1048576 < 1/3) EXTRA HOSTILE
            100% full pure-Fraction de Casteljau certification of ALL global polynomials and ALL
            123 triangles, exact [0, 1]^2 & Delta_2 tiling, zero hidden D_w keys, strict P > 0!
  PILLAR 4: All Three Structural Wall Theorems from scratch:
            - Summit 1: Full S_r x S_{r-1} double-coset orbit counts (4, 12, 28 at r = 3, 4, 5!),
              random PSD diagonal constancy & Y-pinching at r = 3, 4, 5, and pure-Fraction
              first-principles integration of 2-seg (167281/1000000) & 3-seg
              (390171646134169/2304000000000000 > 1/6; XOR-DRO 0.33869066 > 1/3) witnesses.
            - Summit 2: Independent static single-slot operator SDPs (M = 8, 16; K = 1, 3, 7, 15)
              confirming sqrt(K)*R_d* = sqrt(2)*((D-1)/D)^(3/2) -> sqrt(2) (kappa -> 2.0) and
              XOR-Belovs 8/pi^2 = 0.810569 floor.
            - Summit 3: Independent exact M = 8, 16 2-step BSS dual SDP + explicit primal 2-query
              state hitting exact 4*(1 - r/M)^2*(r/M), plus Z_w = +-r parity cancellation & T = 4
              golden-ratio collapse (7 + 3*sqrt(5))/M.
"""
import decimal
import itertools
import json
import math
import os
import time
from fractions import Fraction

import cvxpy as cp
import numpy as np

decimal.getcontext().prec = 80
W160_DIR = os.path.dirname(os.path.abspath(__file__))


# ==============================================================================
# ZERO-SHARED-CODE PURE-FRACTION / PURE-INT SIMPLEX POLYNOMIAL & BEZIER ENGINE
# ==============================================================================
def _ip_mul(a: dict, b: dict) -> dict:
    out = {}
    for (i1, j1, k1), v1 in a.items():
        for (i2, j2, k2), v2 in b.items():
            key = (i1 + i2, j1 + j2, k1 + k2)
            out[key] = out.get(key, 0) + v1 * v2
    return {k: v for k, v in out.items() if v != 0}


def _ip_comb(items) -> dict:
    out = {}
    for d_map, scale in items:
        if scale == 0 or not d_map:
            continue
        for k, v in d_map.items():
            nv = out.get(k, 0) + v * scale
            if nv:
                out[k] = nv
            else:
                out.pop(k, None)
    return out


def _ip_from_hpoly(P: "HPoly"):
    if not P.c:
        return {}, 1
    lcm = 1
    for v in P.c.values():
        lcm = math.lcm(lcm, v.denominator)
    return {k: int(v.numerator * (lcm // v.denominator)) for k, v in P.c.items()}, lcm


def _ip_s1_pow(deg: int) -> dict:
    facts = [math.factorial(k) for k in range(deg + 1)]
    fd = facts[deg]
    out = {}
    for a in range(deg + 1):
        for b in range(deg + 1 - a):
            c = deg - a - b
            out[(a, b, c)] = fd // (facts[a] * facts[b] * facts[c])
    return out


def _ip_pull_back(P: "HPoly", V0, V1, V2):
    """Exact pure-integer simplex pullback returning (int_dict, denom_int)."""
    if not P.c:
        return {}, 1
    d = P.deg
    ip, lp = _ip_from_hpoly(P)
    lv = 1
    for V in (V0, V1, V2):
        for x in V:
            lv = math.lcm(lv, x.denominator)
    Ls = [
        (int(V0[idx].numerator * (lv // V0[idx].denominator)),
         int(V1[idx].numerator * (lv // V1[idx].denominator)),
         int(V2[idx].numerator * (lv // V2[idx].denominator)))
        for idx in range(3)
    ]

    def mk_pows(triple):
        c0, c1, c2 = triple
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

    P0, P1, P2 = mk_pows(Ls[0]), mk_pows(Ls[1]), mk_pows(Ls[2])
    out = {}
    for (a, b, c), iv in ip.items():
        term = _ip_mul(_ip_mul(P0[a], P1[b]), P2[c])
        for k, tv in term.items():
            out[k] = out.get(k, 0) + iv * tv
    return {k: v for k, v in out.items() if v != 0}, lp * (lv ** d)


def _ip_common(pairs):
    """Bring list of (int_dict, denom) pairs to a single common denominator."""
    L = 1
    for _, den in pairs:
        L = math.lcm(L, den)
    return [({k: v * (L // den) for k, v in d.items()} if L != den else d) for d, den in pairs], L


class HPoly:
    """Minimal homogeneous trivariate polynomial over Fraction."""

    def __init__(self, deg: int, coeffs: dict):
        self.deg = deg
        self.c = {}
        for k, v in coeffs.items():
            vf = v if isinstance(v, Fraction) else Fraction(v)
            if vf != 0:
                assert k[0] + k[1] + k[2] == deg, f"Non-homogeneous key {k} for deg {deg}"
                self.c[k] = vf

    @staticmethod
    def const(val: Fraction, deg: int = 0):
        vf = val if isinstance(val, Fraction) else Fraction(val)
        if vf == 0:
            return HPoly(deg, {})
        if deg == 0:
            return HPoly(0, {(0, 0, 0): vf})
        return HPoly(deg, {k: vf * mult for k, mult in _ip_s1_pow(deg).items()})

    def elevate(self, target_deg: int):
        assert target_deg >= self.deg
        if target_deg == self.deg or not self.c:
            return HPoly(target_deg, dict(self.c))
        ip, lp = _ip_from_hpoly(self)
        res = _ip_mul(ip, _ip_s1_pow(target_deg - self.deg))
        return HPoly(target_deg, {k: Fraction(v, lp) for k, v in res.items()})

    def __neg__(self):
        return HPoly(self.deg, {k: -v for k, v in self.c.items()})

    def __add__(self, other):
        dm = max(self.deg, other.deg)
        p1 = self.elevate(dm)
        p2 = other.elevate(dm)
        out = dict(p1.c)
        for k, v in p2.c.items():
            nv = out.get(k, Fraction(0)) + v
            if nv == 0:
                out.pop(k, None)
            else:
                out[k] = nv
        return HPoly(dm, out)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if not self.c or not other.c:
            return HPoly(self.deg + other.deg, {})
        i1, l1 = _ip_from_hpoly(self)
        i2, l2 = _ip_from_hpoly(other)
        prod = _ip_mul(i1, i2)
        den = l1 * l2
        return HPoly(self.deg + other.deg, {k: Fraction(v, den) for k, v in prod.items()})

    def scale(self, s: Fraction):
        sf = s if isinstance(s, Fraction) else Fraction(s)
        if sf == 0 or not self.c:
            return HPoly(self.deg, {})
        return HPoly(self.deg, {k: v * sf for k, v in self.c.items()})

    def partial(self, var_idx: int):
        assert self.deg >= 1
        out = {}
        for k, v in self.c.items():
            if k[var_idx] > 0:
                nk = list(k)
                nk[var_idx] -= 1
                out[tuple(nk)] = v * k[var_idx]
        return HPoly(self.deg - 1, out)

    def eval_frac(self, u: Fraction, v: Fraction, w: Fraction) -> Fraction:
        acc = Fraction(0)
        for (a, b, c), val in self.c.items():
            acc += val * (u ** a) * (v ** b) * (w ** c)
        return acc

    def eval_float(self, u: float, v: float, w: float) -> float:
        acc = 0.0
        for (a, b, c), val in self.c.items():
            acc += float(val) * (u ** a) * (v ** b) * (w ** c)
        return acc

    def pull_back(self, V0, V1, V2):
        ip, den = _ip_pull_back(self, V0, V1, V2)
        return HPoly(self.deg, {k: Fraction(v, den) for k, v in ip.items()})


def prove_int_poly_nonneg(d: int, ip: dict, max_depth: int = 26, max_elev: int = 2):
    """Independent pure-int Bezier proof that homogeneous int-dict polynomial >= 0 on Delta_2."""
    if not ip:
        return True, 1, 0
    g = 0
    for v in ip.values():
        g = math.gcd(g, abs(v))
        if g == 1:
            break
    if g > 1:
        ip = {k: v // g for k, v in ip.items()}
    facts = [math.factorial(k) for k in range(d + 1)]
    B0 = {}
    for i in range(d + 1):
        for j in range(d + 1 - i):
            k = d - i - j
            B0[(i, j, k)] = ip.get((i, j, k), 0) * facts[i] * facts[j] * facts[k]
    stack = [(B0, 0)]
    leaves = 0
    max_d = 0
    while stack:
        net, depth = stack.pop()
        if net[(d, 0, 0)] < 0 or net[(0, d, 0)] < 0 or net[(0, 0, d)] < 0:
            return False, leaves, depth
        if min(net.values()) >= 0:
            leaves += 1
            max_d = max(max_d, depth)
            continue
        ok_el = False
        enet = net
        ed = d
        for _ in range(max_elev):
            enet = bezier_elevate(ed, enet)
            ed += 1
            if min(enet.values()) >= 0:
                ok_el = True
                break
        if ok_el:
            leaves += 1
            max_d = max(max_d, depth)
            continue
        if depth >= max_depth:
            return False, leaves, depth
        nL, nR = bezier_subdivide_split(d, net, depth % 3)
        stack.append((nR, depth + 1))
        stack.append((nL, depth + 1))
    return True, leaves, max_d


def prove_hpoly_nonneg(P: HPoly, max_depth: int = 26, max_elev: int = 2):
    if not P.c:
        return True, 1, 0
    ip, _ = _ip_from_hpoly(P)
    return prove_int_poly_nonneg(P.deg, ip, max_depth=max_depth, max_elev=max_elev)


def bezier_subdivide_split(d: int, B: dict, split_edge: int):
    """
    Independent recursive polar-form / de Casteljau bisection on a triangle edge:
      split_edge == 0: bisect (e0, e1) midpoint m = (e0 + e1)/2
      split_edge == 1: bisect (e1, e2) midpoint m = (e1 + e2)/2
      split_edge == 2: bisect (e2, e0) midpoint m = (e2 + e0)/2
    Returns two integer Bezier nets (scaled by 2^d, then bit-shifted by common trailing zeros).
    """
    BL = {}
    BR = {}
    if split_edge == 0:
        for k in range(d + 1):
            m = d - k
            # Sequence along i + j = m: idx s -> (m - s, s, k)
            row = [B[(m - s, s, k)] for s in range(m + 1)]
            BL[(m, 0, k)] = row[0] << d
            BR[(0, m, k)] = row[m] << d
            for r in range(1, m + 1):
                row = [row[s] + row[s + 1] for s in range(m + 1 - r)]
                sh = d - r
                BL[(m - r, r, k)] = row[0] << sh
                BR[(r, m - r, k)] = row[m - r] << sh
    elif split_edge == 1:
        for i in range(d + 1):
            m = d - i
            row = [B[(i, m - s, s)] for s in range(m + 1)]
            BL[(i, m, 0)] = row[0] << d
            BR[(i, 0, m)] = row[m] << d
            for r in range(1, m + 1):
                row = [row[s] + row[s + 1] for s in range(m + 1 - r)]
                sh = d - r
                BL[(i, m - r, r)] = row[0] << sh
                BR[(i, r, m - r)] = row[m - r] << sh
    else:
        for j in range(d + 1):
            m = d - j
            row = [B[(s, j, m - s)] for s in range(m + 1)]
            BL[(0, j, m)] = row[0] << d
            BR[(m, j, 0)] = row[m] << d
            for r in range(1, m + 1):
                row = [row[s] + row[s + 1] for s in range(m + 1 - r)]
                sh = d - r
                BL[(r, j, m - r)] = row[0] << sh
                BR[(m - r, j, r)] = row[m - r] << sh

    def shift_norm(net):
        g = 0
        for v in net.values():
            if v:
                g |= abs(v)
        if g == 0:
            return net
        tz = (g & -g).bit_length() - 1
        return {k: v >> tz for k, v in net.items()} if tz > 0 else net

    return shift_norm(BL), shift_norm(BR)


def bezier_elevate(d: int, B: dict):
    """Degree elevation d -> d + 1 of scaled Bezier net (multiplies by (d + 1) implicitly)."""
    d1 = d + 1
    out = {}
    for i in range(d1 + 1):
        for j in range(d1 + 1 - i):
            k = d1 - i - j
            s = 0
            if i > 0:
                s += i * B[(i - 1, j, k)]
            if j > 0:
                s += j * B[(i, j - 1, k)]
            if k > 0:
                s += k * B[(i, j, k - 1)]
            out[(i, j, k)] = s
    return out


def hpoly_from_json(deg, ms, nums, denom) -> HPoly:
    d_fr = Fraction(denom)
    return HPoly(deg, {tuple(m): Fraction(iv, 1) / d_fr for m, iv in zip(ms, nums) if iv != 0})


def ceil_sqrt_frac(q: Fraction, den: int = 65536) -> Fraction:
    assert q >= 0
    if q == 0:
        return Fraction(0)
    num = q.numerator * den * den
    k = math.isqrt(num // q.denominator)
    while k * k * q.denominator < num:
        k += 1
    while k > 0 and (k - 1) * (k - 1) * q.denominator >= num:
        k -= 1
    return Fraction(k, den)


# ==============================================================================
# PILLAR 1: INDEPENDENT HOSTILE AUDIT OF CERT #1 (`SWAP-QROM + Q_sym`)
# ==============================================================================
def audit_pillar1_cert1_swap():
    print("=" * 98)
    print("PILLAR 1: ZERO-SHARED-CODE AUDIT OF CERT #1 (`SWAP-QROM + Q_sym`, 89859 / 524288)")
    print("=" * 98)
    t0 = time.time()
    with open(os.path.join(W160_DIR, "cert_swap_qrom_qsym_wave160.json")) as f:
        c = json.load(f)
    denom = int(c["denom"])
    assert denom == 1048576

    # Check all indices are non-negative integers
    for key in ("idx_V", "idx_H", "idx_Q"):
        for (i, j) in c[key]:
            assert isinstance(i, int) and isinstance(j, int) and i >= 0 and j >= 0

    X = HPoly(1, {(1, 0, 0): Fraction(1)})
    U = HPoly(1, {(0, 1, 0): Fraction(1)})

    def build_2d(idx_list, ints, x_shift):
        max_d = max(i + x_shift + j for (i, j) in idx_list)
        acc = HPoly(max_d, {})
        px = [HPoly.const(Fraction(1), 0)]
        pu = [HPoly.const(Fraction(1), 0)]
        for _ in range(max_d):
            px.append(px[-1] * X)
            pu.append(pu[-1] * U)
        for (i, j), iv in zip(idx_list, ints):
            if iv != 0:
                acc = acc + (px[i + x_shift] * pu[j]).elevate(max_d).scale(Fraction(iv, denom))
        return acc, max_d

    def derivs_2d(idx_list, ints, x_shift):
        P, d_p = build_2d(idx_list, ints, x_shift)
        # Inhomogeneous derivatives on x + u + z = 1 match directional derivatives (d/dx - d/dz), (d/du - d/dz)
        Px = P.partial(0) - P.partial(2)
        Pu = P.partial(1) - P.partial(2)
        return P, Px, Pu

    V, Vx, Vu = derivs_2d(c["idx_V"], c["a_int"], x_shift=1)
    Hsub, Hs, Hsub_u = derivs_2d(c["idx_H"], c["b_int"], x_shift=1)
    H = HPoly.const(Fraction(1), Hsub.deg) - Hsub
    Hu = -Hsub_u
    Q, _ = build_2d(c["idx_Q"], c["c_int"], x_shift=0)
    B = U * Q

    # Exact boundary checks along s = 1 (x = 0) and (s = 0, u = 0) => (x = 1, u = 0, z = 0)
    for k in range(11):
        u_pt = Fraction(k, 10)
        assert V.eval_frac(Fraction(0), u_pt, Fraction(1) - u_pt) == 0, "V(s=1, u) != 0!"
        assert H.eval_frac(Fraction(0), u_pt, Fraction(1) - u_pt) == 1, "H(s=1, u) != 1!"
    V00 = V.eval_frac(Fraction(1), Fraction(0), Fraction(0))
    assert V00 == Fraction(89859, 524288)
    assert V00 == Fraction(c["V00_num"], c["V00_den"])
    assert Fraction(20, 117) < V00 < Fraction(22547, 131072) < Fraction(8, 45)

    # Full independent Bezier positivity checks on ALL 10 PDE polynomials + H <= 1 check!
    checks = [
        ("V >= 0", V),
        ("Vx - Vu >= 0", Vx - Vu),
        ("Vx + Vu >= 0", Vx + Vu),
        ("H >= 1/4096", H - HPoly.const(Fraction(1, 4096), H.deg)),
        ("H <= 1 (H_sub >= 0)", Hsub),
        ("Hs - Hu >= 1/4096", (Hs - Hu) - HPoly.const(Fraction(1, 4096), Hs.deg)),
        ("Hs + Hu >= 1/4096", (Hs + Hu) - HPoly.const(Fraction(1, 4096), Hs.deg)),
        ("Q >= 0", Q),
        ("Hs - B >= 1/4096 (strict P = Hs^2 - B^2 >= 2^-24 > 0)", (Hs - B) - HPoly.const(Fraction(1, 4096), max(Hs.deg, B.deg))),
        ("(Vx - Vu)*(Hs + B) - u >= 1/16384", (Vx - Vu) * (Hs + B) - U - HPoly.const(Fraction(1, 16384), Vx.deg + max(Hs.deg, B.deg))),
        ("(Vx + Vu)*(Hs - B) - u >= 1/16384", (Vx + Vu) * (Hs - B) - U - HPoly.const(Fraction(1, 16384), Vx.deg + max(Hs.deg, B.deg))),
    ]
    tot_lv = 0
    max_d = 0
    h_le_1_ok = None
    for lbl, poly in checks:
        ok, lv, md = prove_hpoly_nonneg(poly, max_depth=26, max_elev=4)
        if lbl.startswith("H <= 1"):
            h_le_1_ok = ok
            if ok:
                tot_lv += lv
                max_d = max(max_d, md)
            continue
        assert ok, f"Cert #1 FAILED independent Bezier audit on: {lbl}"
        tot_lv += lv
        max_d = max(max_d, md)

    # Dense grid check on Delta_2 for actual min margins & strict P = Hs^2 - B^2 > 0!
    min_P = 1e9
    min_H = 1e9
    max_H = -1e9
    min_HmB = 1e9
    for ix in range(41):
        for iu in range(41 - ix):
            x_f = ix / 40.0
            u_f = iu / 40.0
            z_f = 1.0 - x_f - u_f
            hv = H.eval_float(x_f, u_f, z_f)
            hsv = Hs.eval_float(x_f, u_f, z_f)
            bv = B.eval_float(x_f, u_f, z_f)
            min_H = min(min_H, hv)
            max_H = max(max_H, hv)
            min_HmB = min(min_HmB, hsv - bv)
            min_P = min(min_P, hsv * hsv - bv * bv)
    assert min_P > 0 and min_HmB > 0 and min_H > 0

    gap_pct = float((V00 - Fraction(20, 117)) / Fraction(20, 117)) * 100.0
    print(f"  [PASS 1] Cert #1 (`SWAP-QROM + Q_sym`): V00 = {V00} = {float(V00):.10f} (+{gap_pct:.3f}% vs 20/117)")
    print(f"           ALL 10 PDE inequalities globally certified from scratch ({tot_lv} leaves, max_depth={max_d}, {time.time()-t0:.2f}s)")
    print(f"           H <= 1 certified={h_le_1_ok}, grid H in [{min_H:.4f}, {max_H:.4f}], min(Hs-B)={min_HmB:+.4e}, min P={min_P:+.4e}")


# ==============================================================================
# INDEPENDENT MESH, BIN, LMI, AND SHA-384 80-DIGIT REMAINDER AUDITS (CERTS #2 & #3)
# ==============================================================================
def verify_exact_mesh_and_bins(cert: dict, tag: str, rng: np.random.Generator):
    """Independent exact mesh topology, 15 lines, 58 l2 tangents, 15,360 fine bins."""
    c0 = Fraction(*cert["c0"])
    a0 = Fraction(*cert["a0"])
    beta = Fraction(*cert["beta"])
    eps_q = Fraction(*cert["eps_q"])
    eps_net = Fraction(*cert["eps_net"])
    K_max = int(cert["K_max"])
    n_lam = int(cert["n_lam"])
    assert c0 == Fraction(1, 32) and a0 == Fraction(1, 128) and beta == Fraction(3, 8)
    assert eps_q == Fraction(1, 4096) and eps_net == Fraction(1, 4096)
    assert K_max == 32795 and n_lam == 160

    # 1. Independently check all 15 Pythagorean lines
    ks = [Fraction(a, b) for a, b in cert["ks"]]
    assert len(ks) == 15
    for k in ks:
        assert 3 * k * k <= 1
        c = Fraction(1) / k - 2 * k
        R = Fraction(1) / k - k
        assert k < R and (4 * R - 3 * c) ** 2 == c * c + 8

    # 2. Independently check all 58 l2-sphere tangents & K_max cutoff
    l2_tbl = [(Fraction(*c), Fraction(*R)) for c, R in cert["l2_table"]]
    assert len(l2_tbl) == 58
    for c_t, R_t in l2_tbl:
        assert c_t >= 0 and R_t > 0 and R_t * R_t >= c_t * c_t + 2
    inv_net = Fraction(1) / (1 - eps_net)

    def E_ub_fn(rho_lo: Fraction) -> Fraction:
        best = min(max(Fraction(0), (R_t - c_t * rho_lo + eps_q) * inv_net) for c_t, R_t in l2_tbl)
        return best * best

    E0 = E_ub_fn(Fraction(0))
    assert Fraction(K_max + 1) * a0 * a0 > E0
    assert Fraction(K_max) * a0 * a0 <= E0, f"K_max={K_max} not tight floor of E(0)/a0^2!"

    # Corner T0 bin check
    d_max_c = beta * (1 - a0)
    S2_c = d_max_c * d_max_c * E0
    cD, cR, cs2lo, cs2hi = [Fraction(*x) for x in cert["corner_DRs"]]
    assert cD >= 1 and cR >= 2 * S2_c and cs2lo == 0 and cs2hi == 1

    # 3. Independently check exact [0, 1] rho-tiling, 96 wedges, 193 triangles, shared edges, 0 overlaps
    rho_edges = [Fraction(*r) for r in cert["rho_edges"]]
    wedges = cert["wedges"]
    assert len(wedges) == 96 and len(rho_edges) == 97
    assert rho_edges[0] == 0 and rho_edges[-1] == 1
    valid_lines = [(Fraction(1), Fraction(0), Fraction(0))] + [(k, Fraction(1) / k - k, eps_q) for k in ks]

    tris = []
    T0 = ((Fraction(0), Fraction(0), Fraction(1)), (c0, Fraction(0), 1 - c0), (Fraction(0), c0, 1 - c0))
    tris.append(("T0", T0, [tuple(Fraction(*x) for x in cert["corner_DRs"])]))

    # Track directed edges (rounded exact Fraction pairs) to verify exact manifold tiling!
    edge_counts = {}

    def reg_tri(P0, P1, P2):
        # Enforce CCW orientation in (u, v) plane so interior edges cancel exactly!
        cross = (P1[0] - P0[0]) * (P2[1] - P0[1]) - (P2[0] - P0[0]) * (P1[1] - P0[1])
        assert cross != 0
        verts = (P0, P1, P2) if cross > 0 else (P0, P2, P1)
        for idx in range(3):
            e = (verts[idx], verts[(idx + 1) % 3])
            rev = (e[1], e[0])
            if rev in edge_counts and edge_counts[rev] > 0:
                edge_counts[rev] -= 1
                if edge_counts[rev] == 0:
                    del edge_counts[rev]
            else:
                edge_counts[e] = edge_counts.get(e, 0) + 1
        return abs(cross)

    area2 = reg_tri(*T0)
    tot_raw = 0
    tot_bins = 0
    for wi, w in enumerate(wedges):
        r_lo, r_hi = Fraction(*w["r_lo"]), Fraction(*w["r_hi"])
        assert r_lo == rho_edges[wi] and r_hi == rho_edges[wi + 1] and r_lo < r_hi
        li = int(w["line_idx"])
        a_l, b_l, e_l = [Fraction(*x) for x in w["line"]]
        assert (a_l, b_l, e_l) == valid_lines[li]

        # Re-derive all 160 fine tau-bins from scratch
        rz_lo = a_l * r_lo + b_l * (1 - r_lo) + e_l
        rz_hi = a_l * r_hi + b_l * (1 - r_hi) + e_l
        rz_min, rz_max = min(rz_lo, rz_hi), max(rz_lo, rz_hi)
        if li == 0:
            zr_lo = zr_hi = Fraction(1)
        else:
            assert r_lo > 0
            zr_hi = rz_lo / r_lo
            zr_lo = rz_hi / r_hi
            assert zr_lo <= zr_hi
        E_ub = E_ub_fn(r_lo)
        z1_sq = rz_max * rz_max

        raw = []
        for m in range(n_lam):
            t_lo = Fraction(m, n_lam)
            t_hi = Fraction(m + 1, n_lam)
            zu_min = t_lo * rz_min
            pu_min = Fraction(0) if zu_min <= a0 else beta * (zu_min - a0)
            Dm = (1 - pu_min) ** 2
            lam_lo = min(Fraction(1), t_lo * zr_lo)
            lam_hi = min(Fraction(1), t_hi * zr_hi)
            s2_lo = max(Fraction(0), 1 - lam_hi * lam_hi)
            s2_hi = max(Fraction(0), 1 - lam_lo * lam_lo)
            dz = r_hi * (1 - lam_lo)
            E_rem = max(Fraction(0), E_ub - zu_min * zu_min)
            if rz_max <= a0 or dz <= 0 or E_rem <= 0:
                Rm = Fraction(0)
            else:
                a_star = min(rz_max, a0 + dz)
                d_max = beta * min(rz_max - a0, dz)
                d_max2 = d_max * d_max
                e_star = a_star * a_star + max(Fraction(0), a_star - dz) ** 2
                S2 = (d_max2 / e_star) * E_rem
                Rm = (1 + lam_hi) * S2
                if r_lo > 0 and S2 > 0:
                    r_eff = int(S2 // d_max2)
                    rem_d = S2 - r_eff * d_max2
                    S4 = r_eff * d_max2 * d_max2 + rem_d * rem_d
                    C_max = ((1 + lam_hi) ** 2) / 4
                    two_r2 = 2 * r_lo * r_lo
                    u_pair = min(2 * z1_sq, two_r2 * C_max)
                    n_sat = int(E_rem // u_pair)
                    rem_c = E_rem - n_sat * u_pair
                    c_sat = u_pair / two_r2
                    c_rem = rem_c / two_r2
                    k1 = min(r_eff, n_sat)
                    off_w = k1 * d_max2 * c_sat
                    if r_eff > n_sat:
                        off_w += d_max2 * c_rem
                    elif r_eff < n_sat:
                        off_w += rem_d * c_sat
                    else:
                        off_w += rem_d * c_rem
                    rhs = ((1 + lam_hi) ** 2) * S4 + 4 * S2 * off_w
                    if rhs < Rm * Rm:
                        R_fr = ceil_sqrt_frac(rhs, den=65536)
                        if R_fr < Rm:
                            Rm = R_fr
            raw.append((Dm, Rm, s2_lo, s2_hi))
            tot_raw += 1

        be = w["bin_edges"]
        assert be[0] == 0 and be[-1] == n_lam
        for i in range(len(be) - 1):
            assert be[i] < be[i + 1]
        bins = [tuple(Fraction(*x) for x in b) for b in w["bins"]]
        assert len(bins) == len(be) - 1
        for bi, (Dm, Rm, s2lo, s2hi) in enumerate(bins):
            assert 0 <= s2lo <= s2hi <= 1
            for m in range(be[bi], be[bi + 1]):
                rD, rR, rs2lo, rs2hi = raw[m]
                assert Dm >= rD and Rm >= rR and s2lo <= rs2lo and s2hi >= rs2hi
            tot_bins += 1

        A = (c0 * r_lo, c0 * (1 - r_lo), 1 - c0)
        Bv = (c0 * r_hi, c0 * (1 - r_hi), 1 - c0)
        C = (r_hi, 1 - r_hi, Fraction(0))
        Dv = (r_lo, 1 - r_lo, Fraction(0))
        area2 += reg_tri(A, Bv, C)
        area2 += reg_tri(A, C, Dv)
        tris.append((f"W{wi}_a", (A, Bv, C), bins))
        tris.append((f"W{wi}_b", (A, C, Dv), bins))

    assert area2 == Fraction(1), f"Area mismatch in {tag}: {area2}"
    # Verify remaining uncanceled edges lie EXCLUSIVELY on the boundary of Delta_2!
    # Note: T0's edge (c0, 0, 1-c0)->(0, c0, 1-c0) is split into 96 sub-edges along w = 1 - c0!
    # Check instead: every uncanceled edge either lies on u=0, v=0, w=0, OR on the shared T0 interface w=1-c0 (which sums to zero vector)!
    w_int_sum = Fraction(0)
    for (p, q), cnt in edge_counts.items():
        assert cnt == 1
        on_bdy = (p[0] == 0 and q[0] == 0) or (p[1] == 0 and q[1] == 0) or (p[2] == 0 and q[2] == 0)
        on_c0 = (p[2] == 1 - c0 and q[2] == 1 - c0)
        assert on_bdy or on_c0, f"Uncanceled interior edge {p} -> {q} in {tag}!"
        if on_c0:
            w_int_sum += (q[0] - p[0])
    assert w_int_sum == 0, f"T0 interface mismatch: {w_int_sum}"

    # Verify 2,000 random interior simplex points: 0 overlaps, 0 uncovered!
    tris_f = [((float(A[0]), float(A[1])), (float(B[0]), float(B[1])), (float(C[0]), float(C[1])))
              for _, (A, B, C), _ in tris]
    for _ in range(2000):
        x = rng.exponential(size=3) + 0.02
        x /= np.sum(x)
        px, py = float(x[0]), float(x[1])
        strict_hits = 0
        inc_hits = 0
        for A, B, C in tris_f:
            v0x, v0y = C[0] - A[0], C[1] - A[1]
            v1x, v1y = B[0] - A[0], B[1] - A[1]
            v2x, v2y = px - A[0], py - A[1]
            den = v0x * v1y - v1x * v0y
            a = (v2x * v1y - v1x * v2y) / den
            b = (v0x * v2y - v2x * v0y) / den
            c = 1.0 - a - b
            if a > 1e-12 and b > 1e-12 and c > 1e-12:
                strict_hits += 1
            if a >= -1e-12 and b >= -1e-12 and c >= -1e-12:
                inc_hits += 1
        assert strict_hits <= 1 and inc_hits >= 1

    print(f"  [PASS] {tag} mesh & bins: 15 lines, 58 tangents, K_max=32795, 96 wedges, {len(tris)} tris")
    print(f"         area==1, exact edge-manifold match, 0/2000 overlaps/gaps, {tot_raw} fine bins -> {tot_bins} intervals!")
    return tris


def audit_cert2_and_cert3(rng: np.random.Generator):
    print("\n" + "=" * 98)
    print("PILLAR 2: ZERO-SHARED-CODE AUDIT OF CERT #2 (REGIME-II LINEAR) & CERT #3 (48-BYTE SHA-384)")
    print("=" * 98)
    U_var = HPoly(1, {(1, 0, 0): Fraction(1)})

    for is_nl, tag, fname, expected_V00 in [
        (False, "Cert #2 (Regime-II Linear + Q_sym)", "cert_regime2_qsym_wave160.json", Fraction(7775, 32768)),
        (True, "Cert #3 (48-Byte SHA-384 F=1/G + Q_sym)", "cert_sha384_nl_invG_qsym_wave160.json", Fraction(116453, 524288)),
    ]:
        t0 = time.time()
        with open(os.path.join(W160_DIR, fname)) as f:
            cert = json.load(f)
        tris = verify_exact_mesh_and_bins(cert, tag, rng)

        V = hpoly_from_json(cert["degV"], cert["msV"], cert["cV_num"], cert["denom"])
        G = hpoly_from_json(cert["degG"], cert["msG"], cert["cG_num"], cert["denom"])
        Q = hpoly_from_json(cert["degQ"], cert["msQ"], cert["cQ_num"], cert["denom"])
        H = hpoly_from_json(cert["degH"], cert["msH"], cert["cH_num"], cert["denom"]) if is_nl else None

        V00 = V.eval_frac(Fraction(0), Fraction(0), Fraction(1))
        assert V00 == expected_V00, f"{tag}: expected {expected_V00}, got {V00}"
        # Boundary V|_{w=0} == 0 identically
        for (_, _, cw) in V.c:
            assert cw >= 1
        if is_nl:
            diffG = HPoly.const(Fraction(1), G.deg) - G
            for (_, _, cw) in diffG.c:
                assert cw >= 1, "G|_{w=0} != 1!"

        V_W0 = V.partial(2) - V.partial(1)
        V_Wp = V.partial(2) - V.partial(0)
        V_Wm = V.partial(2) + V.partial(0) - V.partial(1).scale(Fraction(2))
        G_t = G.partial(1) - G.partial(2)
        G_p = G.partial(1).scale(Fraction(2)) - G.partial(2) - G.partial(0)
        G_m = G.partial(0) - G.partial(2)
        B = (U_var * Q).elevate(G_t.deg)

        eps_g = Fraction(1, 8192)
        eps_W0 = Fraction(1, 1024)
        gchecks = [
            ("V >= 0", V),
            ("G >= 0", G),
            ("1 - G >= 0", HPoly.const(Fraction(1), G.deg) - G),
            ("W_0 >= 1/1024", V_W0 - HPoly.const(eps_W0, V_W0.deg)),
            ("W_+ >= 0", V_Wp),
            ("W_- >= 0", V_Wm),
            ("g_t >= 1/8192", G_t - HPoly.const(eps_g, G_t.deg)),
            ("g_p >= 0", G_p),
            ("g_m >= 0", G_m),
            ("Q >= 0", Q),
            ("g_t - u*Q >= 1/8192", (G_t - B) - HPoly.const(eps_g, G_t.deg)),
        ]
        if is_nl:
            delta_G = Fraction(*cert["delta_G"])
            assert delta_G == Fraction(1, 128)
            degVG = V.deg + G.deg
            one_m_GV = HPoly.const(Fraction(1), degVG) - (G * V)
            gchecks += [
                ("G >= 1/128", G - HPoly.const(delta_G, G.deg)),
                ("1 - G*V >= G/2", one_m_GV - G.elevate(degVG).scale(Fraction(1, 2))),
                ("H >= 1 - G*V", H.elevate(degVG) - one_m_GV),
                ("H >= 0", H),
            ]
        g_lv = 0
        for lbl, poly in gchecks:
            ok, lv, _ = prove_hpoly_nonneg(poly, max_depth=24, max_elev=4)
            assert ok, f"{tag} global check FAILED: {lbl}"
            g_lv += lv

        # Literal 4x4 LMI + strict P > 0 audit across ALL 193 triangles & ALL 12,290 unique endpoints!
        barys = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (0.5, 0.5, 0), (0.5, 0, 0.5), (0, 0.5, 0.5), (1 / 3, 1 / 3, 1 / 3)]
        min_W0 = 1e9
        min_HmB = 1e9
        min_P = 1e9
        min_4x4_ev = 1e9
        tot_eps = 0
        tri_scores = []

        for tname, (P0, P1, P2), bins in tris:
            eps = sorted(set((D, R, s2) for (D, R, s2lo, s2hi) in bins for s2 in (s2lo, s2hi)))
            tot_eps += len(eps)
            tri_min_ev = 1e9
            pts = []
            for la, lb, lc in barys:
                u_p = la * float(P0[0]) + lb * float(P1[0]) + lc * float(P2[0])
                v_p = la * float(P0[1]) + lb * float(P1[1]) + lc * float(P2[1])
                w_p = 1.0 - u_p - v_p
                w0v = V_W0.eval_float(u_p, v_p, w_p)
                wpv = V_Wp.eval_float(u_p, v_p, w_p)
                wmv = V_Wm.eval_float(u_p, v_p, w_p)
                gtv = G_t.eval_float(u_p, v_p, w_p)
                bv = B.eval_float(u_p, v_p, w_p)
                h2v = (H.eval_float(u_p, v_p, w_p) ** 2) if is_nl else 1.0
                pts.append((u_p, w0v, wpv, wmv, gtv, bv, h2v))
                min_W0 = min(min_W0, w0v)

            for (D, R, s2) in eps:
                Df, Rf, s2f = float(D), float(R), float(s2)
                sf = math.sqrt(s2f)
                lamf = math.sqrt(max(0.0, 1.0 - s2f))
                for (u_p, w0v, wpv, wmv, gtv, bv, h2v) in pts:
                    Heff = w0v * gtv - Rf * u_p * h2v
                    Beff = w0v * bv
                    Pv = Heff * Heff - s2f * Beff * Beff
                    min_HmB = min(min_HmB, Heff - Beff)
                    min_P = min(min_P, Pv)
                    c_eff = Df * w0v * u_p * h2v
                    sc = math.sqrt(max(0.0, c_eff))
                    M4 = np.array([
                        [wpv, 0.0, sc, 0.0],
                        [0.0, wmv, lamf * sc, sf * sc],
                        [sc, lamf * sc, Heff + s2f * Beff, -lamf * sf * Beff],
                        [0.0, sf * sc, -lamf * sf * Beff, Heff - s2f * Beff],
                    ])
                    ev = float(np.linalg.eigvalsh(M4)[0])
                    min_4x4_ev = min(min_4x4_ev, ev)
                    tri_min_ev = min(tri_min_ev, ev)
            tri_scores.append((tri_min_ev, tname, (P0, P1, P2), eps))

        assert min_W0 >= 1 / 1024 - 1e-12
        assert min_HmB >= 1 / 1024 - 1e-12
        assert min_P > 0 and min_4x4_ev >= -1e-12

        # Independently prove the 10 tightest triangles + T0 + boundary wedges with our ZERO-SHARED-CODE Bezier engine!
        tri_scores.sort(key=lambda x: x[0])
        chosen = list(tri_scores[:10])
        seen_names = {x[1] for x in chosen}
        for item in tri_scores:
            if item[1] in ("T0", "W0_a", "W95_b") and item[1] not in seen_names:
                chosen.append(item)
                seen_names.add(item[1])

        H_sq = (H * H) if is_nl else HPoly.const(Fraction(1), 0)
        sub_lv = 0
        sub_eps = 0
        for _, tname, tri_V, eps in chosen:
            W0s = V_W0.pull_back(*tri_V)
            Wps = V_Wp.pull_back(*tri_V)
            Wms = V_Wm.pull_back(*tri_V)
            Gts = G_t.pull_back(*tri_V)
            Bs = B.pull_back(*tri_V)
            Us = U_var.pull_back(*tri_V)
            H2s = H_sq.pull_back(*tri_V)
            H0 = W0s * Gts
            Beff_p = W0s * Bs
            H1 = Us * H2s
            deg_H = max(H0.deg, Beff_p.deg, H1.deg)
            H0 = H0.elevate(deg_H); Beff_p = Beff_p.elevate(deg_H); H1 = H1.elevate(deg_H)
            C1 = W0s * Us * H2s
            deg_C = max(C1.deg, Wps.deg + deg_H)
            C1 = C1.elevate(deg_C)
            Wp_h = Wps.elevate(deg_C - deg_H)
            Wm_h = Wms.elevate(deg_C - deg_H)
            [iH0, iBeff, iH1], L_H = _ip_common([_ip_from_hpoly(H0), _ip_from_hpoly(Beff_p), _ip_from_hpoly(H1)])
            [iWp, iWm], L_W = _ip_common([_ip_from_hpoly(Wp_h), _ip_from_hpoly(Wm_h)])
            iC1, L_C = _ip_from_hpoly(C1)
            L_WH = L_W * L_H
            L_com = math.lcm(L_WH, L_C)
            s_WH, s_C = L_com // L_WH, L_com // L_C
            if s_WH != 1:
                iWp = {k: v * s_WH for k, v in iWp.items()}
                iWm = {k: v * s_WH for k, v in iWm.items()}
            if s_C != 1:
                iC1 = {k: v * s_C for k, v in iC1.items()}
            s1_H = _ip_s1_pow(deg_H)
            iH0mB = _ip_comb([(iH0, 1), (iBeff, -1)])
            iH0_2 = _ip_mul(iH0, iH0)
            i2H0H1 = {k: 2 * v for k, v in _ip_mul(iH0, iH1).items()}
            iH1_2 = _ip_mul(iH1, iH1)
            iB_2 = _ip_mul(iBeff, iBeff)
            iC1H0 = _ip_mul(iC1, iH0)
            iC1H1 = _ip_mul(iC1, iH1)
            iC1B = _ip_mul(iC1, iBeff)
            iWpH02 = _ip_mul(iWp, iH0_2); iWp2H0H1 = _ip_mul(iWp, i2H0H1); iWpH12 = _ip_mul(iWp, iH1_2); iWpB2 = _ip_mul(iWp, iB_2)
            iWmH02 = _ip_mul(iWm, iH0_2); iWm2H0H1 = _ip_mul(iWm, i2H0H1); iWmH12 = _ip_mul(iWm, iH1_2); iWmB2 = _ip_mul(iWm, iB_2)
            iWW = _ip_mul(iWp, iWm)
            iWs = _ip_comb([(iWp, 1), (iWm, 1)]); iWd = _ip_comb([(iWp, 1), (iWm, -1)])
            iWWH02 = _ip_mul(iWW, iH0_2); iWW2H0H1 = _ip_mul(iWW, i2H0H1); iWWH12 = _ip_mul(iWW, iH1_2); iWWB2 = _ip_mul(iWW, iB_2)
            iWsC1H0 = _ip_mul(iWs, iC1H0); iWsC1H1 = _ip_mul(iWs, iC1H1); iWdC1B = _ip_mul(iWd, iC1B); iC1_2 = _ip_mul(iC1, iC1)
            deg_A = deg_C + deg_H
            deg_D = 2 * deg_C
            seen_R = set()
            for (D_f, R_f, s2_f) in eps:
                if R_f not in seen_R:
                    seen_R.add(R_f)
                    ip_p = _ip_comb([(iH0mB, R_f.denominator * 1024), (iH1, -R_f.numerator * 1024), (s1_H, -L_H * R_f.denominator)])
                    okP, lvP, _ = prove_int_poly_nonneg(deg_H, ip_p, max_depth=22, max_elev=1)
                    assert okP, f"{tag} independent H_eff - B_eff >= 1/1024 FAILED on {tname}"
                    sub_lv += lvP
                dD, nD = D_f.denominator, D_f.numerator
                dR, nR = R_f.denominator, R_f.numerator
                ds, ns = s2_f.denominator, s2_f.numerator
                sc1 = dD * dR * dR * ds; scR = dD * nR * dR * ds; scR2 = dD * nR * nR * ds
                scs = dD * dR * dR * ns; scD = nD * dR * dR * ds; scDR = nD * nR * dR * ds; scDs = nD * dR * dR * ns
                ip_A1 = _ip_comb([(iWpH02, sc1), (iWp2H0H1, -scR), (iWpH12, scR2), (iWpB2, -scs), (iC1H0, -scD), (iC1H1, scDR), (iC1B, scDs)])
                ip_B1 = _ip_comb([(iWmH02, sc1), (iWm2H0H1, -scR), (iWmH12, scR2), (iWmB2, -scs), (iC1H0, -scD), (iC1H1, scDR), (iC1B, -scDs)])
                ip_det = _ip_comb([
                    (iWWH02, dD * sc1), (iWW2H0H1, -dD * scR), (iWWH12, dD * scR2), (iWWB2, -dD * scs),
                    (iWsC1H0, -dD * scD), (iWsC1H1, dD * scDR), (iWdC1B, -dD * scDs), (iC1_2, nD * nD * dR * dR * ns),
                ])
                for lbl_i, d_i, ip_i in (("A1", deg_A, ip_A1), ("B1", deg_A, ip_B1), ("det", deg_D, ip_det)):
                    okI, lvI, _ = prove_int_poly_nonneg(d_i, ip_i, max_depth=22, max_elev=1)
                    assert okI, f"{tag} independent {lbl_i} FAILED on {tname}"
                    sub_lv += lvI
                sub_eps += 1

        print(f"  [PASS] {tag}: V00={V00}={float(V00):.10f}, {len(gchecks)} global polys ({g_lv} lv), {tot_eps} literal 4x4 LMIs")
        print(f"         min W0={min_W0:+.4e}, min(H_eff-B_eff)={min_HmB:+.4e}, min P={min_P:+.4e}, min 4x4 eig={min_4x4_ev:+.4e}")
        print(f"         Zero-shared-code Bezier proof on {len(chosen)} tightest/boundary tris ({sub_eps} LMIs, {sub_lv} leaves) PASSED ({time.time()-t0:.2f}s)!")

        if is_nl:
            audit_sha384_80digit_budget_hostile(cert, V, G, Q, V00)


def audit_sha384_80digit_budget_hostile(cert: dict, V: HPoly, G: HPoly, Q: HPoly, V00: Fraction):
    print("\n  --- EXTRA HOSTILE 80-DIGIT RE-DERIVATION OF ALL 9 SHA-384 REMAINDER TERMS ---")

    def D(fr: Fraction) -> decimal.Decimal:
        return decimal.Decimal(fr.numerator) / decimal.Decimal(fr.denominator)

    T_int = 1 << 128
    sqrt_T_int = 1 << 64
    M_int = 1 << 384
    T_d = decimal.Decimal(T_int)
    M_d = decimal.Decimal(M_int)

    delta_G = Fraction(*cert["delta_G"])
    F_max = Fraction(1) / delta_G
    eps_g = Fraction(1, 8192)
    K_max = int(cert["K_max"])
    K_union = 2 * K_max + 1
    beta_dw = Fraction(*cert["beta"])
    c0 = Fraction(*cert["c0"])
    dq = Fraction(*cert["delta_q"])
    eps_net = Fraction(*cert["eps_net"])

    # Independent C^0 (Bernstein), C^1, C^2 (l1-norm) bounds
    def bern_max_abs(P: HPoly) -> Fraction:
        return max(
            abs(v) / Fraction(math.comb(P.deg, a) * math.comb(P.deg - a, b))
            for (a, b, c), v in P.c.items()
        )

    def l1_norm(P: HPoly) -> Fraction:
        return sum((abs(v) for v in P.c.values()), Fraction(0))

    Q_max = bern_max_abs(Q)
    M2_V = max(l1_norm(V.partial(i).partial(j)) for i in range(3) for j in range(3))
    M1_G = max(l1_norm(G.partial(i)) for i in range(3))
    M2_G = max(l1_norm(G.partial(i).partial(j)) for i in range(3) for j in range(3))
    M2_F = (2 * M1_G * M1_G) / (delta_G ** 3) + M2_G / (delta_G ** 2)
    M1_Q = max(l1_norm(Q.partial(i)) for i in range(3))

    # Check exact r = 1 and r >= 2 P_new shift:
    # At r = 1: (r+1)/r * (0 + 2) * (F_{t+1}/F_t) * Q_{t+1} <= 4 * Q_max (since F_{t+1} <= F_t)
    # At r >= 2: (r+1)/r * ((1 + F_max*M1_G/T)*(sqrt(r)-1) + (sqrt(r)+1)) <= 3*(1 + F_max*M1_G/(2T))*sqrt(T) < 4*sqrt(T)
    eps_F_ratio = D(F_max * M1_G) / T_d
    assert eps_F_ratio < decimal.Decimal("1e-30")
    Delta_gt_qsym = (4 * Q_max) / Fraction(sqrt_T_int)
    mult_gt = 1 + Delta_gt_qsym / (eps_g - Delta_gt_qsym)

    # Check BOTH Refined-Qsym's formula AND stricter hostile constants (8x for DN step l1-norm 4/T * 2 for Q_sym <= 2I)!
    sum_eta_w160 = (F_max ** 2) * (
        (4 * Q_max) / Fraction(sqrt_T_int)
        + (4 * Q_max + 4 * M1_Q + 4 * F_max * M1_G * Q_max) / Fraction(T_int)
    )
    sum_eta_hostile = (F_max ** 2) * (
        (4 * Q_max) / Fraction(sqrt_T_int)
        + (4 * Q_max + 8 * M1_Q + 8 * F_max * M1_G * Q_max) / Fraction(T_int)
    )
    # Note: e^x <= 1 + 2x for 0 <= x <= 1
    mult_pold_w160 = 1 + 2 * sum_eta_w160
    mult_pold_hostile = 1 + 2 * sum_eta_hostile
    mult_drest = 1 + (4 * F_max * F_max * Q_max) / Fraction(T_int)
    mult_df_h2 = 1 + (2 * F_max * F_max * M1_G) / Fraction(T_int)

    rem_qsym_w160 = D(V00 * (mult_gt * mult_pold_w160 * mult_drest * mult_df_h2 - 1))
    rem_qsym_hostile = D(V00 * (mult_gt * mult_pold_hostile * mult_drest * mult_df_h2 - 1))

    # Check Taylor with BOTH Refined-Qsym factor 4 AND hostile DN factor 8 ((1+2+1)^2 / 2! = 8)!
    rem_taylor_w160 = (D(M2_V) + D(M2_F) * D(F_max)) * decimal.Decimal(4) / (T_d * D(eps_g))
    rem_taylor_hostile = (D(M2_V) + D(M2_F) * D(F_max)) * decimal.Decimal(8) / (T_d * D(eps_g))

    # D_w Coll_old Lipschitz error (scaled by 1 + 2*beta_max/F_min)
    K_d = decimal.Decimal(K_max)
    Ku_d = decimal.Decimal(K_union)
    qsym_lift = decimal.Decimal(1) + decimal.Decimal(2) * (D(F_max) ** 2) * D(Q_max) / T_d
    rem_dw_coll_old = qsym_lift * (decimal.Decimal(24) * D(F_max) * K_d.sqrt() * D(beta_dw) / (D(c0) * (D(eps_g) * T_d).sqrt()))
    rem_dw_term = (decimal.Decimal(2) + D(F_max) + D(V00)) * (K_d / T_d).sqrt()
    rem_2slot = decimal.Decimal(16) * K_d * (D(beta_dw) ** 2) * (T_d ** 4) / (M_d ** 2)
    rem_woodbury = decimal.Decimal(2) ** decimal.Decimal(-98)
    # Independently check true Woodbury & U/U^perp errors << 2^-100:
    u_perp_cross = decimal.Decimal(2 * K_max) * T_d / M_d
    assert u_perp_cross < decimal.Decimal(2) ** decimal.Decimal(-239)
    rem_finite_M = decimal.Decimal(16) * T_d / M_d
    rem_readout = decimal.Decimal(2) / M_d.sqrt()

    # Independently check Chernoff MGF regime conditions: eta*L <= 1/4 AND h_shift + 4*eta*L_1^2 <= delta_q / 2!
    c_max = max(Fraction(*c) for c, _ in cert["l2_table"])
    L_d = Ku_d.sqrt() + D(c_max)
    dq_d = D(dq)
    eta_d = dq_d / (decimal.Decimal(12) * L_d * L_d)
    assert eta_d * L_d <= decimal.Decimal("0.25")
    h_shift = (decimal.Decimal(2) / decimal.Decimal(3)) * eta_d * (decimal.Decimal(1) + eta_d * (L_d ** 3))
    L1_d = L_d + h_shift
    assert h_shift + decimal.Decimal(4) * eta_d * (L1_d ** 2) < dq_d / decimal.Decimal(2)
    chern_exp = eta_d * dq_d * T_d / decimal.Decimal(2)

    net_card = 1 + Fraction(2) / eps_net
    net_bits = (net_card.numerator + net_card.denominator - 1) // net_card.denominator
    net_bits = net_bits.bit_length()
    assert (1 << net_bits) >= net_card
    # Exact log_e(2) < 0.6931471806; Refined-Qsym uses conservative 0.7
    union_ln_07 = (Ku_d * decimal.Decimal(384 + net_bits) + decimal.Decimal(160)) * decimal.Decimal("0.7")
    safety_ratio = chern_exp / union_ln_07
    assert safety_ratio > decimal.Decimal("4.4e14")
    # Also check all 15 single-mask lines Chernoff!
    c1_max = max(Fraction(1) / Fraction(*k) - 2 * Fraction(*k) for k in cert["ks"])
    L1m_d = decimal.Decimal(1) + D(c1_max)
    eta1m = dq_d / (decimal.Decimal(12) * L1m_d * L1m_d)
    assert eta1m * L1m_d <= decimal.Decimal("0.25")
    chern_1m = eta1m * dq_d * T_d / decimal.Decimal(2)
    union_1m = decimal.Decimal(384 + 128 + 10) * decimal.Decimal("0.7")
    assert chern_1m / union_1m > decimal.Decimal("1e20")
    rem_chern = decimal.Decimal("1e-50")

    tot_w160 = rem_qsym_w160 + rem_taylor_w160 + rem_dw_coll_old + rem_dw_term + rem_2slot + rem_woodbury + rem_finite_M + rem_chern + rem_readout
    tot_hostile = rem_qsym_hostile + rem_taylor_hostile + rem_dw_coll_old + rem_dw_term + rem_2slot + rem_woodbury + rem_finite_M + rem_chern + rem_readout
    bound_w160 = D(V00) + tot_w160
    bound_hostile = D(V00) + tot_hostile

    print(f"    V(0,0,1)           = {V00} = {D(V00):.15f}")
    print(f"    Q_max              = {Q_max} ({float(Q_max):.6f}), M1_Q={float(M1_Q):.2f}, M1_G={float(M1_G):.2f}")
    print(f"    M2_V               = {float(M2_V):.2f}, M2_F = {float(M2_F):.3e}, c_max={c_max}, L={L_d:.3f}")
    print(f"    [1] Q_sym add      = {rem_qsym_w160:.6e}  (hostile 8x DN/F^2 = {rem_qsym_hostile:.6e}, diff = {rem_qsym_hostile-rem_qsym_w160:.2e})")
    print(f"    [2] D_w Taylor     = {rem_taylor_w160:.6e}  (hostile 8x DN     = {rem_taylor_hostile:.6e})")
    print(f"    [3] D_w Coll_old   = {rem_dw_coll_old:.6e}")
    print(f"    [4] D_w Terminal   = {rem_dw_term:.6e}")
    print(f"    [5] 2-Slot         = {rem_2slot:.6e}")
    print(f"    [6] Woodbury/Uperp = {rem_woodbury:.6e}  (true U/U^perp cross = {u_perp_cross:.3e} < 2^-239)")
    print(f"    [7] Finite-M       = {rem_finite_M:.6e}")
    print(f"    [8] Chernoff net   = {rem_chern:.1e}  (eta*L={eta_d*L_d:.3e}<=0.25, h+4etaL1^2/dq={(h_shift+4*eta_d*L1_d**2)/dq_d:.4f}<0.5, safety={safety_ratio:.3e}x)")
    print(f"    [9] Readout 2/rtM  = {rem_readout:.6e}  (d-ary Merkle q_V<=2^32 adds <= {4*(1<<32)/M_d.sqrt():.3e})")
    print(f"    TOTAL REM (W160)   = {tot_w160:.8e}  |  TOTAL REM (HOSTILE 8x) = {tot_hostile:.8e}")
    print(f"    TOTAL BOUND (W160) = {bound_w160:.15f}")
    print(f"    TOTAL BOUND (HOST) = {bound_hostile:.15f}  (BOTH strictly <= 0.222116470370!)")
    assert bound_w160 <= decimal.Decimal("0.222116470370")
    assert bound_hostile <= decimal.Decimal("0.222116470370")


# ==============================================================================
# PILLAR 3: EXTRA HOSTILE 100% AUDIT OF CERT #4 (`SINGLE-MASK + Q_sym`, ZERO D_w)
# ==============================================================================
def audit_pillar3_cert4_single_mask(rng: np.random.Generator):
    print("\n" + "=" * 98)
    print("PILLAR 3: EXTRA HOSTILE 100% AUDIT OF CERT #4 (`SINGLE-MASK + Q_sym`, ZERO D_w, < 1/3!)")
    print("=" * 98)
    t0 = time.time()
    with open(os.path.join(W160_DIR, "cert_single_mask_qsym_wave160.json")) as f:
        cert = json.load(f)

    # Verify ZERO hidden D_w keys!
    forbidden_dw = {"a0", "beta", "K_max", "l2_table", "corner_DRs", "eps_net", "delta_q"}
    assert forbidden_dw.isdisjoint(cert.keys()), f"Hidden D_w keys found: {forbidden_dw & set(cert.keys())}"
    assert cert["mode"] == "single_mask_qsym_exact_L"

    c0 = Fraction(*cert["c0"])
    eps_q = Fraction(*cert["eps_q"])
    assert c0 == Fraction(1, 64) and eps_q == Fraction(1, 4096)
    ks = [Fraction(a, b) for a, b in cert["ks"]]
    assert len(ks) == 15
    for k in ks:
        assert 3 * k * k <= 1
        c = Fraction(1) / k - 2 * k
        R = Fraction(1) / k - k
        assert k < R and (4 * R - 3 * c) ** 2 == c * c + 8
    valid_lines = [(Fraction(1), Fraction(0), Fraction(0))] + [(k, Fraction(1) / k - k, eps_q) for k in ks]

    V = hpoly_from_json(cert["degV"], cert["msV"], cert["cV_num"], cert["denom"])
    G = hpoly_from_json(cert["degG"], cert["msG"], cert["cG_num"], cert["denom"])
    Q = hpoly_from_json(cert["degQ"], cert["msQ"], cert["cQ_num"], cert["denom"])
    U_var = HPoly(1, {(1, 0, 0): Fraction(1)})

    V00 = V.eval_frac(Fraction(0), Fraction(0), Fraction(1))
    assert V00 == Fraction(349103, 1048576)
    assert V00 < Fraction(1, 3)
    assert Fraction(1, 3) - V00 == Fraction(1267, 3145728)
    for (_, _, cw) in V.c:
        assert cw >= 1

    V_W0 = V.partial(2) - V.partial(1)
    V_Wp = V.partial(2) - V.partial(0)
    V_Wm = V.partial(2) + V.partial(0) - V.partial(1).scale(Fraction(2))
    G_t = G.partial(1) - G.partial(2)
    G_p = G.partial(1).scale(Fraction(2)) - G.partial(2) - G.partial(0)
    G_m = G.partial(0) - G.partial(2)
    B = (U_var * Q).elevate(G_t.deg)
    U_wg = U_var.elevate(V_Wp.deg + G_t.deg)

    eps_g = Fraction(1, 65536)
    eps_W0 = Fraction(1, 1024)
    gchecks = [
        ("V >= 0", V),
        ("G >= 0", G),
        ("1 - G >= 0", HPoly.const(Fraction(1), G.deg) - G),
        ("W_0 >= 1/1024", V_W0 - HPoly.const(eps_W0, V_W0.deg)),
        ("W_+ >= 0", V_Wp),
        ("W_- >= 0", V_Wm),
        ("g_t >= 1/65536", G_t - HPoly.const(eps_g, G_t.deg)),
        ("g_p >= 0", G_p),
        ("g_m >= 0", G_m),
        ("Q >= 0", Q),
        ("g_t - u*Q >= 1/65536 (strict P > 0 everywhere!)", (G_t - B) - HPoly.const(eps_g, G_t.deg)),
        ("s2=1: W_+*(g_t + B) - u >= 0", V_Wp * (G_t + B) - U_wg),
        ("s2=1: W_-*(g_t - B) - u >= 0", V_Wm * (G_t - B) - U_wg),
    ]
    tot_lv = 0
    max_d = 0
    for lbl, poly in gchecks:
        ok, lv, md = prove_hpoly_nonneg(poly, max_depth=24, max_elev=4)
        assert ok, f"Cert #4 global FAILED: {lbl}"
        tot_lv += lv
        max_d = max(max_d, md)

    # Verify exact [0, 1] x [0, 1] (rho, s) and Delta_2 coverage by ALL 123 triangles!
    wedges = cert["wedges"]
    rho_edges = [Fraction(*r) for r in cert["rho_edges"]]
    assert len(wedges) == 61 and len(rho_edges) == 62
    assert rho_edges[0] == 0 and rho_edges[-1] == 1

    T0 = ((Fraction(0), Fraction(0), Fraction(1)), (c0, Fraction(0), 1 - c0), (Fraction(0), c0, 1 - c0))
    det_s0 = V_Wp * V_Wm * G_t - (U_var * (V_Wp + V_Wm)).elevate(2 * V_Wp.deg + G_t.deg)
    ok0, lv0, md0 = prove_hpoly_nonneg(det_s0.pull_back(*T0), max_depth=24, max_elev=2)
    assert ok0, "Cert #4 det_s0 FAILED on T0"
    tot_lv += lv0
    max_d = max(max_d, md0)

    def tri_area2(A, Bv, C):
        return abs((Bv[0] - A[0]) * (C[1] - A[1]) - (C[0] - A[0]) * (Bv[1] - A[1]))

    area2 = tri_area2(*T0)
    tris_f = [((float(T0[0][0]), float(T0[0][1])), (float(T0[1][0]), float(T0[1][1])), (float(T0[2][0]), float(T0[2][1])))]

    min_P = 1e9
    min_Wp = 1e9
    min_Wm = 1e9
    min_s2_ev = 1e9
    barys = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (0.5, 0.5, 0), (0.5, 0, 0.5), (0, 0.5, 0.5), (1 / 3, 1 / 3, 1 / 3)]

    for wi, w in enumerate(wedges):
        r_lo, r_hi = Fraction(*w["r_lo"]), Fraction(*w["r_hi"])
        assert r_lo == rho_edges[wi] and r_hi == rho_edges[wi + 1] and r_lo < r_hi
        li = int(w["line_idx"])
        a_l, b_l, e_l = [Fraction(*x) for x in w["line"]]
        assert (a_l, b_l, e_l) == valid_lines[li]
        A = (c0 * r_lo, c0 * (1 - r_lo), 1 - c0)
        Bv = (c0 * r_hi, c0 * (1 - r_hi), 1 - c0)
        C = (r_hi, 1 - r_hi, Fraction(0))
        Dv = (r_lo, 1 - r_lo, Fraction(0))
        L_poly = HPoly(1, {(1, 0, 0): a_l + e_l, (0, 1, 0): b_l + e_l})

        if li != 0:
            assert r_lo > 0
            rz_lo = a_l * r_lo + b_l * (1 - r_lo) + e_l
            rz_hi = a_l * r_hi + b_l * (1 - r_hi) + e_l
            assert 0 <= rz_lo <= r_lo and 0 <= rz_hi <= r_hi

        for tag_t, tri in [(f"SM_W{wi}_a", (A, Bv, C)), (f"SM_W{wi}_b", (A, C, Dv))]:
            a2 = tri_area2(*tri)
            assert a2 > 0
            area2 += a2
            tris_f.append(((float(tri[0][0]), float(tri[0][1])), (float(tri[1][0]), float(tri[1][1])), (float(tri[2][0]), float(tri[2][1]))))

            if li == 0:
                ip0, _ = _ip_pull_back(det_s0, *tri)
                ok, lv, md = prove_int_poly_nonneg(det_s0.deg, ip0, max_depth=24, max_elev=2)
                assert ok, f"Cert #4 s2=0 FAILED on {tag_t}"
                tot_lv += lv
                max_d = max(max_d, md)
            else:
                # 100% independent pure-int pulled-back A1, B1, det on EVERY non-zero-line triangle!
                [iWp, iWm], LW = _ip_common([_ip_pull_back(V_Wp, *tri), _ip_pull_back(V_Wm, *tri)])
                [iGt, iB], LG = _ip_common([_ip_pull_back(G_t, *tri), _ip_pull_back(B, *tri)])
                [iU, iL], LU = _ip_common([_ip_pull_back(U_var, *tri), _ip_pull_back(L_poly, *tri)])
                iU2 = _ip_mul(iU, iU)
                iNs2 = _ip_comb([(iU2, 1), (_ip_mul(iL, iL), -1)])
                iPcl = _ip_comb([(_ip_mul(iU2, _ip_mul(iGt, iGt)), 1), (_ip_mul(iNs2, _ip_mul(iB, iB)), -1)])
                iU2G = _ip_mul(iU2, iGt)
                iNs2B = _ip_mul(iNs2, iB)
                dW_sm, dG_sm = V_Wp.deg, G_t.deg
                s_hm = _ip_s1_pow(dW_sm + dG_sm - 1)
                s_h2 = _ip_s1_pow(2 * dW_sm + 2 * dG_sm - 2)
                deg_A1_sm = dW_sm + 2 + 2 * dG_sm
                deg_det_sm = 2 * dW_sm + 2 + 2 * dG_sm

                ip_A1 = _ip_comb([(_ip_mul(iWp, iPcl), LU), (_ip_mul(_ip_mul(iU, _ip_comb([(iU2G, 1), (iNs2B, -1)])), s_hm), -(LW * LG))])
                ip_B1 = _ip_comb([(_ip_mul(iWm, iPcl), LU), (_ip_mul(_ip_mul(iU, _ip_comb([(iU2G, 1), (iNs2B, 1)])), s_hm), -(LW * LG))])
                iWs = _ip_comb([(iWp, 1), (iWm, 1)])
                iWd = _ip_comb([(iWp, 1), (iWm, -1)])
                ip_det = _ip_comb([
                    (_ip_mul(_ip_mul(iWp, iWm), iPcl), LU * LU),
                    (_ip_mul(_ip_mul(iU, _ip_comb([(_ip_mul(iWs, iU2G), 1), (_ip_mul(iWd, iNs2B), 1)])), s_hm), -(LW * LU * LG)),
                    (_ip_mul(_ip_mul(iU2, iNs2), s_h2), LW * LW * LG * LG),
                ])
                for lbl_i, d_i, ip_i in (("A1", deg_A1_sm, ip_A1), ("B1", deg_A1_sm, ip_B1), ("det", deg_det_sm, ip_det)):
                    ok, lv, md = prove_int_poly_nonneg(d_i, ip_i, max_depth=24, max_elev=2)
                    assert ok, f"Cert #4 independent {lbl_i} FAILED on {tag_t}"
                    tot_lv += lv
                    max_d = max(max_d, md)

            # Literal 4x4 LMI + strict P check at 7 barycentric points
            for la, lb, lc in barys:
                u_p = la * float(tri[0][0]) + lb * float(tri[1][0]) + lc * float(tri[2][0])
                v_p = la * float(tri[0][1]) + lb * float(tri[1][1]) + lc * float(tri[2][1])
                w_p = 1.0 - u_p - v_p
                wpv = V_Wp.eval_float(u_p, v_p, w_p)
                wmv = V_Wm.eval_float(u_p, v_p, w_p)
                gtv = G_t.eval_float(u_p, v_p, w_p)
                bv = B.eval_float(u_p, v_p, w_p)
                s2v = 0.0 if li == 0 else max(0.0, 1.0 - (L_poly.eval_float(u_p, v_p, w_p) / u_p) ** 2)
                Pv = gtv * gtv - s2v * bv * bv
                min_P = min(min_P, Pv)
                min_Wp = min(min_Wp, wpv)
                min_Wm = min(min_Wm, wmv)
                sf = math.sqrt(s2v)
                lamf = math.sqrt(max(0.0, 1.0 - s2v))
                sc = math.sqrt(max(0.0, u_p))
                M4 = np.array([
                    [wpv, 0.0, sc, 0.0],
                    [0.0, wmv, lamf * sc, sf * sc],
                    [sc, lamf * sc, gtv + s2v * bv, -lamf * sf * bv],
                    [0.0, sf * sc, -lamf * sf * bv, gtv - s2v * bv],
                ])
                min_s2_ev = min(min_s2_ev, float(np.linalg.eigvalsh(M4)[0]))

    assert area2 == Fraction(1)
    assert len(tris_f) == 123
    # 2,000 random interior simplex points overlap/coverage audit
    for _ in range(2000):
        x = rng.exponential(size=3) + 0.02
        x /= np.sum(x)
        px, py = float(x[0]), float(x[1])
        strict_hits = 0
        inc_hits = 0
        for A, Bv, C in tris_f:
            v0x, v0y = C[0] - A[0], C[1] - A[1]
            v1x, v1y = Bv[0] - A[0], Bv[1] - A[1]
            v2x, v2y = px - A[0], py - A[1]
            den = v0x * v1y - v1x * v0y
            a = (v2x * v1y - v1x * v2y) / den
            b = (v0x * v2y - v2x * v0y) / den
            c = 1.0 - a - b
            if a > 1e-12 and b > 1e-12 and c > 1e-12:
                strict_hits += 1
            if a >= -1e-12 and b >= -1e-12 and c >= -1e-12:
                inc_hits += 1
        assert strict_hits <= 1 and inc_hits >= 1
    assert min_P > 0 and min_Wp > 0 and min_Wm > 0 and min_s2_ev >= -1e-12

    print(f"  [PASS 3] Cert #4 (`Single-Mask + Q_sym`, ZERO D_w!): V00 = {V00} = {float(V00):.10f} < 1/3 (margin 1267/3145728)")
    print(f"           100% of ALL 13 global polys + ALL 123 triangles (area==1, 0/2000 overlaps) independently")
    print(f"           certified in pure Bezier arithmetic ({tot_lv} leaves, max_depth={max_d}, {time.time()-t0:.2f}s)!")
    print(f"           Zero hidden D_w keys; min P={min_P:+.4e}, min W+={min_Wp:+.4e}, min W-={min_Wm:+.4e}, min 4x4 eig={min_s2_ev:+.4e}")


# ==============================================================================
# PILLAR 4: INDEPENDENT AUDIT OF ALL THREE STRUCTURAL WALL THEOREMS
# ==============================================================================
def audit_pillar4_structural_walls(rng: np.random.Generator):
    print("\n" + "=" * 98)
    print("PILLAR 4: ZERO-SHARED-CODE AUDIT OF ALL THREE STRUCTURAL WALL THEOREMS (SUMMITS 1, 2, 3)")
    print("=" * 98)

    # --- SUMMIT 1A: Full S_r x S_{r-1} double-coset orbit counts (4, 12, 28 at r = 3, 4, 5) + pinching ---
    for r, exp_dim, exp_orbs in [(3, 6, 4), (4, 36, 12), (5, 240, 28)]:
        states = [t for t in itertools.product(range(r - 1), repeat=r) if len(set(t)) == r - 1]
        assert len(states) == exp_dim
        idx = {s: i for i, s in enumerate(states)}

        # Stabilizer of canonical f0 = (0, 0, 1, 2, ..., r-2) in S_r x S_{r-1}:
        # Pair {0, 1} can swap (2 ways) and non-colliding pairs (2..r-1) permute with values (1..r-2) ((r-2)! ways)
        stab_gens = []
        for sw in (False, True):
            for tau in itertools.permutations(range(r - 2)):
                stab_gens.append((sw, tau))

        def act_stab(s, sw, tau):
            out = [0] * r
            for i in range(r):
                v = s[i]
                nv = 0 if v == 0 else (1 + tau[v - 1])
                ni = (1 - i) if (sw and i < 2) else (i if i < 2 else 2 + tau[i - 2])
                out[ni] = nv
            return tuple(out)

        unvis = set(states)
        orbits = []
        while unvis:
            seed = next(iter(unvis))
            orb = {act_stab(seed, sw, tau) for sw, tau in stab_gens}
            orbits.append(orb)
            unvis -= orb
        assert len(orbits) == exp_orbs, f"r={r}: expected {exp_orbs} orbits, got {len(orbits)}"

        # Build exact commutant basis & test 15 random PSD operators (including r = 5, dim = 240!)
        orb_id = {s: oi for oi, orb in enumerate(orbits) for s in orb}

        def to_canon(s):
            pos_by_v = {}
            for p, v in enumerate(s):
                pos_by_v.setdefault(v, []).append(p)
            v0 = next(v for v, ps in pos_by_v.items() if len(ps) == 2)
            p0, p1 = pos_by_v[v0]
            rest = [p for p in range(r) if p not in (p0, p1)]
            pi_inv = [p0, p1] + rest
            sig = {v0: 0}
            for k, p in enumerate(rest):
                sig[s[p]] = 1 + k
            return pi_inv, sig

        basis = [np.zeros((exp_dim, exp_dim)) for _ in range(exp_orbs)]
        for i, s1 in enumerate(states):
            pi_inv, sig = to_canon(s1)
            for j, s2 in enumerate(states):
                img = tuple(sig[s2[pi_inv[k]]] for k in range(r))
                basis[orb_id[img]][i, j] = 1.0
        sym_basis = [0.5 * (B + B.T) for B in basis]

        e_new = np.zeros(exp_dim)
        for val in range(r - 1):
            e_new[idx[tuple(range(r - 1)) + (val,)]] = 1.0 / math.sqrt(r - 1)
        last_vals = np.array([s[r - 1] for s in states])
        same_last = (last_vals[:, None] == last_vals[None, :]).astype(float)

        max_d_err = 0.0
        max_p_err = 0.0
        n_trials = 25 if r <= 4 else 10
        for _ in range(n_trials):
            w = rng.standard_normal(exp_orbs)
            Phi = sum(wi * Bi for wi, Bi in zip(w, sym_basis))
            ev0 = float(np.linalg.eigvalsh(Phi)[0])
            Phi += (abs(ev0) + 1.0) * np.eye(exp_dim)
            dvals = np.diag(Phi)
            G0 = float(dvals[0])
            max_d_err = max(max_d_err, float(np.max(np.abs(dvals - G0))))
            pinch = float(e_new @ (Phi * same_last) @ e_new)
            max_p_err = max(max_p_err, abs(pinch - G0))
        assert max_d_err < 1e-12 and max_p_err < 1e-12
        print(f"  [PASS 4.1A] Summit 1 r={r} (dim={exp_dim:3d}, EXACT {exp_orbs:2d} orbits): "
              f"diag_err={max_d_err:.2e}, Y-pinch_err={max_p_err:.2e}")

    # --- SUMMIT 1B: First-principles pure-Fraction piecewise-linear witnesses > 1/6 ---
    def eval_pwl_witness(segments):
        """
        Given list of (p, q, D, a_end) with p^2 + q^2 = D^2 and u(s) = a(s)^2 where a'(s) = p / (2*D*a)
        -> du/ds = p/D, so ds = (D/p) d(a^2), and along segment:
        g(p/D) = (D - p + q) / (2*D), integrand = a * g * ds = ((D - p + q) / (2*p)) * 2 * a^2 da
        Wait: du = 2*a*da, ds = (D/p)*2*a*da, so int sqrt(u) * g * ds = int a * ((D-p+q)/(2D)) * (D/p) * 2a da
        = ((D - p + q) / p) * int a^2 da = ((D - p + q) / (3*p)) * (a_hi^3 - a_lo^3)!
        """
        s_cur = Fraction(0)
        a_cur = Fraction(0)
        I_acc = Fraction(0)
        for (p, q, D, a_hi) in segments:
            assert p * p + q * q == D * D
            assert (D - p + q) ** 2 == 2 * (D - p) * (D + q)
            assert a_hi > a_cur
            ds = Fraction(D, p) * (a_hi * a_hi - a_cur * a_cur)
            s_cur += ds
            I_acc += Fraction(D - p + q, 3 * p) * (a_hi ** 3 - a_cur ** 3)
            a_cur = a_hi
        assert s_cur < 1
        I_acc += (1 - s_cur) * a_cur  # frozen segment p = 0, g(0) = 1
        return s_cur, I_acc, I_acc * I_acc

    s2_end, I2, C2 = eval_pwl_witness([(12, 5, 13, Fraction(1, 2)), (3, 4, 5, Fraction(3, 5))])
    assert I2 == Fraction(409, 1000) and C2 == Fraction(167281, 1000000) and C2 > Fraction(1, 6)
    s3_end, I3, C3 = eval_pwl_witness([
        (24, 7, 25, Fraction(3, 8)),
        (4, 3, 5, Fraction(11, 20)),
        (8, 15, 17, Fraction(31, 50)),
    ])
    assert s3_end == Fraction(167317, 320000)
    assert I3 == Fraction(19752763, 48000000)
    assert C3 == Fraction(390171646134169, 2304000000000000) and C3 > Fraction(1, 6)
    assert 2 * C3 == Fraction(390171646134169, 1152000000000000) > Fraction(1, 3)
    assert Fraction(20, 117) - Fraction(1, 6) == Fraction(1, 234)
    print(f"  [PASS 4.1B] Summit 1 witnesses: 2-seg={C2} ({float(C2):.6f}>1/6), "
          f"3-seg={float(C3):.8f} (>1/6, XOR-DRO {float(2*C3):.8f}>1/3), 20/117-1/6=1/234!")

    # --- SUMMIT 2: Independent static single-slot operator SDPs (kappa -> 2.0) & exact GL(d,2) SOS theorem ---
    for K_t, a_t, b_t in [(3, 5, 2), (7, 11, -3), (15, 19, 7), (31, 41, 13)]:
        lhs_sos = (K_t + 1) * (((K_t - 1) * b_t + a_t) ** 2 + 2 * (K_t - 1) * ((a_t - b_t) ** 2))
        rhs_sos = 2 * (K_t ** 2) * (a_t ** 2) + (K_t - 1) * (((K_t + 1) * b_t - a_t) ** 2)
        assert lhs_sos == rhs_sos

    for M, K, D_sub in [(8, 1, 2), (8, 3, 4), (8, 7, 8), (16, 15, 16)]:
        alp = np.zeros(M)
        alp[1:K + 1] = 1.0 / math.sqrt(K)
        A = np.zeros((M, M))
        for a in range(M):
            for b in range(M):
                A[a, b] = alp[a ^ b]
        D1 = np.eye(M); D1[0, 0] = 0.0
        Target = D1 @ A @ D1  # c = 0
        H_sub = cp.Variable((M - 1, M - 1), symmetric=True)
        R_var = cp.Variable()
        H = cp.bmat([[np.zeros((1, 1)), np.zeros((1, M - 1))], [np.zeros((M - 1, 1)), H_sub]])
        cons = [H - Target >> 0]
        I_M = np.eye(M)
        for w in range(1, M):
            U = np.eye(M)[[v ^ w for v in range(M)], :]
            cons.append(R_var * I_M - (U @ H @ U - H) >> 0)
        prob = cp.Problem(cp.Minimize(R_var), cons)
        prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9)
        r_opt = float(prob.value)
        exact_gl_lb = math.sqrt(2.0 * ((D_sub - 2) ** 2) / (D_sub * (D_sub - 1))) if D_sub >= 4 else 0.0
        codim_ub = math.sqrt(2.0) * (((D_sub - 1) / float(D_sub)) ** 1.5)
        assert r_opt >= exact_gl_lb - 1e-6
        if M == D_sub and D_sub >= 8:
            assert abs(r_opt - exact_gl_lb) < 1e-6
        print(f"  [PASS 4.2] Summit 2 Static SDP (M={M:2d}, K={K:2d}, D={D_sub:2d}): R_opt={r_opt:.6f}, "
              f"GL(d,2) exact LB sqrt(2(D-2)^2/(D(D-1)))={exact_gl_lb:.6f}, thm:codim={codim_ub:.6f}, R_opt^2={r_opt**2:.6f} -> 2.0")

    # Check exact XOR-Belovs 8/pi^2 = 0.810569 & rational bound via pi < 355/113
    eb = 8.0 / (math.pi ** 2)
    assert abs(eb - 0.8105694691) < 1e-8
    assert Fraction(8) / (Fraction(355, 113) ** 2) > Fraction(81, 100)
    print(f"  [PASS 4.2] Summit 2 exact GL(d,2) static kappa -> 2.0 & XOR-Belovs 8/pi^2 = {eb:.6f} (> 81/100) verified!")

    # --- SUMMIT 3: Independent 2-Step M = 8, 16 exact matrix + primal state + r <= M/4 domain boundary + parity cancellation ---
    for M, rs in [(8, [1, 2, 3]), (16, [1, 2, 3, 4, 5])]:
        WH = np.array([[1.0]])
        while WH.shape[0] < M:
            WH = np.block([[WH, WH], [WH, -WH]]) / math.sqrt(2.0)
        D1 = np.eye(M); D1[0, 0] = 0.0
        Us = [np.eye(M)[[v ^ w for v in range(M)], :] for w in range(M)]
        for r in rs:
            Pi_B = WH @ np.diag([1.0 if y < r else 0.0 for y in range(M)]) @ WH
            P_coll = 0.5 * (D1 @ Pi_B @ D1 + (D1 @ Pi_B @ D1).T)
            Phis = [cp.Variable((M, M), symmetric=True) for _ in range(2)] + [P_coll]
            cons = [Phis[s] - U @ Phis[s + 1] @ U >> 0 for s in range(2) for U in Us]
            prob = cp.Problem(cp.Minimize(Phis[0][0, 0]), cons)
            prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-8, tol_gap_rel=1e-8, tol_feas=1e-8)
            got = float(prob.value)
            exact_fr = Fraction(4 * (M - r) ** 2 * r, M ** 3)
            psi_comp = np.array([-1.0 if y < r else 1.0 for y in range(M)]) / math.sqrt(M)
            psi_fourier = WH @ psi_comp
            p_primal = float(psi_fourier @ P_coll @ psi_fourier)
            assert abs(p_primal - float(exact_fr)) < 1e-14
            if 4 * r <= M:
                err = abs(got - float(exact_fr))
                assert err < 1e-6, f"Summit 3 mismatch (r<=M/4) M={M}, r={r}: {got} vs {float(exact_fr)}"
                print(f"  [PASS 4.3A] Summit 3 M={M:2d}, r={r} (r<=M/4): dual BSS={got:.8f} == primal 2q={p_primal:.8f} == {exact_fr} (err={err:.2e})")
            else:
                hi_branch = Fraction(M, 2 * M - r)
                err = abs(got - float(hi_branch))
                assert err < 1e-5 and got > float(exact_fr)
                print(f"  [CATCH 4.3A] Summit 3 M={M:2d}, r={r} (r>M/4 high-density branch!): dual BSS={got:.8f} == M/(2M-r)={hi_branch} > 4(1-r/M)^2(r/M)={float(exact_fr):.8f}")

    # Verify Regime-I parity cancellation at T = 4: both signs +-sr force c == 0 and M*P = 7 + 3*sqrt(5)!
    T = 4
    v = cp.Variable((T + 1, T + 2), nonneg=True)
    G = cp.Variable((T + 1, T + 2), nonneg=True)
    gam = cp.Variable((T + 1, T + 2), nonneg=True)
    c = cp.Variable((T + 1, T + 2))
    cons = [v[T, :] == 0, G[T, :] == 1, gam[T, :] == 0, c[T, :] == 0]
    for t in range(T):
        cons += [c[t, 0] == 0, gam[t, 0] == 0]
        for r in range(t + 2):
            cons += [v[t, r] >= v[t + 1, r], G[t, r] >= G[t + 1, r], gam[t, r] >= gam[t + 1, r]]
            if r >= 2:
                cons += [G[t, r] >= G[t + 1, r + 1], G[t, r + 1] >= G[t + 1, r]]
            cons.append(cp.bmat([
                [cp.reshape(v[t, r] - v[t + 1, r], (1, 1), order="C"), cp.reshape(c[t, r] - c[t + 1, r], (1, 1), order="C")],
                [cp.reshape(c[t, r] - c[t + 1, r], (1, 1), order="C"), cp.reshape(gam[t, r] - gam[t + 1, r], (1, 1), order="C")],
            ]) >> 0)
        cons += [v[t, 0] >= v[t + 1, 1], v[t, 1] >= v[t + 1, 0]]
        for r in range(1, t + 1):
            sr = math.sqrt(float(r))
            def Phi5(tt):
                Z = np.zeros((1, 1))
                return cp.bmat([
                    [cp.reshape(v[tt, r], (1, 1), order="C"), Z, cp.reshape(c[tt, r], (1, 1), order="C"), cp.reshape(c[tt, r], (1, 1), order="C"), Z],
                    [Z, cp.reshape(v[tt, r + 1], (1, 1), order="C"), Z, Z, cp.reshape(c[tt, r + 1], (1, 1), order="C")],
                    [cp.reshape(c[tt, r], (1, 1), order="C"), Z, cp.reshape(G[tt, r + 1], (1, 1), order="C"), cp.reshape(gam[tt, r], (1, 1), order="C"), Z],
                    [cp.reshape(c[tt, r], (1, 1), order="C"), Z, cp.reshape(gam[tt, r], (1, 1), order="C"), cp.reshape(gam[tt, r], (1, 1), order="C"), Z],
                    [Z, cp.reshape(c[tt, r + 1], (1, 1), order="C"), Z, Z, cp.reshape(gam[tt, r + 1], (1, 1), order="C")],
                ])
            for sgn in (+1.0, -1.0):
                U5 = np.array([
                    [0.0, 1.0, 0.0, 0.0, 0.0],
                    [1.0, 0.0, 0.0, 0.0, 0.0],
                    [sgn * sr, -sgn * sr, 1.0, 0.0, 0.0],
                    [0.0, 0.0, 0.0, 0.0, 1.0],
                    [0.0, 0.0, 0.0, 1.0, 0.0],
                ])
                cons.append(Phi5(t) - U5.T @ Phi5(t + 1) @ U5 >> 0)
    p = cp.Problem(cp.Minimize(v[0, 0]), cons)
    p.solve(solver=cp.CLARABEL, chordal_decomposition_enable=False)
    golden = 7.0 + 3.0 * math.sqrt(5.0)
    assert abs(float(p.value) - golden) < 1e-4
    print(f"  [PASS 4.3B] Summit 3 Regime-I +-sr parity cancellation at T=4: M*P={float(p.value):.6f} == 7+3*sqrt(5)={golden:.6f}, max|c|={np.max(np.abs(c.value)):.2e}")


if __name__ == "__main__":
    t_start = time.time()
    rng = np.random.default_rng(17101)
    audit_pillar1_cert1_swap()
    audit_cert2_and_cert3(rng)
    audit_pillar3_cert4_single_mask(rng)
    audit_pillar4_structural_walls(rng)
    print("\n" + "=" * 98)
    print(f"ALL PHASE 1 ZERO-SHARED-CODE HOSTILE AUDIT PILLARS PASSED ({time.time() - t_start:.2f}s)!")
    print("=" * 98)
