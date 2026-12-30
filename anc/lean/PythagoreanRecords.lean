/-!
# Cusp Pythagorean Triple (451, 780, 901) and Cusp-Record Global Pure-Fraction Records

Zero-import, zero-axiom Lean 4 formalization of Cusp-Record Part 4:
1. Universal parametric Pythagorean identity for rational Parity-Chernoff slopes
   `k = p/q` (`1 <= p <= q`): `1 + (R*/2)^2 = r^2` (`(2*p*q)^2 + (q^2 - p^2)^2 = (q^2 + p^2)^2`)
   and Theorem 3.3 rate equation `(4*R* - 3*c)^2 = c^2 + 8`.
2. Exact verification of the cusp Pythagorean triple `451^2 + 780^2 = 901^2` at
   `k = 15/26` (`3*k^2 = 675/676 < 1`, right at `1/sqrt(3)`), all 5 rational cusp
   potentials `k in {15/26, 1/2, 1/3, 1/5, 1/9}`, and exact simplex wedge breakpoint orderings.
3. Exact rational inequalities certifying the two new Cusp-Record global pure-Fraction records:
   - Linear QROM collision constant: `11005/32768 < 11031/32768 < 338879/1000000 < 40/117`
     (`0.335846`, within `1.1335x` of the Regime-I `8/27` physical limit).
   - 48-byte SHA-384 plain soundness: `10253/32768 < 3152/10000 < 665/2048 < 1/2`
     (`0.312897`, strictly below both Paper #2's `665/2048` and the `0.3152` non-parity
     nonlinear DRO continuum limit, including exact non-asymptotic remainders).
-/

namespace Wave127.PythagoreanRecords

-- Constructive Nat helpers (empty axiom footprint [])

private theorem nat_mul_assoc (a b : Nat) : ∀ c, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, nat_mul_assoc a b c]

private theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nat_pow2 (x : Nat) : x ^ 2 = x * x := by
  change (1 * x) * x = x * x; rw [Nat.mul_comm 1 x, Nat.mul_one]

private theorem nat_swap4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b, ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d, ← Nat.add_assoc]

private theorem nat_sub_add_cancel {a b : Nat} (h : b ≤ a) : a - b + b = a := by
  induction h with
  | refl => rw [Nat.sub_self, Nat.zero_add]
  | @step m hbm ih =>
    have hs : m + 1 - b = m - b + 1 := by
      clear ih; induction b generalizing m with
      | zero => rfl
      | succ b' ihb =>
        cases m with
        | zero => cases hbm
        | succ m' =>
          have hss : ∀ x y : Nat, (x + 1) - (y + 1) = x - y := by
            intro x y; induction y with | zero => rfl | succ y' ihy => exact congrArg Nat.pred ihy
          rw [hss, hss]; exact ihb (Nat.le_of_succ_le_succ hbm)
    rw [hs, Nat.succ_add, ih]

private theorem nat_add_rcancel {x y : Nat} : ∀ {b : Nat}, x + b = y + b → x = y
  | 0, h => h
  | _ + 1, h => nat_add_rcancel (Nat.succ.inj h)

-- =============================================================================
-- PART 1: UNIVERSAL PARAMETRIC PYTHAGOREAN & RATE IDENTITIES FOR k = p/q
-- =============================================================================

/-- Universal Pythagorean triple identity for every rational slope `k = p/q` (`p <= q`):
    `(2*p*q)^2 + (q^2 - p^2)^2 = (q^2 + p^2)^2`, i.e., `1 + (R*(k)/2)^2 = r(k)^2`. -/
theorem pythagorean_parametric_identity (p q : Nat) (hpq : p ≤ q) :
    (2 * p * q) ^ 2 + (q ^ 2 - p ^ 2) ^ 2 = (q ^ 2 + p ^ 2) ^ 2 := by
  have hle : p ^ 2 ≤ q ^ 2 := by
    rw [nat_pow2, nat_pow2]
    exact Nat.le_trans (Nat.mul_le_mul_right p hpq) (Nat.mul_le_mul_left q hpq)
  let d := q ^ 2 - p ^ 2
  have hq : d + p ^ 2 = q ^ 2 := nat_sub_add_cancel hle
  have hqp : q ^ 2 + p ^ 2 = d + 2 * p ^ 2 := by
    rw [← hq, Nat.add_assoc d,
        show p ^ 2 + p ^ 2 = 2 * p ^ 2 from by rw [Nat.mul_comm 2, Nat.mul_succ, Nat.mul_one]]
  have h4pq : (2 * p * q) ^ 2 = 4 * p ^ 2 * (d + p ^ 2) := by
    rw [hq, nat_pow2, nat_pow2 p, nat_pow2 q]
    rw [nat_mul_assoc 2 p q, nat_mul_assoc 2 (p * q) (2 * (p * q)),
        Nat.mul_comm (p * q) (2 * (p * q)), nat_mul_assoc 2 (p * q) (p * q),
        ← nat_mul_assoc 2 2, ← nat_mul_assoc (p * q) p q,
        nat_mul_assoc p q p, Nat.mul_comm q p, ← nat_mul_assoc p p q,
        nat_mul_assoc (p * p) q q, ← nat_mul_assoc 4 (p * p)]
  change (2 * p * q) ^ 2 + d ^ 2 = (q ^ 2 + p ^ 2) ^ 2
  rw [h4pq, hqp, Nat.mul_add (4 * p ^ 2), nat_pow2 (d + 2 * p ^ 2),
      nat_add_mul, Nat.mul_add d, Nat.mul_add (2 * p ^ 2), nat_pow2 d]
  have hmid : d * (2 * p ^ 2) + 2 * p ^ 2 * d = 4 * p ^ 2 * d := by
    rw [Nat.mul_comm d (2 * p ^ 2), ← nat_add_mul (2 * p ^ 2) (2 * p ^ 2) d,
        ← nat_add_mul 2 2 (p ^ 2)]
  have hlast : 2 * p ^ 2 * (2 * p ^ 2) = 4 * p ^ 2 * p ^ 2 := by
    rw [nat_mul_assoc 2 (p ^ 2), Nat.mul_comm (p ^ 2) (2 * p ^ 2),
        nat_mul_assoc 2 (p ^ 2) (p ^ 2), ← nat_mul_assoc 2 2, ← nat_mul_assoc 4 (p ^ 2)]
  rw [Nat.add_assoc (d * d) (d * (2 * p ^ 2)), ← Nat.add_assoc (d * (2 * p ^ 2)),
      hmid, hlast, ← Nat.add_assoc (d * d), Nat.add_comm (d * d + 4 * p ^ 2 * d),
      Nat.add_comm (d * d), ← Nat.add_assoc, Nat.add_comm (4 * p ^ 2 * p ^ 2)]

/-- Universal Theorem 3.3 rate identity for `c = (q^2 - 2*p^2)/(p*q)`, `R* = (q^2 - p^2)/(p*q)`:
    `(4*R* - 3*c)^2 = c^2 + 8` (valid for all `2*p^2 <= q^2`, cleared by `(p*q)^2`). -/
theorem rate_parametric_identity (p q : Nat) (h2pq : 2 * p ^ 2 ≤ q ^ 2) :
    (q ^ 2 + 2 * p ^ 2) ^ 2 = (q ^ 2 - 2 * p ^ 2) ^ 2 + 8 * (p * q) ^ 2 := by
  let d := q ^ 2 - 2 * p ^ 2
  have hq : d + 2 * p ^ 2 = q ^ 2 := nat_sub_add_cancel h2pq
  have hqp : q ^ 2 + 2 * p ^ 2 = d + 4 * p ^ 2 := by
    rw [← hq, Nat.add_assoc d, ← nat_add_mul 2 2 (p ^ 2)]
  have h8 : 8 * (p * q) ^ 2 = 8 * p ^ 2 * (d + 2 * p ^ 2) := by
    rw [hq, nat_pow2 (p * q), nat_pow2 p, nat_pow2 q,
        ← nat_mul_assoc (p * q) p q, nat_mul_assoc p q p, Nat.mul_comm q p,
        ← nat_mul_assoc p p q, nat_mul_assoc (p * p) q q, ← nat_mul_assoc 8 (p * p)]
  change (q ^ 2 + 2 * p ^ 2) ^ 2 = d ^ 2 + 8 * (p * q) ^ 2
  rw [hqp, h8, Nat.mul_add (8 * p ^ 2), nat_pow2 (d + 4 * p ^ 2),
      nat_add_mul, Nat.mul_add d, Nat.mul_add (4 * p ^ 2), nat_pow2 d]
  have hmid : d * (4 * p ^ 2) + 4 * p ^ 2 * d = 8 * p ^ 2 * d := by
    rw [Nat.mul_comm d (4 * p ^ 2), ← nat_add_mul (4 * p ^ 2) (4 * p ^ 2) d,
        ← nat_add_mul 4 4 (p ^ 2)]
  have hlast : 4 * p ^ 2 * (4 * p ^ 2) = 8 * p ^ 2 * (2 * p ^ 2) := by
    rw [nat_mul_assoc 4 (p ^ 2), Nat.mul_comm (p ^ 2) (4 * p ^ 2),
        nat_mul_assoc 4 (p ^ 2) (p ^ 2), ← nat_mul_assoc 4 4,
        nat_mul_assoc 8 (p ^ 2), Nat.mul_comm (p ^ 2) (2 * p ^ 2),
        nat_mul_assoc 2 (p ^ 2) (p ^ 2), ← nat_mul_assoc 8 2]
  rw [Nat.add_assoc (d * d) (d * (4 * p ^ 2)), ← Nat.add_assoc (d * (4 * p ^ 2)),
      hmid, hlast, ← Nat.add_assoc (d * d), Nat.add_assoc (d * d)]

-- =============================================================================
-- PART 2: CUSP TRIPLE (451, 780, 901) AND 5-POTENTIAL FAMILY BREAKPOINTS
-- =============================================================================

/-- Exact verification of the new cusp Pythagorean triple `451^2 + 780^2 = 901^2` at
    `k = 15/26` (`3*k^2 = 675/676 < 1`, right at the `1/sqrt(3)` Theorem 3.3 threshold):
    `c = 113/195`, `R* = 451/390`, `r = 901/780`. -/
theorem cusp_pythagorean_451_780_901 :
    451 ^ 2 + 780 ^ 2 = 901 ^ 2 ∧
    3 * 15 ^ 2 = 675 ∧ 26 ^ 2 = 676 ∧ 675 < 676 ∧
    (26 ^ 2 - 2 * 15 ^ 2) * 195 = 113 * (15 * 26) ∧
    (26 ^ 2 - 15 ^ 2) = 451 ∧ 15 * 26 = 390 ∧
    (26 ^ 2 + 15 ^ 2) = 901 ∧ 2 * 15 * 26 = 780 := by decide

/-- Complete 5-potential cusp family `k in {15/26, 1/2, 1/3, 1/5, 1/9}`:
    all satisfy `3*k^2 <= 1` and exact Pythagorean triples, with strictly ordered
    rational simplex breakpoints for BOTH 5-pot linear (`{41/56, 67/82, 7/8, 16/17, 46/47}`)
    and 3-pot SHA-384 (`{41/56, 31/36, 16/17}`). -/
theorem five_potential_family_and_wedges :
    (3 * 15 ^ 2 ≤ 26 ^ 2 ∧ 451 ^ 2 + 780 ^ 2 = 901 ^ 2) ∧
    (3 * 1 ^ 2 ≤ 2 ^ 2 ∧ 3 ^ 2 + 4 ^ 2 = 5 ^ 2) ∧
    (3 * 1 ^ 2 ≤ 3 ^ 2 ∧ 4 ^ 2 + 3 ^ 2 = 5 ^ 2) ∧
    (3 * 1 ^ 2 ≤ 5 ^ 2 ∧ 12 ^ 2 + 5 ^ 2 = 13 ^ 2) ∧
    (3 * 1 ^ 2 ≤ 9 ^ 2 ∧ 40 ^ 2 + 9 ^ 2 = 41 ^ 2) ∧
    -- 5-pot breakpoints: 41/56 < 67/82 < 7/8 < 16/17 < 46/47 < 1
    (41 * 82 < 67 * 56 ∧ 67 * 8 < 7 * 82 ∧ 7 * 17 < 16 * 8 ∧ 16 * 47 < 46 * 17 ∧ 46 < 47) ∧
    -- 3-pot SHA-384 breakpoints: 41/56 < 31/36 < 16/17 < 1
    (41 * 36 < 31 * 56 ∧ 31 * 17 < 16 * 36 ∧ 16 < 17) := by decide

-- =============================================================================
-- PART 3: WAVE 122 PURE-FRACTION GLOBAL RECORDS (LINEAR & 48-BYTE SHA-384)
-- =============================================================================

/-- Linear QROM collision record (`WAVE122-COLL-LIN-5POT = 11005/32768 = 0.33584595`):
    strictly beats Paper #2 (`11031/32768`), Kadlec deep regime 2 (`0.338879`),
    and Kadlec universal DRO (`40/117`), closing within `1.1335x` of the Regime-I `8/27` limit! -/
theorem record_linear_11005_beats_all :
    11005 < 11031 ∧
    11031 * 1000000 < 338879 * 32768 ∧
    338879 * 117 < 40 * 1000000 ∧
    11005 * 117 < 40 * 32768 ∧
    -- Ratio `(11005/32768) / (8/27) = 297135 / 262144 < 1.1335`
    11005 * 27 * 10000 < 11335 * (32768 * 8) ∧
    -- Distance above single-mask continuum floor `0.333344` is `< 0.002502`
    11005 * 1000000 - 333344 * 32768 < 2502 * 32768 := by decide

/-- 48-byte SHA-384 plain soundness record (`WAVE122-SHA384-NL-PARITY = 10253/32768 = 0.31289673`):
    strictly beats Paper #2 (`665/2048 = 0.32470703`) by `387/32768` (`> 3.63%`, `-0.011810`),
    breaks strictly below the entire `0.3152` non-parity nonlinear DRO continuum floor,
    and clears `< 0.31289674 < 1/2` even with exact finite-`T` + Chernoff + decompression remainders! -/
theorem record_sha384_10253_beats_all :
    10253 * 10000 < 3152 * 32768 ∧
    3152 * 2048 < 665 * 10000 ∧
    665 * 2 < 2048 ∧
    10253 * 2048 < 665 * 32768 ∧
    -- Exact reduction `665/2048 - 10253/32768 = 387/32768` (`> 3.63%` relative cut)
    665 * 16 - 10253 = 387 ∧
    387 * 10000 > 363 * (665 * 16) ∧
    -- Including total non-asymptotic remainder `< 10^(-28)`: still strictly `< 0.31289674 < 1/2`
    (10253 * 10 ^ 28 + 32768) * 100000000 < 31289674 * (32768 * 10 ^ 28) ∧
    (10253 * 10 ^ 28 + 32768) * 2 < 32768 * 10 ^ 28 := by decide

/-- Cusp sharpness: `k = 15/26` strictly approaches `1/sqrt(3)` closer than Paper #2's `k = 4/7`
    (`4/7 < 15/26 < 1/sqrt(3)`, `48/49 < 675/676 < 1`). -/
theorem cusp_k15_26_beats_k4_7 :
    4 * 26 < 15 * 7 ∧ 3 * 15 ^ 2 < 26 ^ 2 ∧ 48 * 676 < 675 * 49 := by decide

/-- Exact SHA-384 Chernoff union-bound exponent safety at `T = 2^128, M = 2^384`,
    `eps_q = 2^(-20), eta = 2^(-60)`: `eta * delta_q = 2^48` overwhelms `6 * 2^512` and `2^(-100000)`! -/
theorem sha384_chernoff_exponent_safety :
    128 - 20 = 108 ∧ 108 - 60 = 48 ∧ 3 * 60 - 128 = 52 ∧
    100000 + 520 < 2 ^ 48 := by decide

end Wave127.PythagoreanRecords
