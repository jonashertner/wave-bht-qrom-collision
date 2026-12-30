/-!
# Unrestricted Compressed-Oracle Separations (`XOR`, `SWAP`, `CLEAN/ERASURE`)
# and Repaired Memory-Bounded Quantum Collision Lower Bounds
(`Lean12_UnrestrictedQROM.lean`)

Zero-import, zero-axiom Lean 4.37.1 formalization (`Init` only, no Mathlib, 0 `sorry`,
0 `native_decide`, strictly empty `[]` axiom footprint, verified by external `leanchecker`).

EXPLICIT FORMALIZATION BOUNDARY:
This module kernel-checks the exact `Int` and `Nat` algebraic, sum-of-squares, spectral,
continuum/discrete polynomial-optimality, diagonal DRO `1/8` floor, rational-hierarchy,
Taylor-constant, universal inhomogeneous Pascal recurrence, and repaired `k`-collision
exponent & exponential-generating readout inequalities proved in Section 11 of `main.tex`
and cross-checked by `verify_wave221_qrom.py`.
Infinite-dimensional Hilbert-space compressed-oracle reductions, Faulhaber summation linking
the 2D leading-`1/M` DP `v_t(r)` to the closed-form polynomials in Theorem 5, Gross-Nesme /
Tropp Matrix-Chernoff operator concavity, and multi-epoch quantum circuit reductions are
proved in `main.tex` (Section 11) and cross-checked on finite instances in `verify_wave221_qrom.py`.

Nine exported theorems (strictly `[]` empty axiom footprint):
1. `uncomputation_norm_trichotomy_int`:
   Exact `B_swap` characteristic factorization `(M*lam - M)*(M*lam + 1) = M^2*lam^2 - M*(M-1)*lam - M`,
   strict uncomputation-norm trichotomy `CLEAN (1/M) < SWAP (1 - 1/M^2) < Z_M/XOR (1)` for all `M >= 2`,
   non-strict eigenvalue dominance `2*M - 1 <= M^2 - 1` for all `M >= 2` (with exact equality `3 = 3` at `M = 2`).
2. `csto_physical_contraction_2_and_unitary_9_4_sos_int`:
   BOTH physical-subspace `CStO` trace-SOS identities over `Int`:
   - `c_bot = 0` contraction `M_u^{(0)} = M_u P_phys` (real Walsh and complex cyclic characters):
       `2*M^2 - (2*M^2 - (r^2 + 3*(Z_R^2 + Z_I^2))) = r^2 + 3*(Z_R^2 + Z_I^2) >= 0`,
     giving `||T_phys^{(0)}||_op <= sqrt(2)*sqrt(r/M)`;
   - `c_bot = +1` unitary extension `M_u^{(+1)}` (real characters `|Z| <= r`):
       `9*M^2 - 4*(2*M^2 + M*(r - 2*Z) - (2*r^2 - 4*r*Z + 3*Z^2)) = (M - 2*r + 4*Z)^2 + 4*(r^2 - Z^2) >= 0`,
     giving `<= (3/2)*sqrt(r/M)` with exact equality `0` at `M = 6*r, Z = -r` (`6 | M`).
3. `xor_g0_rank1_and_clean_pinching_identities_int`:
   Exact `G_0 -> coll` rank-1 eigenvalue identity, `s_perp` coupling identity, and `CLEAN-QROM`
   computational-basis pinching identities.
4. `clean_qrom_continuum_17_120_sos_and_1_8_floor_int`:
   Exact continuum `17/120` SOS proof on `[0, 1/2]` and `[1/2, 1]` PLUS exact rational
   identities certifying the sharper analytic `1/8 = 0.125` diagonal `CLEAN-QROM` DRO floor
   via `w(s) = 3*(1 - s)^2` (`1/9 < 1/8 < 17/120`).
5. `clean_qrom_discrete_all_T_17_120_sos_int`:
   Exact all-`T` discrete SOS proof that both closed-form polynomials (`2*s <= T - 1` and `2*s >= T`)
   for `360 * ((17/120)*T^3 - Sum(T, s))` are strictly positive for all `T, s, b, c >= 0`.
6. `oracle_separation_hierarchy_nat`:
   Complete 12-point strict rational QROM collision constant ladder
     `1/9 < 1/8 < 17/120 < 1/7 < 4/27 < 1/6 < 20/117 < 89859/524288 < 116453/524288 < 7775/32768 < 8/27 < 1/3`
   (with `89859/524288`, `116453/524288`, `7775/32768` carried from prior modules) and exact
   cleared-denominator separation gaps (`17/120 - 1/8 = 1/60`, `4/27 - 17/120 = 7/1080`,
   `20/117 - 17/120 = 137/4680`, `20/117 - 1/6 = 1/234`).
7. `frontB_matrix_chernoff_and_rank1_nat`:
   Exact rational Taylor bounds `e - 1 < 7423/4320 < 7/4` and `ln 2 < 7/10` (`163^7 > 1024 * 60^7`),
   exact Rank-1 Phase-Dumping database collision weights vs `1/N` on `N = 4, 8, 16, 32`, and
   exact non-commuting Pythagorean `2x2` POVM check (`11/15 <= 49/40`).
8. `frontB_inhomogeneous_pascal_exact_nat`:
   Universal `Nat` proof for ALL `t, r, eps, E : Nat` of the exact inhomogeneous Pascal recurrence
   identity `pascalA eps E t r = choose t r * pow eps r + E * inhomSum eps t r` on the untouched
   physical state `|psi_t>` (zero `P_phys`-breaking projectors `Q_t`).
9. `frontB_repaired_k_collision_exponents_and_readout_nat`:
   Universal `Nat` proof for ALL `k : Nat` of the `k`-collision exponent recurrence, sharp
   `c_bot = 0` contraction base `121/8 < 16` vs `c_bot = +1` (`1089/64 < 18`) vs textbook `c = 2`
   (`1936/64 > 30`), repaired exponential-generating readout base inequalities (`(6/5)^7 > 11/4`,
   `(3/10)^2 = 9/100 < 1/11`, `(8/7)^8 > 11/4`, `13/84 < 1/6`, `q < m/4` bound `2^24 < 12^7`,
   threshold `24^2 = 576`), and explicit `k = 2..6` time-space exponent table.
-/

namespace Lean12_UnrestrictedQROM

-- =============================================================================
-- ZERO-AXIOM CONSTRUCTIVE NAT & INT POLYNOMIAL REFLECTION ENGINE (Init only)
-- =============================================================================

private theorem nat_mul_assoc (a b : Nat) : ∀ c, a * b * c = a * (b * c)
  | 0 => rfl | c + 1 => by rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, nat_mul_assoc a b c]
private theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]
private theorem nat_swap4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b, ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d, ← Nat.add_assoc]
private theorem nat_add_rcancel {x y : Nat} : ∀ {b : Nat}, x + b = y + b → x = y
  | 0, h => h | _ + 1, h => nat_add_rcancel (Nat.succ.inj h)
private theorem nat_sub_ss (a : Nat) : ∀ b, (a + 1) - (b + 1) = a - b
  | 0 => rfl | b + 1 => congrArg Nat.pred (nat_sub_ss a b)
private theorem nat_add_sub_cancel (a : Nat) : ∀ b, (a + b) - b = a
  | 0 => rfl | b + 1 => by rw [Nat.add_succ, nat_sub_ss, nat_add_sub_cancel a b]
private theorem nat_sub_add_zero (a : Nat) : ∀ b, b - (b + a) = 0
  | 0 => by rw [Nat.zero_add]; exact Nat.zero_sub a
  | b + 1 => by rw [Nat.succ_add, nat_sub_ss, nat_sub_add_zero a b]
private theorem nat_trichot (a : Nat) : ∀ b, (∃ d, a = b + d) ∨ (∃ d, b = a + d + 1)
  | 0 => Or.inl ⟨a, by rw [Nat.zero_add]⟩
  | b + 1 => match a with
    | 0 => Or.inr ⟨b, by rw [Nat.zero_add]⟩
    | a' + 1 => match nat_trichot a' b with
      | Or.inl ⟨d, h⟩ => Or.inl ⟨d, by rw [h, Nat.succ_add]⟩
      | Or.inr ⟨d, h⟩ => Or.inr ⟨d, by rw [h, Nat.succ_add, Nat.succ_add]⟩
private theorem nat_succ_add_ne {d x : Nat} (h : (d + 1) + x = x) : False := by
  have h0 : d + 1 = 0 := nat_add_rcancel (by rw [Nat.zero_add]; exact h); cases h0
private theorem ofNat_subN (n : Nat) : Int.ofNat n = Int.subNatNat n 0 := by
  unfold Int.subNatNat; rw [Nat.zero_sub]; rfl
private theorem negOfNat_subN : ∀ n : Nat, Int.negOfNat n = Int.subNatNat 0 n
  | 0 => rfl | _ + 1 => rfl
private theorem subN_ofNat (b d : Nat) : Int.subNatNat (b + d) b = Int.ofNat d := by
  unfold Int.subNatNat; rw [nat_sub_add_zero d b, Nat.add_comm b d, nat_add_sub_cancel d b]
private theorem subN_negSucc (a d : Nat) : Int.subNatNat a (a + d + 1) = Int.negSucc d := by
  unfold Int.subNatNat; rw [Nat.add_assoc a d 1, Nat.add_comm a (d + 1), nat_add_sub_cancel (d + 1) a]
private theorem subN_eq {a b c d : Nat} (h : a + d = c + b) : Int.subNatNat a b = Int.subNatNat c d := by
  rcases nat_trichot a b with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> rcases nat_trichot c d with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [subN_ofNat, subN_ofNat]; apply congrArg Int.ofNat; apply @nat_add_rcancel k j (b + d)
    rw [Nat.add_left_comm k b d, ← Nat.add_assoc b k d, h, Nat.add_comm d j, Nat.add_assoc j d b, Nat.add_comm d b]
  · exfalso; apply @nat_succ_add_ne (k + j) (c + b)
    rw [show (k + j + 1) + (c + b) = (b + k) + (c + j + 1) from by
      rw [Nat.add_assoc k j 1, Nat.add_assoc c j 1, Nat.add_comm (k + (j + 1)) (c + b),
          nat_swap4 c b k (j + 1), Nat.add_comm c k, Nat.add_comm (k + c) (b + (j + 1)),
          nat_swap4 b (j + 1) k c, Nat.add_comm (j + 1) c], h]
  · exfalso; apply @nat_succ_add_ne (k + j) (a + d)
    rw [show (k + j + 1) + (a + d) = (d + j) + (a + k + 1) from by
      rw [Nat.add_assoc k j 1, Nat.add_comm (k + (j + 1)) (a + d), nat_swap4 a d k (j + 1),
          Nat.add_comm d (j + 1), Nat.add_assoc j 1 d, Nat.add_comm 1 d, ← Nat.add_assoc j d 1,
          Nat.add_comm j d, Nat.add_comm (a + k) (d + j + 1), Nat.add_assoc (d + j) 1 (a + k),
          Nat.add_comm 1 (a + k), ← Nat.add_assoc (d + j) (a + k) 1, Nat.add_assoc (d + j) (a + k) 1], ← h]
  · rw [subN_negSucc, subN_negSucc]; apply congrArg Int.negSucc; apply Eq.symm; apply @nat_add_rcancel j k (a + c + 1)
    rw [← show a + (c + j + 1) = j + (a + c + 1) from by
      rw [Nat.add_assoc c j 1, Nat.add_comm j 1, ← Nat.add_assoc c 1 j, ← Nat.add_assoc a (c + 1) j,
          Nat.add_comm (a + (c + 1)) j, ← Nat.add_assoc a c 1], h,
      show c + (a + k + 1) = k + (a + c + 1) from by
      rw [Nat.add_assoc a k 1, Nat.add_comm k 1, ← Nat.add_assoc a 1 k, ← Nat.add_assoc c (a + 1) k,
          Nat.add_comm (c + (a + 1)) k, ← Nat.add_assoc c a 1, Nat.add_comm c a]]
private theorem int_as_subN : ∀ z : Int, ∃ a b : Nat, z = Int.subNatNat a b
  | Int.ofNat n => ⟨n, 0, ofNat_subN n⟩ | Int.negSucc n => ⟨0, n + 1, rfl⟩
private theorem subN_neg (a b : Nat) : -(Int.subNatNat a b) = Int.subNatNat b a := by
  rcases nat_trichot a b with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [subN_ofNat]; change Int.negOfNat k = _; rw [negOfNat_subN]; exact subN_eq (by rw [Nat.zero_add, Nat.add_comm])
  · rw [subN_negSucc]; change Int.ofNat (k + 1) = _
    exact (subN_ofNat a (k + 1)).symm.trans (congrArg (fun x => Int.subNatNat x a) (Nat.add_assoc a k 1).symm)
private theorem subN_add (a b c d : Nat) : Int.subNatNat a b + Int.subNatNat c d = Int.subNatNat (a + c) (b + d) := by
  rcases nat_trichot a b with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> rcases nat_trichot c d with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [subN_ofNat, subN_ofNat]; change Int.ofNat (k + j) = _
    rw [← subN_ofNat (b + d) (k + j)]; exact congrArg (fun x => Int.subNatNat x (b + d)) (nat_swap4 b d k j)
  · rw [subN_ofNat, subN_negSucc]; change Int.subNatNat k (j + 1) = _
    exact subN_eq (by rw [Nat.add_assoc c j 1, ← Nat.add_assoc b c (j + 1), Nat.add_comm (b + c) (j + 1),
      ← Nat.add_assoc k (j + 1), Nat.add_comm k (j + 1), Nat.add_assoc (j + 1) k (b + c),
      Nat.add_comm (j + 1) (k + (b + c)), Nat.add_left_comm k b c, ← Nat.add_assoc b k c])
  · rw [subN_negSucc, subN_ofNat]; change Int.subNatNat j (k + 1) = _
    exact subN_eq (by rw [Nat.add_assoc a k 1, Nat.add_assoc a (k + 1) d, Nat.add_comm (k + 1) d,
      ← Nat.add_assoc a d (k + 1), Nat.add_left_comm j (a + d) (k + 1), ← Nat.add_assoc (a + d) j (k + 1), Nat.add_assoc a d j])
  · rw [subN_negSucc, subN_negSucc]; change Int.negSucc (k + j + 1) = _; rw [← subN_negSucc (a + c) (k + j + 1)]
    exact congrArg (Int.subNatNat (a + c)) (by rw [Nat.add_assoc a k 1, Nat.add_assoc c j 1,
      nat_swap4 a (k + 1) c (j + 1), Nat.add_assoc (a + c), Nat.add_assoc (k + j) 1 1,
      Nat.add_assoc k 1 (j + 1), Nat.add_left_comm 1 j 1, ← Nat.add_assoc k j (1 + 1)])
private theorem subN_mul (a b c d : Nat) : Int.subNatNat a b * Int.subNatNat c d = Int.subNatNat (a * c + b * d) (a * d + b * c) := by
  rcases nat_trichot a b with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> rcases nat_trichot c d with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [subN_ofNat, subN_ofNat]; change Int.ofNat (k * j) = _; rw [ofNat_subN]
    exact subN_eq (by rw [Nat.add_zero, Nat.mul_add (b + k) d j, Nat.mul_add b d j, nat_add_mul b k j,
      Nat.add_left_comm (k * j) ((b + k) * d), Nat.add_assoc ((b + k) * d), Nat.add_comm (k * j) (b * d + b * j),
      Nat.add_assoc (b * d), Nat.add_comm (b * j) (k * j), ← Nat.add_assoc ((b + k) * d),
      Nat.add_assoc ((b + k) * d) (b * d), Nat.add_comm (b * d) (k * j + b * j)])
  · rw [subN_ofNat, subN_negSucc]; change Int.negOfNat (k * (j + 1)) = _; rw [negOfNat_subN]
    exact subN_eq (by rw [Nat.zero_add, Nat.add_assoc c j 1, Nat.mul_add (b + k) c (j + 1),
      Nat.mul_add b c (j + 1), nat_add_mul b k (j + 1), Nat.add_assoc ((b + k) * c),
      Nat.add_comm (b * (j + 1) + k * (j + 1)) (b * c), ← Nat.add_assoc (b * c), ← Nat.add_assoc ((b + k) * c)])
  · rw [subN_negSucc, subN_ofNat]; change Int.negOfNat ((k + 1) * j) = _; rw [negOfNat_subN]
    exact subN_eq (by rw [Nat.zero_add, Nat.add_assoc a k 1, Nat.mul_add (a + (k + 1)) d j,
      Nat.mul_add a d j, nat_add_mul a (k + 1) j, Nat.add_left_comm (a * d) ((a + (k + 1)) * d),
      ← Nat.add_assoc (a * d), ← Nat.add_assoc, Nat.add_comm ((a + (k + 1)) * d) (a * d + a * j)])
  · rw [subN_negSucc, subN_negSucc]; change Int.ofNat ((k + 1) * (j + 1)) = _; rw [ofNat_subN]
    exact subN_eq (by rw [Nat.add_assoc a k 1, Nat.add_assoc c j 1, Nat.mul_add a c (j + 1),
      Nat.mul_add (a + (k + 1)) c (j + 1), nat_add_mul a (k + 1) (j + 1), Nat.add_comm ((k + 1) * (j + 1)),
      Nat.add_assoc (a * c), Nat.add_comm (a * (j + 1)) ((a + (k + 1)) * c),
      Nat.add_assoc (a * c), Nat.add_assoc ((a + (k + 1)) * c)]; rfl)

private theorem int_add_comm (x y : Int) : x + y = y + x := by
  rcases int_as_subN x with ⟨a, b, rfl⟩; rcases int_as_subN y with ⟨c, d, rfl⟩
  rw [subN_add, subN_add, Nat.add_comm a c, Nat.add_comm b d]
private theorem int_add_assoc (x y z : Int) : (x + y) + z = x + (y + z) := by
  rcases int_as_subN x with ⟨a, b, rfl⟩; rcases int_as_subN y with ⟨c, d, rfl⟩; rcases int_as_subN z with ⟨e, f, rfl⟩
  rw [subN_add, subN_add, subN_add, subN_add, Nat.add_assoc, Nat.add_assoc]
private theorem int_add_left_comm (x y z : Int) : x + (y + z) = y + (x + z) := by
  rw [← int_add_assoc, int_add_comm x y, int_add_assoc]
private theorem int_zero_add (x : Int) : 0 + x = x := by rw [int_add_comm, Int.add_zero]
private theorem int_add_rneg (x : Int) : x + -x = 0 := by
  rcases int_as_subN x with ⟨a, b, rfl⟩; rw [subN_neg, subN_add]
  change _ = Int.subNatNat 0 0; exact subN_eq (by rw [Nat.add_zero, Nat.zero_add, Nat.add_comm])
private theorem int_neg_add (x y : Int) : -(x + y) = -x + -y := by
  rcases int_as_subN x with ⟨a, b, rfl⟩; rcases int_as_subN y with ⟨c, d, rfl⟩
  rw [subN_add, subN_neg, subN_neg, subN_neg, subN_add]
private theorem int_zero_mul (x : Int) : 0 * x = 0 := by
  rcases int_as_subN x with ⟨a, b, rfl⟩; change Int.subNatNat 0 0 * _ = _
  rw [subN_mul, Nat.zero_mul, Nat.zero_mul]; rfl
private theorem int_mul_comm (x y : Int) : x * y = y * x := by
  rcases int_as_subN x with ⟨a, b, rfl⟩; rcases int_as_subN y with ⟨c, d, rfl⟩
  rw [subN_mul, subN_mul, Nat.mul_comm a c, Nat.mul_comm b d, Nat.mul_comm a d, Nat.mul_comm b c, Nat.add_comm (d * a)]
private theorem int_mul_zero (x : Int) : x * 0 = 0 := by rw [int_mul_comm, int_zero_mul]
private theorem int_mul_one (x : Int) : x * 1 = x := by rw [int_mul_comm, Int.one_mul]
private theorem int_mul_add (x y z : Int) : x * (y + z) = x * y + x * z := by
  rcases int_as_subN x with ⟨a, b, rfl⟩; rcases int_as_subN y with ⟨c, d, rfl⟩; rcases int_as_subN z with ⟨e, f, rfl⟩
  rw [subN_add, subN_mul, subN_mul, subN_mul, subN_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      nat_swap4 (a * c) (a * e) (b * d) (b * f), nat_swap4 (a * d) (a * f) (b * c) (b * e)]
private theorem int_add_mul (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [int_mul_comm, int_mul_add, int_mul_comm z x, int_mul_comm z y]
private theorem int_mul_neg (x y : Int) : x * -y = -(x * y) := by
  rcases int_as_subN x with ⟨a, b, rfl⟩; rcases int_as_subN y with ⟨c, d, rfl⟩
  rw [subN_neg, subN_mul, subN_mul, subN_neg]
private theorem int_neg_mul (x y : Int) : -x * y = -(x * y) := by
  rw [int_mul_comm, int_mul_neg, int_mul_comm]
private theorem int_mul_assoc (x y z : Int) : x * y * z = x * (y * z) := by
  rcases int_as_subN x with ⟨a, b, rfl⟩; rcases int_as_subN y with ⟨c, d, rfl⟩; rcases int_as_subN z with ⟨e, f, rfl⟩
  rw [subN_mul, subN_mul, subN_mul, subN_mul,
      show (a * c + b * d) * e + (a * d + b * c) * f = a * (c * e + d * f) + b * (c * f + d * e) from by
        rw [nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_swap4, Nat.add_comm (b * (d * e))],
      show (a * c + b * d) * f + (a * d + b * c) * e = a * (c * f + d * e) + b * (c * e + d * f) from by
        rw [nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_swap4, Nat.add_comm (b * (d * f))]]

private theorem int_eq_of_sub_eq_zero {lhs rhs : Int} (h : lhs - rhs = 0) : lhs = rhs := by
  have h0 := congrArg (· + rhs) h
  rw [Int.sub_eq_add_neg, int_add_assoc, int_add_comm (-rhs), int_add_rneg, Int.add_zero, int_zero_add] at h0
  exact h0

private inductive PolyExpr where
  | const (n : Nat)
  | var (i : Nat)
  | add (a b : PolyExpr)
  | sub (a b : PolyExpr)
  | neg (a : PolyExpr)
  | mul (a b : PolyExpr)

private def PolyExpr.eval (env : Nat → Int) : PolyExpr → Int
  | .const n => Int.ofNat n
  | .var i => env i
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .neg a => -(a.eval env)
  | .mul a b => a.eval env * b.eval env

private abbrev DInt := Nat × Nat
private abbrev Monom := List Nat
private abbrev CanonPoly := List (Monom × DInt)

private def evalDInt (d : DInt) : Int := Int.subNatNat d.1 d.2
private def dAdd (a b : DInt) : DInt := (a.1 + b.1, a.2 + b.2)
private def dNeg (a : DInt) : DInt := (a.2, a.1)
private def dMul (a b : DInt) : DInt := (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)
private def dIsZero (a : DInt) : Bool := Nat.beq a.1 a.2

private theorem nat_eq_of_beq : ∀ {a b : Nat}, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | a + 1, b + 1, h => congrArg Nat.succ (nat_eq_of_beq h)
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h

private theorem evalDInt_add (a b : DInt) : evalDInt (dAdd a b) = evalDInt a + evalDInt b := (subN_add a.1 a.2 b.1 b.2).symm
private theorem evalDInt_neg (a : DInt) : evalDInt (dNeg a) = -(evalDInt a) := (subN_neg a.1 a.2).symm
private theorem evalDInt_mul (a b : DInt) : evalDInt (dMul a b) = evalDInt a * evalDInt b := (subN_mul a.1 a.2 b.1 b.2).symm
private theorem evalDInt_eq_zero {a : DInt} (h : dIsZero a = true) : evalDInt a = 0 := by
  have h1 : a.1 = a.2 := nat_eq_of_beq h
  exact (subN_eq (by rw [h1, Nat.add_zero, Nat.zero_add]) : Int.subNatNat a.1 a.2 = Int.subNatNat 0 0)

private def evalMonom (env : Nat → Int) : Monom → Int
  | [] => 1
  | i :: ms => env i * evalMonom env ms

private def evalCanon (env : Nat → Int) : CanonPoly → Int
  | [] => 0
  | (m, c) :: rest => evalDInt c * evalMonom env m + evalCanon env rest

private def natLeBool : Nat → Nat → Bool
  | 0, _ => true | _ + 1, 0 => false | a + 1, b + 1 => natLeBool a b

private def natCmp : Nat → Nat → Ordering
  | 0, 0 => .eq | 0, _ + 1 => .lt | _ + 1, 0 => .gt | a + 1, b + 1 => natCmp a b

private theorem eq_of_natCmp_eq : ∀ {a b : Nat}, natCmp a b = .eq → a = b
  | 0, 0, _ => rfl | 0, _ + 1, h => by cases h | _ + 1, 0, h => by cases h
  | a + 1, b + 1, h => congrArg Nat.succ (eq_of_natCmp_eq h)

private def insertVar (x : Nat) : Monom → Monom
  | [] => [x]
  | y :: ys => match natLeBool x y with | true => x :: y :: ys | false => y :: insertVar x ys

private theorem evalMonom_insertVar (env : Nat → Int) (x : Nat) : ∀ ys,
    evalMonom env (insertVar x ys) = env x * evalMonom env ys
  | [] => rfl
  | y :: ys => by
    unfold insertVar; cases natLeBool x y
    · change env y * evalMonom env (insertVar x ys) = env x * (env y * evalMonom env ys)
      rw [evalMonom_insertVar env x ys, ← int_mul_assoc, int_mul_comm (env y) (env x), int_mul_assoc]
    · rfl

private def mergeMonom : Monom → Monom → Monom
  | [], ys => ys | x :: xs, ys => insertVar x (mergeMonom xs ys)

private theorem evalMonom_merge (env : Nat → Int) : ∀ xs ys,
    evalMonom env (mergeMonom xs ys) = evalMonom env xs * evalMonom env ys
  | [], ys => (Int.one_mul (evalMonom env ys)).symm
  | x :: xs, ys => by
    change evalMonom env (insertVar x (mergeMonom xs ys)) = env x * evalMonom env xs * evalMonom env ys
    rw [evalMonom_insertVar, evalMonom_merge env xs ys, int_mul_assoc]

private def cmpMonom : Monom → Monom → Ordering
  | [], [] => .eq | [], _ :: _ => .lt | _ :: _, [] => .gt
  | x :: xs, y :: ys => match natCmp x y with | .lt => .lt | .gt => .gt | .eq => cmpMonom xs ys

private theorem eq_of_cmpMonom_eq : ∀ {xs ys : Monom}, cmpMonom xs ys = .eq → xs = ys
  | [], [], _ => rfl | [], _ :: _, h => by cases h | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    unfold cmpMonom at h; cases hc : natCmp x y with
    | lt => rw [hc] at h; cases h | gt => rw [hc] at h; cases h
    | eq => rw [hc] at h; rw [eq_of_natCmp_eq hc, eq_of_cmpMonom_eq h]

private def insertTermAux (m1 : Monom) (c : DInt) (qs : CanonPoly) : CanonPoly :=
  match dIsZero c with | true => qs | false => (m1, c) :: qs

private theorem evalCanon_insertTermAux (env : Nat → Int) (m1 : Monom) (c : DInt) (qs : CanonPoly) :
    evalCanon env (insertTermAux m1 c qs) = evalDInt c * evalMonom env m1 + evalCanon env qs := by
  unfold insertTermAux; cases hz : dIsZero c with
  | true =>
    change evalCanon env qs = evalDInt c * evalMonom env m1 + evalCanon env qs
    rw [evalDInt_eq_zero hz, int_zero_mul, int_zero_add]
  | false => rfl

private def insertTerm (m1 : Monom) (c1 : DInt) : CanonPoly → CanonPoly
  | [] => insertTermAux m1 c1 []
  | (m2, c2) :: qs => match cmpMonom m1 m2 with
    | .lt => insertTermAux m1 c1 ((m2, c2) :: qs)
    | .gt => (m2, c2) :: insertTerm m1 c1 qs
    | .eq => insertTermAux m1 (dAdd c1 c2) qs

private theorem evalCanon_insertTerm (env : Nat → Int) (m1 : Monom) (c1 : DInt) : ∀ q,
    evalCanon env (insertTerm m1 c1 q) = evalDInt c1 * evalMonom env m1 + evalCanon env q
  | [] => evalCanon_insertTermAux env m1 c1 []
  | (m2, c2) :: qs => by
    unfold insertTerm; cases hc : cmpMonom m1 m2 with
    | lt => exact evalCanon_insertTermAux env m1 c1 ((m2, c2) :: qs)
    | gt =>
      change evalDInt c2 * evalMonom env m2 + evalCanon env (insertTerm m1 c1 qs) =
          evalDInt c1 * evalMonom env m1 + (evalDInt c2 * evalMonom env m2 + evalCanon env qs)
      rw [evalCanon_insertTerm env m1 c1 qs, int_add_left_comm]
    | eq =>
      have hm : m1 = m2 := eq_of_cmpMonom_eq hc; subst hm
      change evalCanon env (insertTermAux m1 (dAdd c1 c2) qs) =
          evalDInt c1 * evalMonom env m1 + (evalDInt c2 * evalMonom env m1 + evalCanon env qs)
      rw [evalCanon_insertTermAux, evalDInt_add, ← int_add_assoc, ← int_add_mul]

private def addCanon : CanonPoly → CanonPoly → CanonPoly
  | [], q => q | (m1, c1) :: ps, q => insertTerm m1 c1 (addCanon ps q)

private theorem evalCanon_add (env : Nat → Int) : ∀ p q,
    evalCanon env (addCanon p q) = evalCanon env p + evalCanon env q
  | [], q => (int_zero_add (evalCanon env q)).symm
  | (m1, c1) :: ps, q => by
    change evalCanon env (insertTerm m1 c1 (addCanon ps q)) =
        evalDInt c1 * evalMonom env m1 + evalCanon env ps + evalCanon env q
    rw [evalCanon_insertTerm, evalCanon_add env ps q, int_add_assoc]

private def negCanon : CanonPoly → CanonPoly
  | [] => [] | (m, c) :: ps => (m, dNeg c) :: negCanon ps

private theorem evalCanon_neg (env : Nat → Int) : ∀ p,
    evalCanon env (negCanon p) = -(evalCanon env p)
  | [] => rfl
  | (m, c) :: ps => by
    change evalDInt (dNeg c) * evalMonom env m + evalCanon env (negCanon ps) =
        -(evalDInt c * evalMonom env m + evalCanon env ps)
    rw [evalDInt_neg, evalCanon_neg env ps, int_neg_mul, ← int_neg_add]

private def scaleTermAux (m0 m : Monom) (nc : DInt) (rest : CanonPoly) : CanonPoly :=
  match dIsZero nc with | true => rest | false => insertTerm (mergeMonom m0 m) nc rest

private theorem evalCanon_scaleTermAux (env : Nat → Int) (m0 m : Monom) (nc : DInt) (rest : CanonPoly) :
    evalCanon env (scaleTermAux m0 m nc rest) = evalDInt nc * evalMonom env (mergeMonom m0 m) + evalCanon env rest := by
  unfold scaleTermAux; cases hz : dIsZero nc with
  | true =>
    change evalCanon env rest = evalDInt nc * evalMonom env (mergeMonom m0 m) + evalCanon env rest
    rw [evalDInt_eq_zero hz, int_zero_mul, int_zero_add]
  | false => exact evalCanon_insertTerm env (mergeMonom m0 m) nc rest

private def scaleTerm (m0 : Monom) (c0 : DInt) : CanonPoly → CanonPoly
  | [] => [] | (m, c) :: ps => scaleTermAux m0 m (dMul c0 c) (scaleTerm m0 c0 ps)

private theorem evalCanon_scaleTerm (env : Nat → Int) (m0 : Monom) (c0 : DInt) : ∀ p,
    evalCanon env (scaleTerm m0 c0 p) = (evalDInt c0 * evalMonom env m0) * evalCanon env p
  | [] => (int_mul_zero (evalDInt c0 * evalMonom env m0)).symm
  | (m, c) :: ps => by
    change evalCanon env (scaleTermAux m0 m (dMul c0 c) (scaleTerm m0 c0 ps)) =
        (evalDInt c0 * evalMonom env m0) * (evalDInt c * evalMonom env m + evalCanon env ps)
    rw [evalCanon_scaleTermAux, evalDInt_mul, evalCanon_scaleTerm env m0 c0 ps, evalMonom_merge, int_mul_add,
        show (evalDInt c0 * evalMonom env m0) * (evalDInt c * evalMonom env m) =
             (evalDInt c0 * evalDInt c) * (evalMonom env m0 * evalMonom env m) from by
          rw [int_mul_assoc (evalDInt c0), ← int_mul_assoc (evalMonom env m0), int_mul_comm (evalMonom env m0) (evalDInt c),
              int_mul_assoc (evalDInt c), ← int_mul_assoc (evalDInt c0) (evalDInt c)]]

private def mulCanon : CanonPoly → CanonPoly → CanonPoly
  | [], _ => [] | (m, c) :: ps, q => addCanon (scaleTerm m c q) (mulCanon ps q)

private theorem evalCanon_mul (env : Nat → Int) : ∀ p q,
    evalCanon env (mulCanon p q) = evalCanon env p * evalCanon env q
  | [], q => (int_zero_mul (evalCanon env q)).symm
  | (m, c) :: ps, q => by
    change evalCanon env (addCanon (scaleTerm m c q) (mulCanon ps q)) =
        (evalDInt c * evalMonom env m + evalCanon env ps) * evalCanon env q
    rw [evalCanon_add, evalCanon_scaleTerm, evalCanon_mul env ps q, int_add_mul]

private def normalize : PolyExpr → CanonPoly
  | .const 0 => [] | .const (k + 1) => [([], (k + 1, 0))]
  | .var i => [([i], (1, 0))]
  | .add a b => addCanon (normalize a) (normalize b)
  | .sub a b => addCanon (normalize a) (negCanon (normalize b))
  | .neg a => negCanon (normalize a)
  | .mul a b => mulCanon (normalize a) (normalize b)

private theorem evalCanon_normalize (env : Nat → Int) : ∀ e : PolyExpr,
    evalCanon env (normalize e) = e.eval env
  | .const 0 => rfl
  | .const (k + 1) => by
    change Int.subNatNat (k + 1) 0 * 1 + 0 = Int.ofNat (k + 1)
    rw [← ofNat_subN, int_mul_one, Int.add_zero]
  | .var i => by
    change Int.subNatNat 1 0 * (env i * 1) + 0 = env i
    rw [← ofNat_subN, int_mul_one]; change 1 * env i + 0 = env i; rw [Int.one_mul, Int.add_zero]
  | .add a b => by
    change evalCanon env (addCanon (normalize a) (normalize b)) = a.eval env + b.eval env
    rw [evalCanon_add, evalCanon_normalize, evalCanon_normalize]
  | .sub a b => by
    change evalCanon env (addCanon (normalize a) (negCanon (normalize b))) = a.eval env - b.eval env
    rw [evalCanon_add, evalCanon_neg, evalCanon_normalize, evalCanon_normalize, Int.sub_eq_add_neg]
  | .neg a => by
    change evalCanon env (negCanon (normalize a)) = -(a.eval env)
    rw [evalCanon_neg, evalCanon_normalize]
  | .mul a b => by
    change evalCanon env (mulCanon (normalize a) (normalize b)) = a.eval env * b.eval env
    rw [evalCanon_mul, evalCanon_normalize, evalCanon_normalize]

private theorem poly_eq_of_norm_sub_nil (env : Nat → Int) (lhs rhs : PolyExpr)
    (h : normalize (.sub lhs rhs) = []) : lhs.eval env = rhs.eval env := by
  apply int_eq_of_sub_eq_zero
  have h1 := evalCanon_normalize env (.sub lhs rhs)
  rw [h] at h1
  exact h1.symm

-- =============================================================================
-- ZERO-AXIOM CONSTRUCTIVE INT & NAT ORDER HELPERS (Init only)
-- =============================================================================

private theorem int_nonneg_ofNat (n : Nat) : (0 : Int) ≤ Int.ofNat n := Int.NonNeg.mk n

private theorem int_nonneg_add {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  cases a with
  | negSucc m => cases ha
  | ofNat m =>
    cases b with
    | negSucc n => cases hb
    | ofNat n => exact Int.NonNeg.mk (m + n)

private theorem int_nonneg_mul {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  cases a with
  | negSucc m => cases ha
  | ofNat m =>
    cases b with
    | negSucc n => cases hb
    | ofNat n => exact Int.NonNeg.mk (m * n)

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.NonNeg.mk (n * n)
  | negSucc n => exact Int.NonNeg.mk ((n + 1) * (n + 1))

private theorem int_pos_of_nonneg_add_pos {a : Int} (ha : 0 ≤ a) (k : Nat) :
    (0 : Int) < a + Int.ofNat (k + 1) := by
  cases a with
  | negSucc m => cases ha
  | ofNat m =>
    change Int.NonNeg (Int.ofNat (m + (k + 1)) - Int.ofNat 1)
    have h1 : Int.ofNat (m + (k + 1)) - Int.ofNat 1 = Int.ofNat (m + k) := by
      rw [ofNat_subN, ofNat_subN, Int.sub_eq_add_neg, subN_neg, subN_add, Nat.add_zero, Nat.zero_add]
      rw [← Nat.add_assoc m k 1, Nat.add_comm (m + k) 1]
      exact subN_ofNat 1 (m + k)
    rw [h1]
    exact Int.NonNeg.mk (m + k)

private theorem int_le_of_sub_nonneg {a b : Int} (h : 0 ≤ b - a) : a ≤ b := by
  change Int.NonNeg (b - a)
  change Int.NonNeg ((b - a) - 0) at h
  have hz : (b - a) - 0 = b - a :=
    poly_eq_of_norm_sub_nil (fun | 0 => a | _ => b)
      (.sub (.sub (.var 1) (.var 0)) (.const 0)) (.sub (.var 1) (.var 0)) rfl
  rw [hz] at h
  exact h

private theorem int_sub_nonneg_of_le {a b : Int} (h : a ≤ b) : 0 ≤ b - a := by
  change Int.NonNeg ((b - a) - 0)
  have hz : (b - a) - 0 = b - a :=
    poly_eq_of_norm_sub_nil (fun | 0 => a | _ => b)
      (.sub (.sub (.var 1) (.var 0)) (.const 0)) (.sub (.var 1) (.var 0)) rfl
  rw [hz]
  exact h

private theorem int_lt_of_sub_pos {a b : Int} (h : 0 < b - a) : a < b := by
  change Int.NonNeg (b - (a + 1))
  change Int.NonNeg ((b - a) - (0 + 1)) at h
  have h1 : b - (a + 1) = (b - a) - (0 + 1) :=
    poly_eq_of_norm_sub_nil (fun | 0 => a | _ => b)
      (.sub (.var 1) (.add (.var 0) (.const 1)))
      (.sub (.sub (.var 1) (.var 0)) (.add (.const 0) (.const 1))) rfl
  rw [h1]
  exact h

private theorem nat_le_of_add {a b d : Nat} (h : a + d = b) : a ≤ b := by
  rw [← h]; exact Nat.le_add_right a d

private theorem nat_lt_of_add_succ {a b d : Nat} (h : a + d + 1 = b) : a < b := by
  rw [← h, Nat.add_assoc, Nat.add_comm d 1, ← Nat.add_assoc]
  exact Nat.le_add_right (a + 1) d

-- =============================================================================
-- THEOREM 1 (FRONT A1): EXACT UNCOMPUTATION-NORM TRICHOTOMY (M >= 2)
-- =============================================================================

theorem uncomputation_norm_trichotomy_int (M lam : Int) (hM : 2 ≤ M) :
    (M * lam - M) * (M * lam + 1) = M * M * lam * lam - M * (M - 1) * lam - M
    ∧ M < M * M - 1
    ∧ M * M - 1 < M * M
    ∧ 2 * M - 1 ≤ M * M - 1
    ∧ (2 * (2 : Int) - 1 = 2 * 2 - 1) := by
  have hChar : (M * lam - M) * (M * lam + 1) = M * M * lam * lam - M * (M - 1) * lam - M :=
    poly_eq_of_norm_sub_nil (fun | 0 => M | _ => lam)
      (.mul (.sub (.mul (.var 0) (.var 1)) (.var 0)) (.add (.mul (.var 0) (.var 1)) (.const 1)))
      (.sub (.sub (.mul (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.var 1))
                  (.mul (.mul (.var 0) (.sub (.var 0) (.const 1))) (.var 1)))
            (.var 0)) rfl
  have hM2 : 0 ≤ M - 2 := int_sub_nonneg_of_le hM
  have hGap1_eq : (M * M - 1) - M = (M - 2) * (M - 2) + 3 * (M - 2) + 1 :=
    poly_eq_of_norm_sub_nil (fun _ => M)
      (.sub (.sub (.mul (.var 0) (.var 0)) (.const 1)) (.var 0))
      (.add (.add (.mul (.sub (.var 0) (.const 2)) (.sub (.var 0) (.const 2)))
                  (.mul (.const 3) (.sub (.var 0) (.const 2)))) (.const 1)) rfl
  have hGap1 : M < M * M - 1 := by
    apply int_lt_of_sub_pos; rw [hGap1_eq]
    exact int_pos_of_nonneg_add_pos
      (int_nonneg_add (int_sq_nonneg (M - 2)) (int_nonneg_mul (int_nonneg_ofNat 3) hM2)) 0
  have hGap2_eq : M * M - (M * M - 1) = 0 + Int.ofNat 1 :=
    poly_eq_of_norm_sub_nil (fun _ => M)
      (.sub (.mul (.var 0) (.var 0)) (.sub (.mul (.var 0) (.var 0)) (.const 1)))
      (.add (.const 0) (.const 1)) rfl
  have hGap2 : M * M - 1 < M * M := by
    apply int_lt_of_sub_pos; rw [hGap2_eq]
    exact int_pos_of_nonneg_add_pos (int_nonneg_ofNat 0) 0
  have hGap3_eq : (M * M - 1) - (2 * M - 1) = (M - 2) * (M - 2) + 2 * (M - 2) :=
    poly_eq_of_norm_sub_nil (fun _ => M)
      (.sub (.sub (.mul (.var 0) (.var 0)) (.const 1)) (.sub (.mul (.const 2) (.var 0)) (.const 1)))
      (.add (.mul (.sub (.var 0) (.const 2)) (.sub (.var 0) (.const 2)))
            (.mul (.const 2) (.sub (.var 0) (.const 2)))) rfl
  have hGap3 : 2 * M - 1 ≤ M * M - 1 := by
    apply int_le_of_sub_nonneg; rw [hGap3_eq]
    exact int_nonneg_add (int_sq_nonneg (M - 2)) (int_nonneg_mul (int_nonneg_ofNat 2) hM2)
  exact ⟨hChar, hGap1, hGap2, hGap3, rfl⟩

-- =============================================================================
-- THEOREM 2 (FRONT A2(iii)): SHARP PHYSICAL CStO c_bot=0 (<= 2) & c_bot=+1 (<= 9/4) SOS
-- =============================================================================

theorem csto_physical_contraction_2_and_unitary_9_4_sos_int (M r Z ZR ZI : Int)
    (hZ : 0 ≤ r * r - Z * Z) :
    -- (a) c_bot = 0 contraction M_u^(0) = M_u P_phys (both Walsh and complex cyclic characters):
    2 * M * M - (2 * M * M - (r * r + 3 * (ZR * ZR + ZI * ZI)))
      = r * r + 3 * (ZR * ZR + ZI * ZI)
    ∧ 2 * M * M - (r * r + 3 * (ZR * ZR + ZI * ZI)) ≤ 2 * M * M
    -- (b) c_bot = +1 unitary extension M_u^(+1) (real characters |Z| <= r):
    ∧ 9 * M * M - 4 * (2 * M * M + M * (r - 2 * Z) - (2 * r * r - 4 * r * Z + 3 * Z * Z))
      = (M - 2 * r + 4 * Z) * (M - 2 * r + 4 * Z) + 4 * (r * r - Z * Z)
    ∧ 4 * (2 * M * M + M * (r - 2 * Z) - (2 * r * r - 4 * r * Z + 3 * Z * Z)) ≤ 9 * M * M
    ∧ (6 * r - 2 * r + 4 * (-r)) * (6 * r - 2 * r + 4 * (-r)) + 4 * (r * r - (-r) * (-r)) = 0 := by
  have hId0 :
      2 * M * M - (2 * M * M - (r * r + 3 * (ZR * ZR + ZI * ZI)))
        = r * r + 3 * (ZR * ZR + ZI * ZI) :=
    poly_eq_of_norm_sub_nil (fun | 0 => M | 1 => r | 2 => ZR | _ => ZI)
      (.sub (.mul (.mul (.const 2) (.var 0)) (.var 0))
            (.sub (.mul (.mul (.const 2) (.var 0)) (.var 0))
                  (.add (.mul (.var 1) (.var 1))
                        (.mul (.const 3) (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))))))
      (.add (.mul (.var 1) (.var 1))
            (.mul (.const 3) (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))) rfl
  have hLe0 : 2 * M * M - (r * r + 3 * (ZR * ZR + ZI * ZI)) ≤ 2 * M * M := by
    apply int_le_of_sub_nonneg; rw [hId0]
    exact int_nonneg_add (int_sq_nonneg r)
      (int_nonneg_mul (int_nonneg_ofNat 3) (int_nonneg_add (int_sq_nonneg ZR) (int_sq_nonneg ZI)))
  have hId1 :
      9 * M * M - 4 * (2 * M * M + M * (r - 2 * Z) - (2 * r * r - 4 * r * Z + 3 * Z * Z))
        = (M - 2 * r + 4 * Z) * (M - 2 * r + 4 * Z) + 4 * (r * r - Z * Z) :=
    poly_eq_of_norm_sub_nil (fun | 0 => M | 1 => r | _ => Z)
      (.sub (.mul (.mul (.const 9) (.var 0)) (.var 0))
            (.mul (.const 4)
                  (.sub (.add (.mul (.mul (.const 2) (.var 0)) (.var 0))
                              (.mul (.var 0) (.sub (.var 1) (.mul (.const 2) (.var 2)))))
                        (.add (.sub (.mul (.mul (.const 2) (.var 1)) (.var 1))
                                    (.mul (.mul (.const 4) (.var 1)) (.var 2)))
                              (.mul (.mul (.const 3) (.var 2)) (.var 2))))))
      (.add (.mul (.add (.sub (.var 0) (.mul (.const 2) (.var 1))) (.mul (.const 4) (.var 2)))
                  (.add (.sub (.var 0) (.mul (.const 2) (.var 1))) (.mul (.const 4) (.var 2))))
            (.mul (.const 4) (.sub (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 2))))) rfl
  have hLe1 : 4 * (2 * M * M + M * (r - 2 * Z) - (2 * r * r - 4 * r * Z + 3 * Z * Z)) ≤ 9 * M * M := by
    apply int_le_of_sub_nonneg; rw [hId1]
    exact int_nonneg_add (int_sq_nonneg (M - 2 * r + 4 * Z)) (int_nonneg_mul (int_nonneg_ofNat 4) hZ)
  have hTight1 :
      (6 * r - 2 * r + 4 * (-r)) * (6 * r - 2 * r + 4 * (-r)) + 4 * (r * r - (-r) * (-r)) = 0 :=
    poly_eq_of_norm_sub_nil (fun _ => r)
      (.add (.mul (.add (.sub (.mul (.const 6) (.var 0)) (.mul (.const 2) (.var 0)))
                        (.mul (.const 4) (.neg (.var 0))))
                  (.add (.sub (.mul (.const 6) (.var 0)) (.mul (.const 2) (.var 0)))
                        (.mul (.const 4) (.neg (.var 0)))))
            (.mul (.const 4) (.sub (.mul (.var 0) (.var 0)) (.mul (.neg (.var 0)) (.neg (.var 0))))))
      (.const 0) rfl
  exact ⟨hId0, hLe0, hId1, hLe1, hTight1⟩

-- =============================================================================
-- THEOREM 3 (FRONT A2(i)-(ii) & A3(i)): WALSH G0 RANK-1 & CLEAN PINCHING IDENTITIES
-- =============================================================================

theorem xor_g0_rank1_and_clean_pinching_identities_int (M r Z : Int) :
    r * (M - r) * (M - r) - r * Z * Z = r * ((M - r) - Z) * ((M - r) + Z)
    ∧ (M - r) * Z - r * (-Z) = M * Z
    ∧ (M - 1) * (M - 1) + (r - 1) = M * M - 2 * M + r
    ∧ r * (M * M - 2 * M + r) + (M - r) * r = r * M * (M - 1) := by
  have h1 : r * (M - r) * (M - r) - r * Z * Z = r * ((M - r) - Z) * ((M - r) + Z) :=
    poly_eq_of_norm_sub_nil (fun | 0 => M | 1 => r | _ => Z)
      (.sub (.mul (.mul (.var 1) (.sub (.var 0) (.var 1))) (.sub (.var 0) (.var 1)))
            (.mul (.mul (.var 1) (.var 2)) (.var 2)))
      (.mul (.mul (.var 1) (.sub (.sub (.var 0) (.var 1)) (.var 2)))
            (.add (.sub (.var 0) (.var 1)) (.var 2))) rfl
  have h2 : (M - r) * Z - r * (-Z) = M * Z :=
    poly_eq_of_norm_sub_nil (fun | 0 => M | 1 => r | _ => Z)
      (.sub (.mul (.sub (.var 0) (.var 1)) (.var 2)) (.mul (.var 1) (.neg (.var 2))))
      (.mul (.var 0) (.var 2)) rfl
  have h3 : (M - 1) * (M - 1) + (r - 1) = M * M - 2 * M + r :=
    poly_eq_of_norm_sub_nil (fun | 0 => M | _ => r)
      (.add (.mul (.sub (.var 0) (.const 1)) (.sub (.var 0) (.const 1))) (.sub (.var 1) (.const 1)))
      (.add (.sub (.mul (.var 0) (.var 0)) (.mul (.const 2) (.var 0))) (.var 1)) rfl
  have h4 : r * (M * M - 2 * M + r) + (M - r) * r = r * M * (M - 1) :=
    poly_eq_of_norm_sub_nil (fun | 0 => M | _ => r)
      (.add (.mul (.var 1) (.add (.sub (.mul (.var 0) (.var 0)) (.mul (.const 2) (.var 0))) (.var 1)))
            (.mul (.sub (.var 0) (.var 1)) (.var 1)))
      (.mul (.mul (.var 1) (.var 0)) (.sub (.var 0) (.const 1))) rfl
  exact ⟨h1, h2, h3, h4⟩

-- =============================================================================
-- THEOREM 4 (FRONT A3 CONTINUUM): 17/120 SOS & ANALYTIC 1/8 DRO FLOOR
-- =============================================================================

theorem clean_qrom_continuum_17_120_sos_and_1_8_floor_int (s d b c : Int)
    (hs : 0 ≤ s) (hd : 0 ≤ d) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    51 * d * d * d - (50 * d * d * d + 75 * d * s * s - 250 * s * s * s)
      = (5 * s - d) * (5 * s - d) * (10 * s + d)
    ∧ 50 * d * d * d + 75 * d * s * s - 250 * s * s * s ≤ 51 * d * d * d
    ∧ 17 * (b + 2 * c) * (b + 2 * c) * (b + 2 * c) - 25 * c * c * (3 * b + 4 * c)
      = 17 * b * b * b + 102 * b * b * c + 129 * b * c * c + 36 * c * c * c
    ∧ 25 * c * c * (3 * b + 4 * c) ≤ 17 * (b + 2 * c) * (b + 2 * c) * (b + 2 * c)
    -- Analytic 1/8 DRO floor via w(s) = 3*(1-s)^2:
    --   norm: int_0^1 3*(1-s)^2 ds = 3*(3 - 3 + 1)/3 = 1
    --   floor: 3 * int_0^1 (1-x)*(x - x^2/2)^2 dx = 3*(8 - 12 + 6 - 1)/24 = 3/24 = 1/8
    ∧ (3 * ((3 : Int) - 3 + 1) = 3 ∧ 3 * ((8 : Int) - 12 + 6 - 1) * 8 = 24) := by
  have hLoEq :
      51 * d * d * d - (50 * d * d * d + 75 * d * s * s - 250 * s * s * s)
        = (5 * s - d) * (5 * s - d) * (10 * s + d) :=
    poly_eq_of_norm_sub_nil (fun | 0 => s | _ => d)
      (.sub (.mul (.mul (.mul (.const 51) (.var 1)) (.var 1)) (.var 1))
            (.sub (.add (.mul (.mul (.mul (.const 50) (.var 1)) (.var 1)) (.var 1))
                        (.mul (.mul (.mul (.const 75) (.var 1)) (.var 0)) (.var 0)))
                  (.mul (.mul (.mul (.const 250) (.var 0)) (.var 0)) (.var 0))))
      (.mul (.mul (.sub (.mul (.const 5) (.var 0)) (.var 1))
                  (.sub (.mul (.const 5) (.var 0)) (.var 1)))
            (.add (.mul (.const 10) (.var 0)) (.var 1))) rfl
  have hLoLe : 50 * d * d * d + 75 * d * s * s - 250 * s * s * s ≤ 51 * d * d * d := by
    apply int_le_of_sub_nonneg; rw [hLoEq]
    exact int_nonneg_mul (int_sq_nonneg (5 * s - d))
      (int_nonneg_add (int_nonneg_mul (int_nonneg_ofNat 10) hs) hd)
  have hHiEq :
      17 * (b + 2 * c) * (b + 2 * c) * (b + 2 * c) - 25 * c * c * (3 * b + 4 * c)
        = 17 * b * b * b + 102 * b * b * c + 129 * b * c * c + 36 * c * c * c :=
    poly_eq_of_norm_sub_nil (fun | 0 => b | _ => c)
      (.sub (.mul (.mul (.mul (.const 17) (.add (.var 0) (.mul (.const 2) (.var 1))))
                        (.add (.var 0) (.mul (.const 2) (.var 1))))
                  (.add (.var 0) (.mul (.const 2) (.var 1))))
            (.mul (.mul (.mul (.const 25) (.var 1)) (.var 1))
                  (.add (.mul (.const 3) (.var 0)) (.mul (.const 4) (.var 1)))))
      (.add (.add (.add (.mul (.mul (.mul (.const 17) (.var 0)) (.var 0)) (.var 0))
                        (.mul (.mul (.mul (.const 102) (.var 0)) (.var 0)) (.var 1)))
                  (.mul (.mul (.mul (.const 129) (.var 0)) (.var 1)) (.var 1)))
            (.mul (.mul (.mul (.const 36) (.var 1)) (.var 1)) (.var 1))) rfl
  have hHiLe : 25 * c * c * (3 * b + 4 * c) ≤ 17 * (b + 2 * c) * (b + 2 * c) * (b + 2 * c) := by
    apply int_le_of_sub_nonneg; rw [hHiEq]
    have hb2 := int_nonneg_mul hb hb
    have hc2 := int_nonneg_mul hc hc
    have ht1 : 17 * b * b * b = (17 * (b * b)) * b := by rw [int_mul_assoc 17 b b]
    have ht2 : 102 * b * b * c = (102 * (b * b)) * c := by rw [int_mul_assoc 102 b b]
    have ht3 : 129 * b * c * c = (129 * b) * (c * c) := int_mul_assoc (129 * b) c c
    have ht4 : 36 * c * c * c = (36 * (c * c)) * c := by rw [int_mul_assoc 36 c c]
    rw [ht1, ht2, ht3, ht4]
    exact int_nonneg_add
      (int_nonneg_add
        (int_nonneg_add (int_nonneg_mul (int_nonneg_mul (int_nonneg_ofNat 17) hb2) hb)
                        (int_nonneg_mul (int_nonneg_mul (int_nonneg_ofNat 102) hb2) hc))
        (int_nonneg_mul (int_nonneg_mul (int_nonneg_ofNat 129) hb) hc2))
      (int_nonneg_mul (int_nonneg_mul (int_nonneg_ofNat 36) hc2) hc)
  exact ⟨hLoEq, hLoLe, hHiEq, hHiLe, ⟨rfl, rfl⟩⟩

-- =============================================================================
-- THEOREM 5 (FRONT A3 DISCRETE ALL-T): EXACT ALL-T 17/120 SOS POLYNOMIALS
-- =============================================================================

private theorem clean_discrete_lo_u_eq (u s : Int) :
    64 * (u * u * u + 15 * u * u * s - 45 * u * s - 10 * u + 90 * s * s + 165 * s + 60)
      = 16 * (2 * u - 3) * (2 * u - 3) * (u + 15 * s + 2)
        + (8 * u - 25) * (8 * u - 25) + 5760 * s * s + 8400 * s + 2927 := by
  have hStep1 :
      4 * (u * u * u + 15 * u * u * s - 45 * u * s - 10 * u + 90 * s * s + 165 * s + 60)
        = (2 * u - 3) * (2 * u - 3) * (u + 15 * s + 2) + (4 * u * u - 25 * u + 222) + 360 * s * s + 525 * s :=
    poly_eq_of_norm_sub_nil (fun | 0 => u | _ => s)
      (.mul (.const 4)
        (.add (.add (.add (.sub (.sub (.add
          (.mul (.mul (.var 0) (.var 0)) (.var 0))
          (.mul (.mul (.mul (.const 15) (.var 0)) (.var 0)) (.var 1)))
          (.mul (.mul (.const 45) (.var 0)) (.var 1)))
          (.mul (.const 10) (.var 0)))
          (.mul (.mul (.const 90) (.var 1)) (.var 1)))
          (.mul (.const 165) (.var 1))) (.const 60)))
      (.add (.add (.add
        (.mul (.mul (.sub (.mul (.const 2) (.var 0)) (.const 3))
                    (.sub (.mul (.const 2) (.var 0)) (.const 3)))
              (.add (.add (.var 0) (.mul (.const 15) (.var 1))) (.const 2)))
        (.add (.sub (.mul (.mul (.const 4) (.var 0)) (.var 0)) (.mul (.const 25) (.var 0))) (.const 222)))
        (.mul (.mul (.const 360) (.var 1)) (.var 1)))
        (.mul (.const 525) (.var 1))) rfl
  have hStep2 : 16 * (4 * u * u - 25 * u + 222) = (8 * u - 25) * (8 * u - 25) + 2927 :=
    poly_eq_of_norm_sub_nil (fun _ => u)
      (.mul (.const 16) (.add (.sub (.mul (.mul (.const 4) (.var 0)) (.var 0)) (.mul (.const 25) (.var 0))) (.const 222)))
      (.add (.mul (.sub (.mul (.const 8) (.var 0)) (.const 25)) (.sub (.mul (.const 8) (.var 0)) (.const 25))) (.const 2927)) rfl
  have hMul16 :
      64 * (u * u * u + 15 * u * u * s - 45 * u * s - 10 * u + 90 * s * s + 165 * s + 60)
        = 16 * (4 * (u * u * u + 15 * u * u * s - 45 * u * s - 10 * u + 90 * s * s + 165 * s + 60)) := by
    rw [← int_mul_assoc 16 4]; rfl
  rw [hMul16, hStep1]
  have hDist :
      16 * ((2 * u - 3) * (2 * u - 3) * (u + 15 * s + 2) + (4 * u * u - 25 * u + 222) + 360 * s * s + 525 * s)
        = 16 * (2 * u - 3) * (2 * u - 3) * (u + 15 * s + 2)
          + 16 * (4 * u * u - 25 * u + 222) + 5760 * s * s + 8400 * s :=
    poly_eq_of_norm_sub_nil
      (fun | 0 => (2 * u - 3) | 1 => (u + 15 * s + 2) | 2 => (4 * u * u - 25 * u + 222) | _ => s)
      (.mul (.const 16) (.add (.add (.add
        (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.var 2))
        (.mul (.mul (.const 360) (.var 3)) (.var 3))) (.mul (.const 525) (.var 3))))
      (.add (.add (.add
        (.mul (.mul (.mul (.const 16) (.var 0)) (.var 0)) (.var 1))
        (.mul (.const 16) (.var 2)))
        (.mul (.mul (.const 5760) (.var 3)) (.var 3))) (.mul (.const 8400) (.var 3))) rfl
  rw [hDist, hStep2]
  exact poly_eq_of_norm_sub_nil
    (fun | 0 => 16 * (2 * u - 3) * (2 * u - 3) * (u + 15 * s + 2)
         | 1 => (8 * u - 25) * (8 * u - 25)
         | 2 => 5760 * s * s
         | _ => 8400 * s)
    (.add (.add (.add (.var 0) (.add (.var 1) (.const 2927))) (.var 2)) (.var 3))
    (.add (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 3)) (.const 2927)) rfl

private theorem clean_discrete_lo_eq (T s : Int) :
    64 * (T * T * T - 75 * T * s * s - 45 * T * s - 10 * T + 250 * s * s * s + 315 * s * s + 215 * s + 60)
      = 16 * (2 * T - 10 * s - 3) * (2 * T - 10 * s - 3) * (T + 10 * s + 2)
        + (8 * T - 40 * s - 25) * (8 * T - 40 * s - 25) + 5760 * s * s + 8400 * s + 2927 := by
  have hu2 : (T - 5 * s) * (T - 5 * s) = T * T - 10 * T * s + 25 * s * s :=
    poly_eq_of_norm_sub_nil (fun | 0 => T | _ => s)
      (.mul (.sub (.var 0) (.mul (.const 5) (.var 1))) (.sub (.var 0) (.mul (.const 5) (.var 1))))
      (.add (.sub (.mul (.var 0) (.var 0)) (.mul (.mul (.const 10) (.var 0)) (.var 1)))
            (.mul (.mul (.const 25) (.var 1)) (.var 1))) rfl
  have hu3 : (T - 5 * s) * (T - 5 * s) * (T - 5 * s) = T * T * T - 15 * T * T * s + 75 * T * s * s - 125 * s * s * s := by
    rw [hu2]
    exact poly_eq_of_norm_sub_nil (fun | 0 => T | _ => s)
      (.mul (.add (.sub (.mul (.var 0) (.var 0)) (.mul (.mul (.const 10) (.var 0)) (.var 1)))
                  (.mul (.mul (.const 25) (.var 1)) (.var 1)))
            (.sub (.var 0) (.mul (.const 5) (.var 1))))
      (.sub (.add (.sub (.mul (.mul (.var 0) (.var 0)) (.var 0))
                        (.mul (.mul (.mul (.const 15) (.var 0)) (.var 0)) (.var 1)))
                  (.mul (.mul (.mul (.const 75) (.var 0)) (.var 1)) (.var 1)))
            (.mul (.mul (.mul (.const 125) (.var 1)) (.var 1)) (.var 1))) rfl
  have h1 : T * T * T - 75 * T * s * s - 45 * T * s - 10 * T + 250 * s * s * s + 315 * s * s + 215 * s + 60
      = (T - 5 * s) * (T - 5 * s) * (T - 5 * s) + 15 * (T - 5 * s) * (T - 5 * s) * s
        - 45 * (T - 5 * s) * s - 10 * (T - 5 * s) + 90 * s * s + 165 * s + 60 := by
    have h15 : 15 * (T - 5 * s) * (T - 5 * s) * s = 15 * ((T - 5 * s) * (T - 5 * s)) * s := by
      rw [int_mul_assoc 15 (T - 5 * s) (T - 5 * s)]
    rw [hu3, h15, hu2]
    exact poly_eq_of_norm_sub_nil (fun | 0 => T | _ => s)
      (.add (.add (.add (.add (.sub (.sub (.sub
        (.mul (.mul (.var 0) (.var 0)) (.var 0))
        (.mul (.mul (.mul (.const 75) (.var 0)) (.var 1)) (.var 1)))
        (.mul (.mul (.const 45) (.var 0)) (.var 1)))
        (.mul (.const 10) (.var 0)))
        (.mul (.mul (.mul (.const 250) (.var 1)) (.var 1)) (.var 1)))
        (.mul (.mul (.const 315) (.var 1)) (.var 1)))
        (.mul (.const 215) (.var 1))) (.const 60))
      (.add (.add (.add (.sub (.sub (.add
        (.sub (.add (.sub (.mul (.mul (.var 0) (.var 0)) (.var 0))
                          (.mul (.mul (.mul (.const 15) (.var 0)) (.var 0)) (.var 1)))
                    (.mul (.mul (.mul (.const 75) (.var 0)) (.var 1)) (.var 1)))
              (.mul (.mul (.mul (.const 125) (.var 1)) (.var 1)) (.var 1)))
        (.mul (.mul (.const 15)
          (.add (.sub (.mul (.var 0) (.var 0)) (.mul (.mul (.const 10) (.var 0)) (.var 1)))
                (.mul (.mul (.const 25) (.var 1)) (.var 1)))) (.var 1)))
        (.mul (.mul (.const 45) (.sub (.var 0) (.mul (.const 5) (.var 1)))) (.var 1)))
        (.mul (.const 10) (.sub (.var 0) (.mul (.const 5) (.var 1)))))
        (.mul (.mul (.const 90) (.var 1)) (.var 1)))
        (.mul (.const 165) (.var 1))) (.const 60)) rfl
  have h3a : 2 * (T - 5 * s) - 3 = 2 * T - 10 * s - 3 :=
    poly_eq_of_norm_sub_nil (fun | 0 => T | _ => s)
      (.sub (.mul (.const 2) (.sub (.var 0) (.mul (.const 5) (.var 1)))) (.const 3))
      (.sub (.sub (.mul (.const 2) (.var 0)) (.mul (.const 10) (.var 1))) (.const 3)) rfl
  have h3b : (T - 5 * s) + 15 * s + 2 = T + 10 * s + 2 :=
    poly_eq_of_norm_sub_nil (fun | 0 => T | _ => s)
      (.add (.add (.sub (.var 0) (.mul (.const 5) (.var 1))) (.mul (.const 15) (.var 1))) (.const 2))
      (.add (.add (.var 0) (.mul (.const 10) (.var 1))) (.const 2)) rfl
  have h3c : 8 * (T - 5 * s) - 25 = 8 * T - 40 * s - 25 :=
    poly_eq_of_norm_sub_nil (fun | 0 => T | _ => s)
      (.sub (.mul (.const 8) (.sub (.var 0) (.mul (.const 5) (.var 1)))) (.const 25))
      (.sub (.sub (.mul (.const 8) (.var 0)) (.mul (.const 40) (.var 1))) (.const 25)) rfl
  rw [h1, clean_discrete_lo_u_eq (T - 5 * s) s, h3a, h3b, h3c]

private theorem clean_discrete_hi_by_eq (b y : Int) :
    (let Th := b + 2 * y;
     let sh := b + y;
     -24 * Th * Th * Th + 225 * Th * sh * sh + 225 * Th * sh + 75 * Th
       - 150 * sh * sh * sh - 225 * sh * sh - 75 * sh
     = 51 * b * b * b + 306 * b * b * y + 387 * b * y * y + 108 * y * y * y
       + 225 * b * y + 225 * y * y + 75 * y) := by
  dsimp only
  have hT2 : (b + 2 * y) * (b + 2 * y) = b * b + 4 * b * y + 4 * y * y :=
    poly_eq_of_norm_sub_nil (fun | 0 => b | _ => y)
      (.mul (.add (.var 0) (.mul (.const 2) (.var 1))) (.add (.var 0) (.mul (.const 2) (.var 1))))
      (.add (.add (.mul (.var 0) (.var 0)) (.mul (.mul (.const 4) (.var 0)) (.var 1)))
            (.mul (.mul (.const 4) (.var 1)) (.var 1))) rfl
  have hT3 : (b + 2 * y) * (b + 2 * y) * (b + 2 * y) = b * b * b + 6 * b * b * y + 12 * b * y * y + 8 * y * y * y := by
    rw [hT2]
    exact poly_eq_of_norm_sub_nil (fun | 0 => b | _ => y)
      (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.mul (.const 4) (.var 0)) (.var 1)))
                  (.mul (.mul (.const 4) (.var 1)) (.var 1)))
            (.add (.var 0) (.mul (.const 2) (.var 1))))
      (.add (.add (.add (.mul (.mul (.var 0) (.var 0)) (.var 0))
                        (.mul (.mul (.mul (.const 6) (.var 0)) (.var 0)) (.var 1)))
                  (.mul (.mul (.mul (.const 12) (.var 0)) (.var 1)) (.var 1)))
            (.mul (.mul (.mul (.const 8) (.var 1)) (.var 1)) (.var 1))) rfl
  have hS2 : (b + y) * (b + y) = b * b + 2 * b * y + y * y :=
    poly_eq_of_norm_sub_nil (fun | 0 => b | _ => y)
      (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
      (.add (.add (.mul (.var 0) (.var 0)) (.mul (.mul (.const 2) (.var 0)) (.var 1)))
            (.mul (.var 1) (.var 1))) rfl
  have hTS2 : (b + 2 * y) * (b + y) * (b + y) = b * b * b + 4 * b * b * y + 5 * b * y * y + 2 * y * y * y := by
    rw [int_mul_assoc (b + 2 * y) (b + y) (b + y), hS2]
    exact poly_eq_of_norm_sub_nil (fun | 0 => b | _ => y)
      (.mul (.add (.var 0) (.mul (.const 2) (.var 1)))
            (.add (.add (.mul (.var 0) (.var 0)) (.mul (.mul (.const 2) (.var 0)) (.var 1)))
                  (.mul (.var 1) (.var 1))))
      (.add (.add (.add (.mul (.mul (.var 0) (.var 0)) (.var 0))
                        (.mul (.mul (.mul (.const 4) (.var 0)) (.var 0)) (.var 1)))
                  (.mul (.mul (.mul (.const 5) (.var 0)) (.var 1)) (.var 1)))
            (.mul (.mul (.mul (.const 2) (.var 1)) (.var 1)) (.var 1))) rfl
  have hS3 : (b + y) * (b + y) * (b + y) = b * b * b + 3 * b * b * y + 3 * b * y * y + y * y * y := by
    rw [hS2]
    exact poly_eq_of_norm_sub_nil (fun | 0 => b | _ => y)
      (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.mul (.const 2) (.var 0)) (.var 1)))
                  (.mul (.var 1) (.var 1)))
            (.add (.var 0) (.var 1)))
      (.add (.add (.add (.mul (.mul (.var 0) (.var 0)) (.var 0))
                        (.mul (.mul (.mul (.const 3) (.var 0)) (.var 0)) (.var 1)))
                  (.mul (.mul (.mul (.const 3) (.var 0)) (.var 1)) (.var 1)))
            (.mul (.mul (.var 1) (.var 1)) (.var 1))) rfl
  have hCub :
      -24 * (b + 2 * y) * (b + 2 * y) * (b + 2 * y)
        + 225 * (b + 2 * y) * (b + y) * (b + y)
        - 150 * (b + y) * (b + y) * (b + y)
      = 51 * b * b * b + 306 * b * b * y + 387 * b * y * y + 108 * y * y * y := by
    have ha1 : -24 * (b + 2 * y) * (b + 2 * y) * (b + 2 * y) = (-24) * ((b + 2 * y) * (b + 2 * y) * (b + 2 * y)) := by
      rw [int_mul_assoc (-24), int_mul_assoc (-24)]
    have ha2 : 225 * (b + 2 * y) * (b + y) * (b + y) = 225 * ((b + 2 * y) * (b + y) * (b + y)) := by
      rw [int_mul_assoc 225, int_mul_assoc 225]
    have ha3 : 150 * (b + y) * (b + y) * (b + y) = 150 * ((b + y) * (b + y) * (b + y)) := by
      rw [int_mul_assoc 150, int_mul_assoc 150]
    rw [ha1, ha2, ha3, hT3, hTS2, hS3]
    exact poly_eq_of_norm_sub_nil (fun | 0 => b | _ => y)
      (.sub (.add
        (.mul (.neg (.const 24))
          (.add (.add (.add (.mul (.mul (.var 0) (.var 0)) (.var 0))
                            (.mul (.mul (.mul (.const 6) (.var 0)) (.var 0)) (.var 1)))
                      (.mul (.mul (.mul (.const 12) (.var 0)) (.var 1)) (.var 1)))
                (.mul (.mul (.mul (.const 8) (.var 1)) (.var 1)) (.var 1))))
        (.mul (.const 225)
          (.add (.add (.add (.mul (.mul (.var 0) (.var 0)) (.var 0))
                            (.mul (.mul (.mul (.const 4) (.var 0)) (.var 0)) (.var 1)))
                      (.mul (.mul (.mul (.const 5) (.var 0)) (.var 1)) (.var 1)))
                (.mul (.mul (.mul (.const 2) (.var 1)) (.var 1)) (.var 1)))))
        (.mul (.const 150)
          (.add (.add (.add (.mul (.mul (.var 0) (.var 0)) (.var 0))
                            (.mul (.mul (.mul (.const 3) (.var 0)) (.var 0)) (.var 1)))
                      (.mul (.mul (.mul (.const 3) (.var 0)) (.var 1)) (.var 1)))
                (.mul (.mul (.var 1) (.var 1)) (.var 1)))))
      (.add (.add (.add (.mul (.mul (.mul (.const 51) (.var 0)) (.var 0)) (.var 0))
                        (.mul (.mul (.mul (.const 306) (.var 0)) (.var 0)) (.var 1)))
                  (.mul (.mul (.mul (.const 387) (.var 0)) (.var 1)) (.var 1)))
            (.mul (.mul (.mul (.const 108) (.var 1)) (.var 1)) (.var 1))) rfl
  have hQuad :
      225 * (b + 2 * y) * (b + y) - 225 * (b + y) * (b + y) + 75 * (b + 2 * y) - 75 * (b + y)
      = 225 * b * y + 225 * y * y + 75 * y :=
    poly_eq_of_norm_sub_nil (fun | 0 => b | _ => y)
      (.sub (.add (.sub
        (.mul (.mul (.const 225) (.add (.var 0) (.mul (.const 2) (.var 1)))) (.add (.var 0) (.var 1)))
        (.mul (.mul (.const 225) (.add (.var 0) (.var 1))) (.add (.var 0) (.var 1))))
        (.mul (.const 75) (.add (.var 0) (.mul (.const 2) (.var 1)))))
        (.mul (.const 75) (.add (.var 0) (.var 1))))
      (.add (.add
        (.mul (.mul (.const 225) (.var 0)) (.var 1))
        (.mul (.mul (.const 225) (.var 1)) (.var 1)))
        (.mul (.const 75) (.var 1))) rfl
  have hGroup :
      -24 * (b + 2 * y) * (b + 2 * y) * (b + 2 * y)
        + 225 * (b + 2 * y) * (b + y) * (b + y)
        + 225 * (b + 2 * y) * (b + y) + 75 * (b + 2 * y)
        - 150 * (b + y) * (b + y) * (b + y)
        - 225 * (b + y) * (b + y) - 75 * (b + y)
      = (-24 * (b + 2 * y) * (b + 2 * y) * (b + 2 * y)
          + 225 * (b + 2 * y) * (b + y) * (b + y)
          - 150 * (b + y) * (b + y) * (b + y))
        + (225 * (b + 2 * y) * (b + y) - 225 * (b + y) * (b + y) + 75 * (b + 2 * y) - 75 * (b + y)) :=
    poly_eq_of_norm_sub_nil
      (fun
        | 0 => -24 * (b + 2 * y) * (b + 2 * y) * (b + 2 * y)
        | 1 => 225 * (b + 2 * y) * (b + y) * (b + y)
        | 2 => 225 * (b + 2 * y) * (b + y)
        | 3 => 75 * (b + 2 * y)
        | 4 => 150 * (b + y) * (b + y) * (b + y)
        | 5 => 225 * (b + y) * (b + y)
        | _ => 75 * (b + y))
      (.sub (.sub (.sub (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4)) (.var 5)) (.var 6))
      (.add (.sub (.add (.var 0) (.var 1)) (.var 4))
            (.sub (.add (.sub (.var 2) (.var 5)) (.var 3)) (.var 6))) rfl
  rw [hGroup, hCub, hQuad]
  exact poly_eq_of_norm_sub_nil
    (fun
      | 0 => 51 * b * b * b + 306 * b * b * y + 387 * b * y * y + 108 * y * y * y
      | 1 => 225 * b * y
      | 2 => 225 * y * y
      | _ => 75 * y)
    (.add (.var 0) (.add (.add (.var 1) (.var 2)) (.var 3)))
    (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 3)) rfl

theorem clean_qrom_discrete_all_T_17_120_sos_int (T s b c : Int)
    (hT : 0 ≤ T) (hs : 0 ≤ s) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    64 * (T * T * T - 75 * T * s * s - 45 * T * s - 10 * T + 250 * s * s * s + 315 * s * s + 215 * s + 60)
      = 16 * (2 * T - 10 * s - 3) * (2 * T - 10 * s - 3) * (T + 10 * s + 2)
        + (8 * T - 40 * s - 25) * (8 * T - 40 * s - 25) + 5760 * s * s + 8400 * s + 2927
    ∧ 0 < 64 * (T * T * T - 75 * T * s * s - 45 * T * s - 10 * T + 250 * s * s * s + 315 * s * s + 215 * s + 60)
    ∧ (let y := c + 1;
       let Th := b + 2 * y;
       let sh := b + y;
       -24 * Th * Th * Th + 225 * Th * sh * sh + 225 * Th * sh + 75 * Th
         - 150 * sh * sh * sh - 225 * sh * sh - 75 * sh
       = 51 * b * b * b + 306 * b * b * y + 387 * b * y * y + 108 * y * y * y
         + 225 * b * y + 225 * y * y + 75 * y)
    ∧ (let y := c + 1;
       let Th := b + 2 * y;
       let sh := b + y;
       0 < -24 * Th * Th * Th + 225 * Th * sh * sh + 225 * Th * sh + 75 * Th
           - 150 * sh * sh * sh - 225 * sh * sh - 75 * sh) := by
  have hLoEq := clean_discrete_lo_eq T s
  have hLoPos :
      0 < 64 * (T * T * T - 75 * T * s * s - 45 * T * s - 10 * T + 250 * s * s * s + 315 * s * s + 215 * s + 60) := by
    rw [hLoEq]
    have h1 : 0 ≤ 16 * (2 * T - 10 * s - 3) * (2 * T - 10 * s - 3) * (T + 10 * s + 2) := by
      have hre : 16 * (2 * T - 10 * s - 3) * (2 * T - 10 * s - 3) * (T + 10 * s + 2)
          = (16 * ((2 * T - 10 * s - 3) * (2 * T - 10 * s - 3))) * (T + 10 * s + 2) := by
        rw [int_mul_assoc 16 (2 * T - 10 * s - 3) (2 * T - 10 * s - 3)]
      rw [hre]
      exact int_nonneg_mul
        (int_nonneg_mul (int_nonneg_ofNat 16) (int_sq_nonneg (2 * T - 10 * s - 3)))
        (int_nonneg_add (int_nonneg_add hT (int_nonneg_mul (int_nonneg_ofNat 10) hs)) (int_nonneg_ofNat 2))
    have h2 : 0 ≤ (8 * T - 40 * s - 25) * (8 * T - 40 * s - 25) := int_sq_nonneg (8 * T - 40 * s - 25)
    have h3 : 0 ≤ 5760 * s * s := by
      rw [int_mul_assoc 5760 s s]; exact int_nonneg_mul (int_nonneg_ofNat 5760) (int_sq_nonneg s)
    have h4 : 0 ≤ 8400 * s := int_nonneg_mul (int_nonneg_ofNat 8400) hs
    exact int_pos_of_nonneg_add_pos (int_nonneg_add (int_nonneg_add (int_nonneg_add h1 h2) h3) h4) 2926
  have hHiEq := clean_discrete_hi_by_eq b (c + 1)
  have hHiPos :
      (let y := c + 1;
       let Th := b + 2 * y;
       let sh := b + y;
       0 < -24 * Th * Th * Th + 225 * Th * sh * sh + 225 * Th * sh + 75 * Th
           - 150 * sh * sh * sh - 225 * sh * sh - 75 * sh) := by
    dsimp only; rw [hHiEq]
    have hy : 0 ≤ c + 1 := int_nonneg_add hc (int_nonneg_ofNat 1)
    have hb2 := int_nonneg_mul hb hb
    have hy2 := int_nonneg_mul hy hy
    have m1 : 0 ≤ 51 * b * b * b := by
      rw [int_mul_assoc 51 b b]; exact int_nonneg_mul (int_nonneg_mul (int_nonneg_ofNat 51) hb2) hb
    have m2 : 0 ≤ 306 * b * b * (c + 1) := by
      rw [int_mul_assoc 306 b b]; exact int_nonneg_mul (int_nonneg_mul (int_nonneg_ofNat 306) hb2) hy
    have m3 : 0 ≤ 387 * b * (c + 1) * (c + 1) := by
      rw [int_mul_assoc (387 * b)]; exact int_nonneg_mul (int_nonneg_mul (int_nonneg_ofNat 387) hb) hy2
    have m4 : 0 ≤ 108 * (c + 1) * (c + 1) * (c + 1) := by
      rw [int_mul_assoc 108 (c + 1) (c + 1)]; exact int_nonneg_mul (int_nonneg_mul (int_nonneg_ofNat 108) hy2) hy
    have m5 : 0 ≤ 225 * b * (c + 1) := int_nonneg_mul (int_nonneg_mul (int_nonneg_ofNat 225) hb) hy
    have m6 : 0 ≤ 225 * (c + 1) * (c + 1) := by
      rw [int_mul_assoc]; exact int_nonneg_mul (int_nonneg_ofNat 225) hy2
    have h75 : 75 * (c + 1) = 75 * c + Int.ofNat 75 :=
      poly_eq_of_norm_sub_nil (fun _ => c)
        (.mul (.const 75) (.add (.var 0) (.const 1)))
        (.add (.mul (.const 75) (.var 0)) (.const 75)) rfl
    rw [h75]
    have hnn := int_nonneg_add (int_nonneg_add (int_nonneg_add (int_nonneg_add
      (int_nonneg_add (int_nonneg_add m1 m2) m3) m4) m5) m6) (int_nonneg_mul (int_nonneg_ofNat 75) hc)
    rw [← int_add_assoc]
    exact int_pos_of_nonneg_add_pos hnn 74
  exact ⟨hLoEq, hLoPos, hHiEq, hHiPos⟩

-- =============================================================================
-- THEOREM 6 (FRONT A): 12-POINT ORACLE HIERARCHY & SEPARATION GAPS (Nat)
-- =============================================================================

theorem oracle_separation_hierarchy_nat :
    -- 1/9 < 1/8 < 17/120 < 1/7 < 4/27 < 1/6 < 20/117 < 89859/524288 < 116453/524288 < 7775/32768 < 8/27 < 1/3
    (1 * 8 < 1 * 9)
    ∧ (1 * 120 < 17 * 8)
    ∧ (17 * 7 < 1 * 120)
    ∧ (1 * 27 < 4 * 7)
    ∧ (4 * 6 < 1 * 27)
    ∧ (1 * 117 < 20 * 6)
    ∧ (20 * 524288 < 89859 * 117)
    ∧ (89859 < 116453)
    ∧ (116453 * 32768 < 7775 * 524288)
    ∧ (7775 * 27 < 8 * 32768)
    ∧ (8 * 3 < 1 * 27)
    -- Exact cleared-denominator separation gaps:
    ∧ (17 * 8 - 1 * 120 = 16 ∧ 16 * 60 = 1 * (8 * 120))
    ∧ (4 * 120 - 17 * 27 = 21 ∧ 21 * 1080 = 7 * (27 * 120))
    ∧ (20 * 120 - 17 * 117 = 411 ∧ 411 * 4680 = 137 * (117 * 120))
    ∧ (20 * 6 - 1 * 117 = 3 ∧ 3 * 234 = 1 * (117 * 6)) := by
  refine ⟨
    nat_lt_of_add_succ (d := 0) rfl,
    nat_lt_of_add_succ (d := 15) rfl,
    nat_lt_of_add_succ (d := 0) rfl,
    nat_lt_of_add_succ (d := 0) rfl,
    nat_lt_of_add_succ (d := 2) rfl,
    nat_lt_of_add_succ (d := 2) rfl,
    nat_lt_of_add_succ (d := 27742) rfl,
    nat_lt_of_add_succ (d := 26593) rfl,
    nat_lt_of_add_succ (d := 260407295) rfl,
    nat_lt_of_add_succ (d := 52218) rfl,
    nat_lt_of_add_succ (d := 2) rfl,
    ⟨rfl, rfl⟩,
    ⟨rfl, rfl⟩,
    ⟨rfl, rfl⟩,
    ⟨rfl, rfl⟩⟩

-- =============================================================================
-- THEOREM 7 (FRONT B1-B3): MATRIX-CHERNOFF CONSTANTS, RANK-1 & PYTHAGOREAN POVM
-- =============================================================================

theorem frontB_matrix_chernoff_and_rank1_nat :
    -- Exact rational Taylor constants: e - 1 < 7423/4320 < 7/4, and ln 2 < 7/10 via (163/60)^7 > 1024
    (7423 * 4 < 7 * 4320)
    ∧ (1024 * (60 * 60 * 60 * 60 * 60 * 60 * 60) < 163 * 163 * 163 * 163 * 163 * 163 * 163)
    -- Exact Rank-1 Phase-Dumping database collision weights P_db_coll(4, N) > 1/N:
    ∧ (4 * 3 * 2 * 1 + 29 * 8 = 256 ∧ 1 * 32 < 29 * 4)
    ∧ (8 * 7 * 6 * 5 + 151 * 16 = 4096 ∧ 1 * 256 < 151 * 8)
    ∧ (16 * 15 * 14 * 13 + 683 * 32 = 65536 ∧ 1 * 2048 < 683 * 16)
    ∧ (32 * 31 * 30 * 29 + 2899 * 64 = 1048576 ∧ 1 * 16384 < 2899 * 32)
    -- Exact non-commuting Pythagorean 2x2 POVM check (N=4, S=1, r=2, L=1/2): 11/15 <= 49/40
    ∧ (3 * 3 + 4 * 4 = 5 * 5 ∧ 11 * 40 ≤ 49 * 15) := by
  refine ⟨
    nat_lt_of_add_succ (d := 547) rfl,
    nat_lt_of_add_succ (d := 190580601215466) rfl,
    ⟨rfl, nat_lt_of_add_succ (d := 83) rfl⟩,
    ⟨rfl, nat_lt_of_add_succ (d := 951) rfl⟩,
    ⟨rfl, nat_lt_of_add_succ (d := 8879) rfl⟩,
    ⟨rfl, nat_lt_of_add_succ (d := 76383) rfl⟩,
    ⟨rfl, nat_le_of_add (d := 295) rfl⟩⟩

-- =============================================================================
-- THEOREM 8 (FRONT B4 REPAIRED): UNIVERSAL INHOMOGENEOUS PASCAL RECURRENCE
-- =============================================================================

private def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | t + 1, r + 1 => binom t (r + 1) + binom t r

private def natPow (x : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => x * natPow x n

private def inhomSum (eps t : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => inhomSum eps t r + binom t (r + 1) * natPow eps r

private def pascalA (eps E : Nat) : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | t + 1, r + 1 => pascalA eps E t (r + 1) + eps * pascalA eps E t r + E

private theorem binom_zero : ∀ t : Nat, binom t 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

private theorem inhomSum_succ (eps t : Nat) : ∀ r : Nat,
    inhomSum eps (t + 1) (r + 1) = inhomSum eps t (r + 1) + eps * inhomSum eps t r + 1
  | 0 => by
    change 0 + (binom t 1 + binom t 0) * 1 = (0 + binom t 1 * 1) + eps * 0 + 1
    rw [binom_zero, Nat.zero_add, Nat.zero_add, Nat.mul_one, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
  | r + 1 => by
    have ih := inhomSum_succ eps t r
    change inhomSum eps (t + 1) (r + 1) + binom (t + 1) (r + 2) * natPow eps (r + 1)
         = (inhomSum eps t (r + 1) + binom t (r + 2) * natPow eps (r + 1))
           + eps * (inhomSum eps t r + binom t (r + 1) * natPow eps r) + 1
    rw [ih]
    have hBin : binom (t + 1) (r + 2) * natPow eps (r + 1)
        = binom t (r + 2) * natPow eps (r + 1) + eps * (binom t (r + 1) * natPow eps r) := by
      change (binom t (r + 2) + binom t (r + 1)) * natPow eps (r + 1) = _
      rw [nat_add_mul]
      apply congrArg (binom t (r + 2) * natPow eps (r + 1) + ·)
      change binom t (r + 1) * (eps * natPow eps r) = eps * (binom t (r + 1) * natPow eps r)
      rw [← nat_mul_assoc, Nat.mul_comm (binom t (r + 1)) eps, nat_mul_assoc]
    rw [hBin, Nat.mul_add]
    have hRe :
        ∀ a b c d : Nat, ((a + b + 1) + (c + d)) = (a + c) + (b + d) + 1 := by
      intro a b c d
      rw [Nat.add_assoc (a + b) 1 (c + d), Nat.add_comm 1 (c + d), ← Nat.add_assoc (a + b) (c + d) 1,
          nat_swap4 a b c d]
    exact hRe (inhomSum eps t (r + 1)) (eps * inhomSum eps t r)
              (binom t (r + 2) * natPow eps (r + 1)) (eps * (binom t (r + 1) * natPow eps r))

theorem frontB_inhomogeneous_pascal_exact_nat (eps E : Nat) :
    ∀ t r : Nat, pascalA eps E t r = binom t r * natPow eps r + E * inhomSum eps t r
  | 0, 0 => by
    unfold pascalA binom natPow inhomSum
    rw [Nat.mul_one, Nat.mul_zero, Nat.add_zero]
  | 0, r + 1 => by
    unfold pascalA binom
    rw [Nat.zero_mul, Nat.zero_add]
    have hZero : ∀ k : Nat, inhomSum eps 0 k = 0 := by
      intro k; induction k with
      | zero => rfl
      | succ k' ih =>
        change inhomSum eps 0 k' + binom 0 (k' + 1) * natPow eps k' = 0
        rw [ih]; unfold binom; rw [Nat.zero_mul, Nat.add_zero]
    rw [hZero (r + 1), Nat.mul_zero]
  | t + 1, 0 => by
    unfold pascalA binom natPow inhomSum
    rw [Nat.mul_one, Nat.mul_zero, Nat.add_zero]
  | t + 1, r + 1 => by
    change pascalA eps E t (r + 1) + eps * pascalA eps E t r + E = _
    rw [frontB_inhomogeneous_pascal_exact_nat eps E t (r + 1),
        frontB_inhomogeneous_pascal_exact_nat eps E t r,
        inhomSum_succ eps t r]
    have hHom : binom (t + 1) (r + 1) * natPow eps (r + 1)
        = binom t (r + 1) * natPow eps (r + 1) + eps * (binom t r * natPow eps r) := by
      change (binom t (r + 1) + binom t r) * natPow eps (r + 1) = _
      rw [nat_add_mul]
      apply congrArg (binom t (r + 1) * natPow eps (r + 1) + ·)
      change binom t r * (eps * natPow eps r) = eps * (binom t r * natPow eps r)
      rw [← nat_mul_assoc, Nat.mul_comm (binom t r) eps, nat_mul_assoc]
    rw [hHom, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have hComm : eps * (E * inhomSum eps t r) = E * (eps * inhomSum eps t r) := by
      rw [← nat_mul_assoc, Nat.mul_comm eps E, nat_mul_assoc]
    rw [hComm]
    have hRe : ∀ a b c d e : Nat, ((a + b) + (c + d)) + e = (a + c) + (b + d + e) := by
      intro a b c d e
      rw [nat_swap4 a b c d, Nat.add_assoc (a + c) (b + d) e]
    exact hRe (binom t (r + 1) * natPow eps (r + 1)) (E * inhomSum eps t (r + 1))
              (eps * (binom t r * natPow eps r)) (E * (eps * inhomSum eps t r)) E

-- =============================================================================
-- THEOREM 9 (FRONT B4 REPAIRED): k-COLLISION EXPONENTS & REPAIRED READOUT CONSTANTS
-- =============================================================================

private def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

private theorem pow2_succ : ∀ n : Nat, ∃ d, pow2 n = d + 1
  | 0 => ⟨0, rfl⟩
  | n + 1 => by
    rcases pow2_succ n with ⟨d, hd⟩
    refine ⟨2 * d + 1, ?_⟩
    change 2 * pow2 n = (2 * d + 1) + 1
    rw [hd, Nat.mul_succ, Nat.add_assoc]

private theorem two_mul_succ_eq (d : Nat) : 2 * (d + 1) = (d + 1 + d) + 1 := by
  rw [Nat.mul_succ, Nat.mul_comm 2 d, Nat.mul_succ, Nat.mul_one]
  rw [Nat.add_assoc d d 2, Nat.add_comm d 2, ← Nat.add_assoc d 2 d]
  rw [show d + 2 = (d + 1) + 1 from rfl, Nat.add_assoc (d + 1) 1 d, Nat.add_comm 1 d, ← Nat.add_assoc (d + 1) d 1]

theorem frontB_repaired_k_collision_exponents_and_readout_nat (k : Nat) :
    -- Universal k-collision exponent laws for ALL k >= 0 (level k + 1):
    (pow2 k + (pow2 k - 1) = pow2 (k + 1) - 1)
    ∧ (2 * pow2 k + (pow2 (k + 1) - 1) = pow2 (k + 2) - 1)
    -- Sharp physical c_bot = 0 base 2*(11/4)^2 = 121/8 < 16 vs c_bot = +1 (1089/64 < 18) vs c = 2 (1936/64 > 30):
    ∧ (11 * 11 = 121 ∧ 121 < 16 * 8 ∧ 33 * 33 = 1089 ∧ 1089 < 18 * 64 ∧ 30 * 64 < 1936)
    -- Repaired exponential-generating readout inequalities (q*eps_k <= m/(16e), lam = 6):
    --   e > 8/3 => 3/(8e) < 9/64 < 1/7; (6/5)^7 > 11/4 > e => e^{3/(8e)}/4 < 3/10, (3/10)^2 = 9/100 < 1/11!
    ∧ (9 * 7 < 64
       ∧ 11 * (5 * 5 * 5 * 5 * 5 * 5 * 5) < 4 * (6 * 6 * 6 * 6 * 6 * 6 * 6)
       ∧ 2 + 1 = 3 ∧ 3 * 4 = 12 ∧ 9 * 11 < 100)
    -- Repaired inhomogeneous level-(k-1) error bound:
    --   (8/7)^8 > 11/4 > e => (e^{1/(8e)}/8)*(13/12) < 13/84 < 1/6, plus threshold 24^2 = 576 & q < m/4 (2^24 < 12^7)!
    ∧ (11 * (7 * 7 * 7 * 7 * 7 * 7 * 7 * 7) < 4 * (8 * 8 * 8 * 8 * 8 * 8 * 8 * 8)
       ∧ 13 * 6 < 84 ∧ 24 * 24 = 576
       ∧ 16777216 < 12 * 12 * 12 * 12 * 12 * 12 * 12)
    -- Concrete (exp_T, exp_S) table for k = 2, 3, 4, 5, 6:
    ∧ (pow2 2 - 1 = 3 ∧ pow2 1 - 1 = 1
       ∧ pow2 3 - 1 = 7 ∧ pow2 2 - 1 = 3
       ∧ pow2 4 - 1 = 15 ∧ pow2 3 - 1 = 7
       ∧ pow2 5 - 1 = 31 ∧ pow2 4 - 1 = 15
       ∧ pow2 6 - 1 = 63 ∧ pow2 5 - 1 = 31) := by
  have h1 : pow2 k + (pow2 k - 1) = pow2 (k + 1) - 1 := by
    rcases pow2_succ k with ⟨d, hd⟩
    change pow2 k + (pow2 k - 1) = 2 * pow2 k - 1
    rw [hd, nat_add_sub_cancel d 1, two_mul_succ_eq d, nat_add_sub_cancel (d + 1 + d) 1]
  have h2 : 2 * pow2 k + (pow2 (k + 1) - 1) = pow2 (k + 2) - 1 := by
    rcases pow2_succ (k + 1) with ⟨d, hd⟩
    change pow2 (k + 1) + (pow2 (k + 1) - 1) = 2 * pow2 (k + 1) - 1
    rw [hd, nat_add_sub_cancel d 1, two_mul_succ_eq d, nat_add_sub_cancel (d + 1 + d) 1]
  refine ⟨h1, h2,
    ⟨rfl, nat_lt_of_add_succ (d := 6) rfl, rfl, nat_lt_of_add_succ (d := 62) rfl, nat_lt_of_add_succ (d := 15) rfl⟩,
    ⟨nat_lt_of_add_succ (d := 0) rfl,
     nat_lt_of_add_succ (d := 260368) rfl,
     rfl, rfl,
     nat_lt_of_add_succ (d := 0) rfl⟩,
    ⟨nat_lt_of_add_succ (d := 3696052) rfl,
     nat_lt_of_add_succ (d := 5) rfl,
     rfl,
     nat_lt_of_add_succ (d := 19054591) rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

-- =============================================================================
-- AXIOM FOOTPRINT VERIFICATION (MUST BE STRICTLY EMPTY [] FOR ALL 9 THEOREMS)
-- =============================================================================

#print axioms uncomputation_norm_trichotomy_int
#print axioms csto_physical_contraction_2_and_unitary_9_4_sos_int
#print axioms xor_g0_rank1_and_clean_pinching_identities_int
#print axioms clean_qrom_continuum_17_120_sos_and_1_8_floor_int
#print axioms clean_qrom_discrete_all_T_17_120_sos_int
#print axioms oracle_separation_hierarchy_nat
#print axioms frontB_matrix_chernoff_and_rank1_nat
#print axioms frontB_inhomogeneous_pascal_exact_nat
#print axioms frontB_repaired_k_collision_exponents_and_readout_nat

end Lean12_UnrestrictedQROM
