/-!
# Affine-Hull W_fixed Collision Attack and the Regime-I 8/27 No-Go Theorem

Zero-import, zero-axiom Lean 4 formalization of Cusp-Record Part 1:
1. Exact leading numerator `pLead k m = binom2 k + k * (m^2 + (m - 1)^2)` of the
   Affine-Hull `W_fixed` attack and the exact `2^(k-1)` cancellation identity.
2. Exact `T = 3*k` closed form `C(3k, k) = 8/27 - 7/(54*k) + 1/(54*k^2)` for all `k >= 1`,
   strict monotonicity `C(3k, k) < C(3(k+1), k+1)`, strict upper bound `< 8/27`,
   and constructive convergence to `8/27 = 2 * (4/27)`.
3. Concrete small-`k` witnesses matching C99 full-Hilbert-space unitary audits:
   `k=2, m=5 -> 83/343`; `k=3, m=7 -> 258/1000`; `k=4, m=9 -> 586/2197`;
   `k=5, m=10 -> 915/3375`.
4. Regime-I `8/27` No-Go Theorem: for ANY rational `C = p/q < 8/27` and ANY
   `M`-independent `c_2 = cNum/cDen`, there exists an explicit `k >= 1` with
   `C(3k, k) > C + c_2 / (3*k)`.
-/

namespace Wave127.AffineHullAttack

/-- Exact triangular number `binom(k, 2) = k * (k - 1) / 2`. -/
def binom2 : Nat → Nat | 0 => 0 | k + 1 => k + binom2 k

/-- Twice the exact leading collision numerator `M * P_lead(k, m)`. -/
def twoPLead (k m : Nat) : Nat := k * (k - 1) + 2 * k * (m ^ 2 + (m - 1) ^ 2)

/-- Exact leading collision numerator `binom(k, 2) + k * (m^2 + (m - 1)^2)`. -/
def pLead (k m : Nat) : Nat := binom2 k + k * (m ^ 2 + (m - 1) ^ 2)

-- Constructive zero-axiom Nat helpers and univariate polynomial normalizer

private theorem nat_mul_assoc (a b : Nat) : ∀ c, a * b * c = a * (b * c)
  | 0 => rfl | c + 1 => by rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, nat_mul_assoc a b c]
private theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]
private theorem nat_swap4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b, ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d, ← Nat.add_assoc]
private theorem nat_pow2 (x : Nat) : x ^ 2 = x * x := by change (1 * x) * x = x * x; rw [Nat.one_mul]
private theorem nat_pow3 (x : Nat) : x ^ 3 = x * x * x := by change (1 * x * x) * x = x * x * x; rw [Nat.one_mul]
private theorem nat_pow_pos (b : Nat) (hb : 1 ≤ b) : ∀ e : Nat, 1 ≤ b ^ e
  | 0 => Nat.le_refl 1
  | e + 1 => Nat.le_trans (by rw [← Nat.mul_one 1]; exact Nat.mul_le_mul_right 1 (nat_pow_pos b hb e))
      (Nat.mul_le_mul_left (b ^ e) hb)
private theorem nat_add_rcancel {x y : Nat} : ∀ {b : Nat}, x + b = y + b → x = y
  | 0, h => h | _ + 1, h => nat_add_rcancel (Nat.succ.inj h)
private theorem nat_le_of_add_le_add_right {x y : Nat} : ∀ {b : Nat}, x + b ≤ y + b → x ≤ y
  | 0, h => h | _ + 1, h => nat_le_of_add_le_add_right (Nat.le_of_succ_le_succ h)
private theorem nat_mul_rcancel {a b c : Nat} (hc : 1 ≤ c) (h : a * c = b * c) : a = b := by
  induction a generalizing b with
  | zero => cases b with | zero => rfl | succ b' =>
    rw [Nat.zero_mul, nat_add_mul, Nat.one_mul] at h
    have hp : 1 ≤ b' * c + c := Nat.le_trans hc (Nat.le_add_left c (b' * c)); rw [← h] at hp; cases hp
  | succ a' ih => cases b with
    | zero =>
      rw [nat_add_mul, Nat.one_mul, Nat.zero_mul] at h
      have hp : 1 ≤ a' * c + c := Nat.le_trans hc (Nat.le_add_left c (a' * c)); rw [h] at hp; cases hp
    | succ b' => rw [nat_add_mul, Nat.one_mul, nat_add_mul, Nat.one_mul] at h; exact congrArg Nat.succ (ih (nat_add_rcancel h))
private theorem nat_lt_of_mul_lt_mul_left {c a b : Nat} (h : c * a < c * b) : a < b := by
  induction a generalizing b with
  | zero => cases b with | zero => rw [Nat.mul_zero] at h; cases h | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  | succ a' ih => cases b with | zero => rw [Nat.mul_zero] at h; cases h | succ b' =>
    rw [Nat.mul_succ, Nat.mul_succ] at h; exact Nat.succ_le_succ (ih (nat_le_of_add_le_add_right (by rw [Nat.succ_add]; exact h)))
private theorem nat_mul_lt_right {a b c : Nat} (hc : 1 ≤ c) (h : a < b) : a * c < b * c := by
  have h1 : (a + 1) * c ≤ b * c := Nat.mul_le_mul_right c h; rw [nat_add_mul, Nat.one_mul] at h1
  exact Nat.le_trans (Nat.add_le_add (Nat.le_refl (a * c)) hc) h1
private theorem nat_mul_lt_left {c a b : Nat} (hc : 1 ≤ c) (h : a < b) : c * a < c * b := by
  rw [Nat.mul_comm c a, Nat.mul_comm c b]; exact nat_mul_lt_right hc h
private def peval (x : Nat) : List Nat → Nat | [] => 0 | c :: cs => c + x * peval x cs
private def padd : List Nat → List Nat → List Nat | [], q => q | p, [] => p | a :: p, b :: q => (a + b) :: padd p q
private def pscale (k : Nat) : List Nat → List Nat | [] => [] | a :: p => (k * a) :: pscale k p
private def pmul : List Nat → List Nat → List Nat | [], _ => [] | a :: p, q => padd (pscale a q) (0 :: pmul p q)
private def ple : List Nat → List Nat → Bool | [], _ => true | a :: p, [] => Nat.ble a 0 && ple p [] | a :: p, b :: q => Nat.ble a b && ple p q
private theorem peval_add (x : Nat) : ∀ p q, peval x (padd p q) = peval x p + peval x q
  | [], _ => by unfold padd peval; rw [Nat.zero_add]
  | _ :: _, [] => by unfold padd peval; rw [Nat.add_zero]
  | _ :: p, _ :: q => by unfold padd peval; rw [peval_add x p q, Nat.mul_add, nat_swap4]
private theorem peval_scale (x k : Nat) : ∀ p, peval x (pscale k p) = k * peval x p
  | [] => by unfold pscale peval; rw [Nat.mul_zero]
  | _ :: p => by unfold pscale peval; rw [peval_scale x k p, Nat.mul_add, ← nat_mul_assoc x k, Nat.mul_comm x k, nat_mul_assoc]
private theorem peval_mul (x : Nat) : ∀ p q, peval x (pmul p q) = peval x p * peval x q
  | [], _ => by unfold pmul peval; rw [Nat.zero_mul]
  | a :: p, q => by
    unfold pmul; rw [peval_add, peval_scale, show peval x (0 :: pmul p q) = x * peval x (pmul p q) from by
      change 0 + x * peval x (pmul p q) = x * peval x (pmul p q); rw [Nat.zero_add],
        peval_mul x p q, show peval x (a :: p) = a + x * peval x p from rfl, nat_add_mul, nat_mul_assoc]
private theorem nat_le_of_ble : ∀ {a b : Nat}, Nat.ble a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _ | _ + 1, 0, h => nomatch h | _ + 1, _ + 1, h => Nat.succ_le_succ (nat_le_of_ble h)
private theorem peval_le (x : Nat) : ∀ {p q}, ple p q = true → peval x p ≤ peval x q
  | [], _, _ => Nat.zero_le _
  | a :: p, [], h => by
    unfold ple at h; cases hb : Nat.ble a 0 with | false => rw [hb] at h; exact nomatch h | true =>
      rw [hb] at h; unfold peval; have h1 : a + x * peval x p ≤ 0 + x * 0 := Nat.add_le_add (nat_le_of_ble hb) (Nat.mul_le_mul_left x (peval_le x h))
      rw [Nat.mul_zero, Nat.add_zero] at h1; exact h1
  | a :: p, b :: q, h => by
    unfold ple at h; cases hb : Nat.ble a b with | false => rw [hb] at h; exact nomatch h | true =>
      rw [hb] at h; unfold peval; exact Nat.add_le_add (nat_le_of_ble hb) (Nat.mul_le_mul_left x (peval_le x h))
private inductive PExpr | c (n : Nat) | var | add (a b : PExpr) | mul (a b : PExpr)
private def evalE (x : Nat) : PExpr → Nat | .c n => n | .var => x | .add a b => evalE x a + evalE x b | .mul a b => evalE x a * evalE x b
private def pnorm : PExpr → List Nat | .c n => [n] | .var => [0, 1] | .add a b => padd (pnorm a) (pnorm b) | .mul a b => pmul (pnorm a) (pnorm b)
private theorem evalE_eq_peval (x : Nat) : ∀ e, evalE x e = peval x (pnorm e)
  | .c n => by change n = n + x * 0; rw [Nat.mul_zero, Nat.add_zero]
  | .var => by change x = 0 + x * (1 + x * 0); rw [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.zero_add]
  | .add a b => by unfold evalE pnorm; rw [peval_add, evalE_eq_peval x a, evalE_eq_peval x b]
  | .mul a b => by unfold evalE pnorm; rw [peval_mul, evalE_eq_peval x a, evalE_eq_peval x b]
private theorem poly_eq (e1 e2 : PExpr) (x : Nat) (h : pnorm e1 = pnorm e2) : evalE x e1 = evalE x e2 := by rw [evalE_eq_peval, evalE_eq_peval, h]
private theorem poly_le (e1 e2 : PExpr) (x : Nat) (h : ple (pnorm e1) (pnorm e2) = true) : evalE x e1 ≤ evalE x e2 := by rw [evalE_eq_peval, evalE_eq_peval]; exact peval_le x h
private theorem two_mul_binom2 : ∀ k : Nat, 2 * binom2 k = k * (k - 1)
  | 0 => rfl | k + 1 => by
    unfold binom2; rw [Nat.mul_add, two_mul_binom2 k]
    cases k with | zero => rfl | succ m =>
      change 2 * (m + 1) + (m + 1) * m = (m + 2) * (m + 1); let xp := PExpr.add .var (.c 1)
      exact poly_eq (PExpr.add (PExpr.mul (.c 2) xp) (PExpr.mul xp .var)) (PExpr.mul (PExpr.add .var (.c 2)) xp) m rfl

/-- Exact doubling relation `2 * pLead k m = twoPLead k m` for all `k, m : Nat`. -/
theorem two_mul_pLead_eq (k m : Nat) : 2 * pLead k m = twoPLead k m := by
  unfold pLead twoPLead; rw [Nat.mul_add, two_mul_binom2 k, ← nat_mul_assoc 2 k]

-- Part 1: Exact `2^(k-1)` Affine-Hull Cancellation Identity

theorem affine_hull_pow2_cancellation (k m : Nat) :
    1 ≤ 2 ^ (k - 1) ∧
    (m ^ 2 + (m - 1) ^ 2) * 2 ^ (k - 1) * k = k * (m ^ 2 + (m - 1) ^ 2) * 2 ^ (k - 1) ∧
    (∀ a b : Nat, a * 2 ^ (k - 1) = b * 2 ^ (k - 1) → a = b) := by
  have hpos : 1 ≤ 2 ^ (k - 1) := nat_pow_pos 2 (Nat.le_succ 1) (k - 1)
  refine ⟨hpos, ?_, fun a b h => nat_mul_rcancel hpos h⟩
  rw [nat_mul_assoc, Nat.mul_comm (2 ^ (k - 1)) k, ← nat_mul_assoc, Nat.mul_comm (m ^ 2 + (m - 1) ^ 2) k]

-- Part 2: Exact `T = 3k` Formula, `< 8/27`, and Strict Monotonicity

/-- Exact identity `2 * pLead k (2k) + 7 k^2 = 16 k^3 + k`, i.e., `C(3k, k) = 8/27 - 7/(54 k) + 1/(54 k^2)`. -/
theorem affine_hull_3k_exact_identity (k : Nat) (hk : 1 ≤ k) :
    2 * pLead k (2 * k) + 7 * k ^ 2 = 16 * k ^ 3 + k := by
  cases k with | zero => cases hk | succ n =>
    rw [two_mul_pLead_eq]; unfold twoPLead
    have h2m : 2 * (n + 1) - 1 = 2 * n + 1 := by rw [Nat.mul_succ 2 n]; rfl
    rw [h2m, nat_pow2, nat_pow2, nat_pow2, nat_pow3]
    let x := PExpr.var; let xp := PExpr.add x (.c 1)
    let m1 := PExpr.mul (.c 2) xp; let m2 := PExpr.add (PExpr.mul (.c 2) x) (.c 1)
    let lhs := PExpr.add (PExpr.add (PExpr.mul xp x)
      (PExpr.mul (PExpr.mul (.c 2) xp) (PExpr.add (PExpr.mul m1 m1) (PExpr.mul m2 m2)))) (PExpr.mul (.c 7) (PExpr.mul xp xp))
    exact poly_eq lhs (PExpr.add (PExpr.mul (.c 16) (PExpr.mul (PExpr.mul xp xp) xp)) xp) n rfl

/-- `C(3k, k)` stays strictly below `8/27 = 2 * (4/27)` for every finite `k >= 1`. -/
theorem affine_hull_3k_lt_8_27 (k : Nat) (hk : 1 ≤ k) :
    27 * pLead k (2 * k) < 8 * (3 * k) ^ 3 := by
  have h1 := affine_hull_3k_exact_identity k hk
  have hk2 : k + 1 ≤ 7 * k ^ 2 := by
    cases k with | zero => cases hk | succ n =>
      rw [nat_pow2]; let xp := PExpr.add .var (.c 1)
      exact poly_le (PExpr.add xp (.c 1)) (PExpr.mul (.c 7) (PExpr.mul xp xp)) n rfl
  have hlt : 2 * pLead k (2 * k) < 16 * k ^ 3 := by
    have h2 : 2 * pLead k (2 * k) + (k + 1) ≤ 2 * pLead k (2 * k) + 7 * k ^ 2 := Nat.add_le_add (Nat.le_refl _) hk2
    rw [h1, ← Nat.add_assoc, Nat.add_assoc (2 * pLead k (2 * k)) k 1, Nat.add_comm k 1, ← Nat.add_assoc] at h2
    exact nat_le_of_add_le_add_right h2
  have h3k : 8 * (3 * k) ^ 3 = 27 * (8 * k ^ 3) := by
    rw [nat_pow3, nat_pow3]; let t := PExpr.mul (.c 3) .var
    exact poly_eq (PExpr.mul (.c 8) (PExpr.mul (PExpr.mul t t) t))
                  (PExpr.mul (.c 27) (PExpr.mul (.c 8) (PExpr.mul (PExpr.mul .var .var) .var))) k rfl
  rw [h3k]
  have hlt2 : 2 * (27 * pLead k (2 * k)) < 2 * (27 * (8 * k ^ 3)) := by
    rw [← nat_mul_assoc 2 27, Nat.mul_comm 2 27, nat_mul_assoc 27 2,
        ← nat_mul_assoc 2 27, Nat.mul_comm 2 27, nat_mul_assoc 27 2, ← nat_mul_assoc 2 8]
    exact nat_mul_lt_left (by decide : 1 ≤ 27) hlt
  exact nat_lt_of_mul_lt_mul_left hlt2

/-- Strict monotonicity of `C(3k, k)` for ALL `k >= 1`: `C(3k, k) < C(3(k+1), k+1)`. -/
theorem affine_hull_3k_strict_mono (k : Nat) (hk : 1 ≤ k) :
    pLead k (2 * k) * (3 * (k + 1)) ^ 3 < pLead (k + 1) (2 * (k + 1)) * (3 * k) ^ 3 := by
  have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
  have e1 := affine_hull_3k_exact_identity k hk
  have e2 := affine_hull_3k_exact_identity (k + 1) hk1
  have h3 : ∀ x : Nat, (3 * x) ^ 3 = 27 * x ^ 3 := fun x => by
    rw [nat_pow3, nat_pow3]; let t := PExpr.mul (.c 3) .var
    exact poly_eq (PExpr.mul (PExpr.mul t t) t) (PExpr.mul (.c 27) (PExpr.mul (PExpr.mul .var .var) .var)) x rfl
  suffices hred : (2 * pLead k (2 * k)) * (k + 1) ^ 3 < (2 * pLead (k + 1) (2 * (k + 1))) * k ^ 3 by
    rw [h3 (k + 1), h3 k]
    have h2 : 2 * (pLead k (2 * k) * (27 * (k + 1) ^ 3)) < 2 * (pLead (k + 1) (2 * (k + 1)) * (27 * k ^ 3)) := by
      rw [← nat_mul_assoc 2, ← nat_mul_assoc 2, Nat.mul_comm 27 ((k + 1) ^ 3), ← nat_mul_assoc (2 * pLead k (2 * k)),
          Nat.mul_comm 27 (k ^ 3), ← nat_mul_assoc (2 * pLead (k + 1) (2 * (k + 1)))]
      exact nat_mul_lt_right (by decide : 1 ≤ 27) hred
    exact nat_lt_of_mul_lt_mul_left h2
  cases k with | zero => cases hk | succ n =>
    have hdiff : ((16 * (n + 1) ^ 3 + (n + 1)) * (n + 2) ^ 3 + 7 * (n + 2) ^ 2 * (n + 1) ^ 3) + 1 ≤
                 (16 * (n + 2) ^ 3 + (n + 2)) * (n + 1) ^ 3 + 7 * (n + 1) ^ 2 * (n + 2) ^ 3 := by
      rw [nat_pow2, nat_pow2, nat_pow3, nat_pow3]
      let a := PExpr.add .var (.c 1); let b := PExpr.add .var (.c 2)
      let a2 := PExpr.mul a a; let b2 := PExpr.mul b b; let a3 := PExpr.mul a2 a; let b3 := PExpr.mul b2 b
      exact poly_le (PExpr.add (PExpr.add (PExpr.mul (PExpr.add (PExpr.mul (.c 16) a3) a) b3) (PExpr.mul (PExpr.mul (.c 7) b2) a3)) (.c 1))
                    (PExpr.add (PExpr.mul (PExpr.add (PExpr.mul (.c 16) b3) b) a3) (PExpr.mul (PExpr.mul (.c 7) a2) b3)) n rfl
    have hlhs : (2 * pLead (n + 1) (2 * (n + 1))) * (n + 2) ^ 3 + (7 * (n + 1) ^ 2 * (n + 2) ^ 3 + 7 * (n + 2) ^ 2 * (n + 1) ^ 3) =
        (16 * (n + 1) ^ 3 + (n + 1)) * (n + 2) ^ 3 + 7 * (n + 2) ^ 2 * (n + 1) ^ 3 := by rw [← Nat.add_assoc, ← nat_add_mul, e1]
    have hrhs : (2 * pLead (n + 2) (2 * (n + 2))) * (n + 1) ^ 3 + (7 * (n + 1) ^ 2 * (n + 2) ^ 3 + 7 * (n + 2) ^ 2 * (n + 1) ^ 3) =
        (16 * (n + 2) ^ 3 + (n + 2)) * (n + 1) ^ 3 + 7 * (n + 1) ^ 2 * (n + 2) ^ 3 := by
      rw [Nat.add_comm (7 * (n + 1) ^ 2 * (n + 2) ^ 3), ← Nat.add_assoc, ← nat_add_mul, e2]
    rw [← hlhs, ← hrhs] at hdiff
    have hsh : ((2 * pLead (n + 1) (2 * (n + 1))) * (n + 2) ^ 3 + 1) + (7 * (n + 1) ^ 2 * (n + 2) ^ 3 + 7 * (n + 2) ^ 2 * (n + 1) ^ 3) ≤
        (2 * pLead (n + 2) (2 * (n + 2))) * (n + 1) ^ 3 + (7 * (n + 1) ^ 2 * (n + 2) ^ 3 + 7 * (n + 2) ^ 2 * (n + 1) ^ 3) := by
      rw [Nat.add_assoc, Nat.add_comm 1, ← Nat.add_assoc]; exact hdiff
    exact nat_le_of_add_le_add_right hsh

-- Part 3: Concrete Small-k Witnesses (Matching C99 Raw Unitary Audits)

theorem witness_k2_m5_83_343 : pLead 2 5 = 83 ∧ (2 + 5) ^ 3 = 343 ∧ 4 * 343 < 27 * 83 := by decide
theorem witness_k3_m7_258_1000 : pLead 3 7 = 258 ∧ (3 + 7) ^ 3 = 1000 ∧ 258 * 500 = 129 * 1000 ∧ 4 * 1000 < 27 * 258 := by decide
theorem witness_k4_m9_586_2197 : pLead 4 9 = 586 ∧ (4 + 9) ^ 3 = 2197 ∧ 4 * 2197 < 27 * 586 := by decide
theorem witness_k5_m10_915_3375 : pLead 5 10 = 915 ∧ (5 + 10) ^ 3 = 3375 ∧ 915 * 225 = 61 * 3375 ∧ 4 * 3375 < 27 * 915 := by decide

theorem witness_T30_T1000_and_2x_BHT :
    pLead 10 20 = 7655 ∧ 30 ^ 3 = 27000 ∧ 2959 * 1000 ^ 3 < 10000 * pLead 333 667 ∧
    8 * 27 = 2 * (4 * 27) := by
  have h1000 : 2959 * 1000 ^ 3 < 10000 * pLead 333 667 := by
    have h2 : 2 * (2959 * 1000 ^ 3) < 2 * (10000 * pLead 333 667) := by
      rw [← nat_mul_assoc 2 10000, Nat.mul_comm 2 10000, nat_mul_assoc 10000 2, two_mul_pLead_eq]; decide
    exact nat_lt_of_mul_lt_mul_left h2
  exact ⟨by decide, by decide, h1000, by decide⟩

-- Part 4: Regime-I `8/27` No-Go Theorem and Constructive Convergence to `8/27`

/-- Regime-I `8/27` No-Go Theorem: for ANY `C = p/q < 8/27` and ANY `M`-independent `c_2 = cNum/cDen`,
    `k = 4*q + 9*q*cNum + 1` satisfies `C(3k, k) > C + c_2 / (3*k)`. -/
theorem regime_I_8_27_nogo (p q cNum cDen : Nat) (hq : 1 ≤ q) (hcd : 1 ≤ cDen)
    (hlt : 27 * p < 8 * q) :
    ∃ k : Nat, 1 ≤ k ∧
      (p * cDen * (3 * k) + cNum * q) * (3 * k) ^ 2 < pLead k (2 * k) * (q * cDen) := by
  let k : Nat := 4 * q + 9 * q * cNum + 1
  have hk : 1 ≤ k := Nat.le_add_left 1 _
  refine ⟨k, hk, ?_⟩
  suffices h2 : 2 * ((p * cDen * (3 * k) + cNum * q) * (3 * k) ^ 2) < 2 * (pLead k (2 * k) * (q * cDen)) by
    exact nat_lt_of_mul_lt_mul_left h2
  have h27 : (3 * k) * (3 * k) ^ 2 = 27 * k ^ 3 := by
    rw [nat_pow2, nat_pow3]; let t := PExpr.mul (.c 3) .var
    exact poly_eq (PExpr.mul t (PExpr.mul t t)) (PExpr.mul (.c 27) (PExpr.mul (PExpr.mul .var .var) .var)) k rfl
  have h9 : (3 * k) ^ 2 = 9 * k ^ 2 := by
    rw [nat_pow2, nat_pow2]; let t := PExpr.mul (.c 3) .var
    exact poly_eq (PExpr.mul t t) (PExpr.mul (.c 9) (PExpr.mul .var .var)) k rfl
  have hL : 2 * ((p * cDen * (3 * k) + cNum * q) * (3 * k) ^ 2) = 54 * p * cDen * k ^ 3 + 18 * cNum * q * k ^ 2 := by
    rw [nat_add_mul, Nat.mul_add, nat_mul_assoc (p * cDen), h27, h9]
    have t1 : 2 * (p * cDen * (27 * k ^ 3)) = 54 * p * cDen * k ^ 3 := by
      rw [← nat_mul_assoc 2, ← nat_mul_assoc (2 * (p * cDen)) 27, Nat.mul_comm (2 * (p * cDen)) 27, ← nat_mul_assoc 27 2, ← nat_mul_assoc 54 p cDen]
    have t2 : 2 * (cNum * q * (9 * k ^ 2)) = 18 * cNum * q * k ^ 2 := by
      rw [← nat_mul_assoc 2, ← nat_mul_assoc (2 * (cNum * q)) 9, Nat.mul_comm (2 * (cNum * q)) 9, ← nat_mul_assoc 9 2, ← nat_mul_assoc 18 cNum q]
    rw [t1, t2]
  have hR : 2 * (pLead k (2 * k) * (q * cDen)) + 7 * k ^ 2 * (q * cDen) = 16 * k ^ 3 * (q * cDen) + k * (q * cDen) := by
    rw [← nat_mul_assoc 2, ← nat_add_mul, affine_hull_3k_exact_identity k hk, nat_add_mul]
  rw [hL]
  suffices hsh : 54 * p * cDen * k ^ 3 + 18 * cNum * q * k ^ 2 + 7 * k ^ 2 * (q * cDen) < 16 * k ^ 3 * (q * cDen) + k * (q * cDen) by
    rw [← hR] at hsh; exact nat_le_of_add_le_add_right (by rw [Nat.succ_add]; exact hsh)
  have hgap : 54 * p * cDen + 2 * cDen ≤ 16 * q * cDen := by
    have h1 : 2 * (27 * p + 1) ≤ 2 * (8 * q) := Nat.mul_le_mul_left 2 hlt
    rw [Nat.mul_add, ← nat_mul_assoc 2 27, ← nat_mul_assoc 2 8, Nat.mul_one] at h1
    have h2 := Nat.mul_le_mul_right cDen h1; rw [nat_add_mul] at h2; exact h2
  have hk3 : 54 * p * cDen * k ^ 3 + 2 * cDen * k ^ 3 ≤ 16 * k ^ 3 * (q * cDen) := by
    have h1 := Nat.mul_le_mul_right (k ^ 3) hgap; rw [nat_add_mul] at h1
    have hr : 16 * q * cDen * k ^ 3 = 16 * k ^ 3 * (q * cDen) := by
      rw [nat_mul_assoc 16 q cDen, nat_mul_assoc 16 (q * cDen), Nat.mul_comm (q * cDen) (k ^ 3), ← nat_mul_assoc 16 (k ^ 3)]
    rw [hr] at h1; exact h1
  have hquad : 18 * cNum * q * k ^ 2 + 7 * k ^ 2 * (q * cDen) ≤ 2 * cDen * k ^ 3 := by
    have hlin : 18 * cNum * q + 7 * (q * cDen) ≤ 2 * cDen * k := by
      have hk_def : 2 * cDen * k = 8 * q * cDen + 18 * q * cNum * cDen + 2 * cDen := by
        change 2 * cDen * (4 * q + 9 * q * cNum + 1) = _; rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
        have a1 : 2 * cDen * (4 * q) = 8 * q * cDen := by
          rw [← nat_mul_assoc (2 * cDen) 4 q, Nat.mul_comm (2 * cDen) 4, ← nat_mul_assoc 4 2 cDen,
              nat_mul_assoc 8 cDen q, Nat.mul_comm cDen q, ← nat_mul_assoc 8 q cDen]
        have a2 : 2 * cDen * (9 * q * cNum) = 18 * q * cNum * cDen := by
          rw [nat_mul_assoc 9 q cNum, ← nat_mul_assoc (2 * cDen) 9 (q * cNum), Nat.mul_comm (2 * cDen) 9, ← nat_mul_assoc 9 2 cDen,
              nat_mul_assoc 18 cDen (q * cNum), Nat.mul_comm cDen (q * cNum), ← nat_mul_assoc 18 (q * cNum) cDen, ← nat_mul_assoc 18 q cNum]
        rw [a1, a2]
      rw [hk_def]
      have b1 : 18 * cNum * q ≤ 18 * q * cNum * cDen := by
        rw [nat_mul_assoc 18 cNum q, Nat.mul_comm cNum q, ← nat_mul_assoc 18 q cNum]
        exact Nat.le_trans (by rw [Nat.mul_one]; exact Nat.le_refl _) (Nat.mul_le_mul_left (18 * q * cNum) hcd)
      have b2 : 7 * (q * cDen) ≤ 8 * q * cDen := by
        rw [← nat_mul_assoc 7 q cDen]; exact Nat.mul_le_mul_right cDen (Nat.mul_le_mul_right q (by decide : 7 ≤ 8))
      rw [Nat.add_comm (8 * q * cDen) (18 * q * cNum * cDen)]; exact Nat.le_trans (Nat.add_le_add b1 b2) (Nat.le_add_right _ _)
    have hmul := Nat.mul_le_mul_right (k ^ 2) hlin; rw [nat_add_mul] at hmul
    have hr1 : 7 * (q * cDen) * k ^ 2 = 7 * k ^ 2 * (q * cDen) := by
      rw [nat_mul_assoc 7 (q * cDen), Nat.mul_comm (q * cDen) (k ^ 2), ← nat_mul_assoc 7 (k ^ 2)]
    have hr2 : 2 * cDen * k * k ^ 2 = 2 * cDen * k ^ 3 := by
      rw [nat_pow2, nat_pow3, nat_mul_assoc (2 * cDen) k (k * k), Nat.mul_comm k (k * k)]
    rw [hr1, hr2] at hmul; exact hmul
  have hpos : 1 ≤ k * (q * cDen) :=
    Nat.le_trans (by rw [← Nat.mul_one 1]; exact Nat.mul_le_mul_right 1 hk)
      (Nat.mul_le_mul_left k (Nat.le_trans (by rw [← Nat.mul_one 1]; exact Nat.mul_le_mul_right 1 hq) (Nat.mul_le_mul_left q hcd)))
  have hsum := Nat.add_le_add (Nat.le_refl (54 * p * cDen * k ^ 3)) hquad; rw [← Nat.add_assoc] at hsum
  exact Nat.le_trans (Nat.add_le_add (Nat.le_trans hsum hk3) hpos) (Nat.le_refl _)

/-- Constructive convergence `C(3k, k) -> 8/27`: for any `p/q < 8/27`, `C(3k, k) > p/q` for `k = 4*q + 1`. -/
theorem affine_hull_converges_to_8_27 (p q : Nat) (hq : 1 ≤ q) (hlt : 27 * p < 8 * q) :
    ∃ k : Nat, 1 ≤ k ∧ p * (3 * k) ^ 3 < pLead k (2 * k) * q := by
  rcases regime_I_8_27_nogo p q 0 1 hq (Nat.le_refl 1) hlt with ⟨k, hk, h⟩
  refine ⟨k, hk, ?_⟩
  rw [Nat.mul_one, Nat.zero_mul, Nat.add_zero, Nat.mul_one] at h
  have hr : p * (3 * k) * (3 * k) ^ 2 = p * (3 * k) ^ 3 := by
    rw [nat_pow2, nat_pow3, nat_mul_assoc p (3 * k), Nat.mul_comm (3 * k) ((3 * k) * (3 * k))]
  rw [hr] at h; exact h

end Wave127.AffineHullAttack
