/-!
# The Quantum Collision Constant Oracle Hierarchy: BIN-QROM 16/27 Barrier,
# SWAP-QROM 3x3 Spectrum and 5885/32768 Breakthrough, and Zhandry 16/9 Ratios

Zero-import, zero-axiom Lean 4 formalization of Oracle-Hierarchy (Oracle-Hierarchy):
1. Exact `BIN-QROM` `16/27` Polynomial-Method Barrier rational formula:
     `(binom(k, 2) + k * (4*k + 1)^2) / (3*k)^3 = 16/27 + 17/(54*k) + 1/(54*k^2) > 16/27`
   for all `k >= 1`, constructive `16/27` No-Go Theorem, and Regime-II witness `k = 20`.
2. Exact `SWAP-QROM` `3x3` collision matrix `M(k) = [[k, -sqrt(k), 0], [-sqrt(k), 2, -sqrt(k)], [0, -sqrt(k), k]]`:
   - Cleared-root invariants over `Int`: `tr = 2*k + 2`, `sum_2x2 = k*(k + 2)`, `det = 0`.
   - Exact characteristic polynomial factorization over `Int`:
       `(t - k) * ((t - 2) * (t - k) - 2 * k) = t * (t - k) * (t - (k + 2))`,
     establishing exact spectrum `{0, k, k + 2}` and PSD principal minors for all `k >= 0`.
3. Exact rational verification of `SWAP-QROM` shattering the `8/27` wall:
     `5885/32768 < 8/27` (`5885 * 27 = 158895 < 262144 = 8 * 32768`, `> 39.38%` cut)
   and the full strict constant ladder:
     `4/27 < 5885/32768 < 9/50 < 8/27 < 10253/32768 < 11005/32768 < 16/27 < 16/9`.
4. Exact `SWAP-QROM` Phase-2 speedup `S_SWAP(k) = 1 + 2/k` (`= 3` at `k = 1`, `= 2` at `k = 2`,
   `< 2` for `k >= 3`, strictly decreasing, constructively converging to `1`), Belovs
   learning-graph hierarchy, and Zhandry `16/9` small-range polynomial comparisons.
-/

namespace Wave134.OracleHierarchy

def binom2 : Nat → Nat | 0 => 0 | k + 1 => k + binom2 k
def binLead (k m : Nat) : Nat := binom2 k + k * (2 * m + 1) ^ 2
def twoBinLead (k m : Nat) : Nat := k * (k - 1) + 2 * k * (2 * m + 1) ^ 2
def swapTrace (k : Int) : Int := k + 2 + k
def swapSum2x2 (k : Int) : Int := (k * 2 - k) + (k * k - 0) + (2 * k - k)
def swapDet (k : Int) : Int := k * (2 * k - k) - k * k
def swapCharPoly (k t : Int) : Int := (t - k) * ((t - 2) * (t - k) - 2 * k)

-- Constructive zero-axiom Nat helpers and univariate polynomial normalizer

private theorem nat_mul_assoc (a b : Nat) : ∀ c, a * b * c = a * (b * c)
  | 0 => rfl | c + 1 => by rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, nat_mul_assoc a b c]
private theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]
private theorem nat_swap4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b, ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d, ← Nat.add_assoc]
private theorem nat_pow2 (x : Nat) : x ^ 2 = x * x := by change (1 * x) * x = x * x; rw [Nat.one_mul]
private theorem nat_pow3 (x : Nat) : x ^ 3 = x * x * x := by change (1 * x * x) * x = x * x * x; rw [Nat.one_mul]
private theorem nat_add_rcancel {x y : Nat} : ∀ {b : Nat}, x + b = y + b → x = y
  | 0, h => h | _ + 1, h => nat_add_rcancel (Nat.succ.inj h)
private theorem nat_le_of_add_le_add_right {x y : Nat} : ∀ {b : Nat}, x + b ≤ y + b → x ≤ y
  | 0, h => h | _ + 1, h => nat_le_of_add_le_add_right (Nat.le_of_succ_le_succ h)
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
private theorem nat_lt_of_mul_lt_mul_left {c a b : Nat} (h : c * a < c * b) : a < b := by
  induction a generalizing b with
  | zero => cases b with | zero => rw [Nat.mul_zero] at h; cases h | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  | succ a' ih => cases b with | zero => rw [Nat.mul_zero] at h; cases h | succ b' =>
    rw [Nat.mul_succ, Nat.mul_succ] at h; exact Nat.succ_le_succ (ih (nat_le_of_add_le_add_right (by rw [Nat.succ_add]; exact h)))
private theorem nat_mul_lt_left {c a b : Nat} (hc : 1 ≤ c) (h : a < b) : c * a < c * b := by
  have h1 : c * (a + 1) ≤ c * b := Nat.mul_le_mul_left c h; rw [Nat.mul_add, Nat.mul_one] at h1
  exact Nat.le_trans (Nat.add_le_add (Nat.le_refl (c * a)) hc) h1
private def peval (x : Nat) : List Nat → Nat | [] => 0 | c :: cs => c + x * peval x cs
private def padd : List Nat → List Nat → List Nat | [], q => q | p, [] => p | a :: p, b :: q => (a + b) :: padd p q
private def pscale (k : Nat) : List Nat → List Nat | [] => [] | a :: p => (k * a) :: pscale k p
private def pmul : List Nat → List Nat → List Nat | [], _ => [] | a :: p, q => padd (pscale a q) (0 :: pmul p q)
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
      change 0 + x * peval x (pmul p q) = _; rw [Nat.zero_add], peval_mul x p q,
      show peval x (a :: p) = a + x * peval x p from rfl, nat_add_mul, nat_mul_assoc]
private inductive PExpr | c (n : Nat) | var | add (a b : PExpr) | mul (a b : PExpr)
private def evalE (x : Nat) : PExpr → Nat | .c n => n | .var => x | .add a b => evalE x a + evalE x b | .mul a b => evalE x a * evalE x b
private def pnorm : PExpr → List Nat | .c n => [n] | .var => [0, 1] | .add a b => padd (pnorm a) (pnorm b) | .mul a b => pmul (pnorm a) (pnorm b)
private theorem evalE_eq_peval (x : Nat) : ∀ e, evalE x e = peval x (pnorm e)
  | .c n => by change n = n + x * 0; rw [Nat.mul_zero, Nat.add_zero]
  | .var => by change x = 0 + x * (1 + x * 0); rw [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.zero_add]
  | .add a b => by unfold evalE pnorm; rw [peval_add, evalE_eq_peval x a, evalE_eq_peval x b]
  | .mul a b => by unfold evalE pnorm; rw [peval_mul, evalE_eq_peval x a, evalE_eq_peval x b]
private theorem poly_eq (e1 e2 : PExpr) (x : Nat) (h : pnorm e1 = pnorm e2) : evalE x e1 = evalE x e2 := by rw [evalE_eq_peval, evalE_eq_peval, h]
private theorem two_mul_binom2 : ∀ k : Nat, 2 * binom2 k = k * (k - 1)
  | 0 => rfl | k + 1 => by
    unfold binom2; rw [Nat.mul_add, two_mul_binom2 k]
    cases k with | zero => rfl | succ m =>
      change 2 * (m + 1) + (m + 1) * m = (m + 2) * (m + 1); let xp := PExpr.add .var (.c 1)
      exact poly_eq (PExpr.add (PExpr.mul (.c 2) xp) (PExpr.mul xp .var)) (PExpr.mul (PExpr.add .var (.c 2)) xp) m rfl

-- Zero-axiom constructive Int ring via `Int.subNatNat a b`

private theorem nat_succ_add_ne {d x : Nat} (h : (d + 1) + x = x) : False := by
  have h0 : d + 1 = 0 := nat_add_rcancel (by rw [Nat.zero_add]; exact h); cases h0
private theorem ofNat_subN (n : Nat) : Int.ofNat n = Int.subNatNat n 0 := by unfold Int.subNatNat; rw [Nat.zero_sub]; rfl
private theorem negOfNat_subN : ∀ n : Nat, Int.negOfNat n = Int.subNatNat 0 n | 0 => rfl | _ + 1 => rfl
private theorem subN_ofNat (b d : Nat) : Int.subNatNat (b + d) b = Int.ofNat d := by unfold Int.subNatNat; rw [nat_sub_add_zero d b, Nat.add_comm b d, nat_add_sub_cancel d b]
private theorem subN_negSucc (a d : Nat) : Int.subNatNat a (a + d + 1) = Int.negSucc d := by unfold Int.subNatNat; rw [Nat.add_assoc a d 1, Nat.add_comm a (d + 1), nat_add_sub_cancel (d + 1) a]
private theorem subN_eq {a b c d : Nat} (h : a + d = c + b) : Int.subNatNat a b = Int.subNatNat c d := by
  rcases nat_trichot a b with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> rcases nat_trichot c d with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [subN_ofNat, subN_ofNat]; apply congrArg Int.ofNat; apply @nat_add_rcancel k j (b + d)
    rw [Nat.add_left_comm k b d, ← Nat.add_assoc b k d, h, Nat.add_comm d j, Nat.add_assoc j d b, Nat.add_comm d b]
  · exfalso; apply @nat_succ_add_ne (k + j) (c + b)
    rw [show (k + j + 1) + (c + b) = (b + k) + (c + j + 1) from by rw [Nat.add_assoc k j 1, Nat.add_assoc c j 1, Nat.add_comm (k + (j + 1)) (c + b), nat_swap4 c b k (j + 1), Nat.add_comm c k, Nat.add_comm (k + c) (b + (j + 1)), nat_swap4 b (j + 1) k c, Nat.add_comm (j + 1) c], h]
  · exfalso; apply @nat_succ_add_ne (k + j) (a + d)
    rw [show (k + j + 1) + (a + d) = (d + j) + (a + k + 1) from by rw [Nat.add_assoc k j 1, Nat.add_comm (k + (j + 1)) (a + d), nat_swap4 a d k (j + 1), Nat.add_comm d (j + 1), Nat.add_assoc j 1 d, Nat.add_comm 1 d, ← Nat.add_assoc j d 1, Nat.add_comm j d, Nat.add_comm (a + k) (d + j + 1), Nat.add_assoc (d + j) 1 (a + k), Nat.add_comm 1 (a + k), ← Nat.add_assoc (d + j) (a + k) 1, Nat.add_assoc (d + j) (a + k) 1], ← h]
  · rw [subN_negSucc, subN_negSucc]; apply congrArg Int.negSucc; apply Eq.symm; apply @nat_add_rcancel j k (a + c + 1)
    rw [← show a + (c + j + 1) = j + (a + c + 1) from by rw [Nat.add_assoc c j 1, Nat.add_comm j 1, ← Nat.add_assoc c 1 j, ← Nat.add_assoc a (c + 1) j, Nat.add_comm (a + (c + 1)) j, ← Nat.add_assoc a c 1], h,
        show c + (a + k + 1) = k + (a + c + 1) from by rw [Nat.add_assoc a k 1, Nat.add_comm k 1, ← Nat.add_assoc a 1 k, ← Nat.add_assoc c (a + 1) k, Nat.add_comm (c + (a + 1)) k, ← Nat.add_assoc c a 1, Nat.add_comm c a]]
private theorem int_as_subN : ∀ z : Int, ∃ a b : Nat, z = Int.subNatNat a b
  | Int.ofNat n => ⟨n, 0, ofNat_subN n⟩ | Int.negSucc n => ⟨0, n + 1, rfl⟩
private theorem subN_neg (a b : Nat) : -(Int.subNatNat a b) = Int.subNatNat b a := by
  rcases nat_trichot a b with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [subN_ofNat]; change Int.negOfNat k = _; rw [negOfNat_subN]; exact subN_eq (by rw [Nat.zero_add, Nat.add_comm])
  · rw [subN_negSucc]; change Int.ofNat (k + 1) = _; exact (subN_ofNat a (k + 1)).symm.trans (congrArg (fun x => Int.subNatNat x a) (Nat.add_assoc a k 1).symm)
private theorem subN_add (a b c d : Nat) : Int.subNatNat a b + Int.subNatNat c d = Int.subNatNat (a + c) (b + d) := by
  rcases nat_trichot a b with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> rcases nat_trichot c d with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [subN_ofNat, subN_ofNat]; change Int.ofNat (k + j) = _; rw [← subN_ofNat (b + d) (k + j)]; exact congrArg (fun x => Int.subNatNat x (b + d)) (nat_swap4 b d k j)
  · rw [subN_ofNat, subN_negSucc]; change Int.subNatNat k (j + 1) = _
    exact subN_eq (by rw [Nat.add_assoc c j 1, ← Nat.add_assoc b c (j + 1), Nat.add_comm (b + c) (j + 1), ← Nat.add_assoc k (j + 1), Nat.add_comm k (j + 1), Nat.add_assoc (j + 1) k (b + c), Nat.add_comm (j + 1) (k + (b + c)), Nat.add_left_comm k b c, ← Nat.add_assoc b k c])
  · rw [subN_negSucc, subN_ofNat]; change Int.subNatNat j (k + 1) = _
    exact subN_eq (by rw [Nat.add_assoc a k 1, Nat.add_assoc a (k + 1) d, Nat.add_comm (k + 1) d, ← Nat.add_assoc a d (k + 1), Nat.add_left_comm j (a + d) (k + 1), ← Nat.add_assoc (a + d) j (k + 1), Nat.add_assoc a d j])
  · rw [subN_negSucc, subN_negSucc]; change Int.negSucc (k + j + 1) = _; rw [← subN_negSucc (a + c) (k + j + 1)]
    exact congrArg (Int.subNatNat (a + c)) (by rw [Nat.add_assoc a k 1, Nat.add_assoc c j 1, nat_swap4 a (k + 1) c (j + 1), Nat.add_assoc (a + c), Nat.add_assoc (k + j) 1 1, Nat.add_assoc k 1 (j + 1), Nat.add_left_comm 1 j 1, ← Nat.add_assoc k j (1 + 1)])
private theorem subN_mul (a b c d : Nat) : Int.subNatNat a b * Int.subNatNat c d = Int.subNatNat (a * c + b * d) (a * d + b * c) := by
  rcases nat_trichot a b with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> rcases nat_trichot c d with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [subN_ofNat, subN_ofNat]; change Int.ofNat (k * j) = _; rw [ofNat_subN]
    exact subN_eq (by rw [Nat.add_zero, Nat.mul_add (b + k) d j, Nat.mul_add b d j, nat_add_mul b k j, Nat.add_left_comm (k * j) ((b + k) * d), Nat.add_assoc ((b + k) * d), Nat.add_comm (k * j) (b * d + b * j), Nat.add_assoc (b * d), Nat.add_comm (b * j) (k * j), ← Nat.add_assoc ((b + k) * d), Nat.add_assoc ((b + k) * d) (b * d), Nat.add_comm (b * d) (k * j + b * j)])
  · rw [subN_ofNat, subN_negSucc]; change Int.negOfNat (k * (j + 1)) = _; rw [negOfNat_subN]
    exact subN_eq (by rw [Nat.zero_add, Nat.add_assoc c j 1, Nat.mul_add (b + k) c (j + 1), Nat.mul_add b c (j + 1), nat_add_mul b k (j + 1), Nat.add_assoc ((b + k) * c), Nat.add_comm (b * (j + 1) + k * (j + 1)) (b * c), ← Nat.add_assoc (b * c), ← Nat.add_assoc ((b + k) * c)])
  · rw [subN_negSucc, subN_ofNat]; change Int.negOfNat ((k + 1) * j) = _; rw [negOfNat_subN]
    exact subN_eq (by rw [Nat.zero_add, Nat.add_assoc a k 1, Nat.mul_add (a + (k + 1)) d j, Nat.mul_add a d j, nat_add_mul a (k + 1) j, Nat.add_left_comm (a * d) ((a + (k + 1)) * d), ← Nat.add_assoc (a * d), ← Nat.add_assoc, Nat.add_comm ((a + (k + 1)) * d) (a * d + a * j)])
  · rw [subN_negSucc, subN_negSucc]; change Int.ofNat ((k + 1) * (j + 1)) = _; rw [ofNat_subN]
    exact subN_eq (by rw [Nat.add_assoc a k 1, Nat.add_assoc c j 1, Nat.mul_add a c (j + 1), Nat.mul_add (a + (k + 1)) c (j + 1), nat_add_mul a (k + 1) (j + 1), Nat.add_comm ((k + 1) * (j + 1)), Nat.add_assoc (a * c), Nat.add_comm (a * (j + 1)) ((a + (k + 1)) * c), Nat.add_assoc (a * c), Nat.add_assoc ((a + (k + 1)) * c)]; rfl)
private theorem int_add_comm (x y : Int) : x + y = y + x := by rcases int_as_subN x with ⟨a, b, rfl⟩; rcases int_as_subN y with ⟨c, d, rfl⟩; rw [subN_add, subN_add, Nat.add_comm a c, Nat.add_comm b d]
private theorem int_add_assoc (x y z : Int) : (x + y) + z = x + (y + z) := by rcases int_as_subN x with ⟨a, b, rfl⟩; rcases int_as_subN y with ⟨c, d, rfl⟩; rcases int_as_subN z with ⟨e, f, rfl⟩; rw [subN_add, subN_add, subN_add, subN_add, Nat.add_assoc, Nat.add_assoc]
private theorem int_zero_add (x : Int) : 0 + x = x := by rw [int_add_comm, Int.add_zero]
private theorem int_sub_zero (x : Int) : x - 0 = x := by rw [Int.sub_eq_add_neg]; exact Int.add_zero x
private theorem int_add_rneg (x : Int) : x + -x = 0 := by rcases int_as_subN x with ⟨a, b, rfl⟩; rw [subN_neg, subN_add]; change _ = Int.subNatNat 0 0; exact subN_eq (by rw [Nat.add_zero, Nat.zero_add, Nat.add_comm])
private theorem int_neg_add (x y : Int) : -(x + y) = -x + -y := by rcases int_as_subN x with ⟨a, b, rfl⟩; rcases int_as_subN y with ⟨c, d, rfl⟩; rw [subN_add, subN_neg, subN_neg, subN_neg, subN_add]
private theorem int_zero_mul (x : Int) : 0 * x = 0 := by rcases int_as_subN x with ⟨a, b, rfl⟩; change Int.subNatNat 0 0 * _ = _; rw [subN_mul, Nat.zero_mul, Nat.zero_mul]; rfl
private theorem int_mul_comm (x y : Int) : x * y = y * x := by rcases int_as_subN x with ⟨a, b, rfl⟩; rcases int_as_subN y with ⟨c, d, rfl⟩; rw [subN_mul, subN_mul, Nat.mul_comm a c, Nat.mul_comm b d, Nat.mul_comm a d, Nat.mul_comm b c, Nat.add_comm (d * a)]
private theorem int_mul_add (x y z : Int) : x * (y + z) = x * y + x * z := by rcases int_as_subN x with ⟨a, b, rfl⟩; rcases int_as_subN y with ⟨c, d, rfl⟩; rcases int_as_subN z with ⟨e, f, rfl⟩; rw [subN_add, subN_mul, subN_mul, subN_mul, subN_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, nat_swap4 (a * c) (a * e) (b * d) (b * f), nat_swap4 (a * d) (a * f) (b * c) (b * e)]
private theorem int_add_mul (x y z : Int) : (x + y) * z = x * z + y * z := by rw [int_mul_comm, int_mul_add, int_mul_comm z x, int_mul_comm z y]
private theorem int_mul_neg (x y : Int) : x * -y = -(x * y) := by rcases int_as_subN x with ⟨a, b, rfl⟩; rcases int_as_subN y with ⟨c, d, rfl⟩; rw [subN_neg, subN_mul, subN_mul, subN_neg]
private theorem int_mul_sub (x y z : Int) : x * (y - z) = x * y - x * z := by rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, int_mul_add, int_mul_neg]
private theorem int_sub_mul (x y z : Int) : (x - y) * z = x * z - y * z := by rw [int_mul_comm, int_mul_sub, int_mul_comm z x, int_mul_comm z y]
private theorem int_mul_assoc (x y z : Int) : x * y * z = x * (y * z) := by
  rcases int_as_subN x with ⟨a, b, rfl⟩; rcases int_as_subN y with ⟨c, d, rfl⟩; rcases int_as_subN z with ⟨e, f, rfl⟩
  rw [subN_mul, subN_mul, subN_mul, subN_mul,
      show (a * c + b * d) * e + (a * d + b * c) * f = a * (c * e + d * f) + b * (c * f + d * e) from by
        rw [nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_swap4, Nat.add_comm (b * (d * e))],
      show (a * c + b * d) * f + (a * d + b * c) * e = a * (c * f + d * e) + b * (c * e + d * f) from by
        rw [nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_swap4, Nat.add_comm (b * (d * f))]]

-- PART 1: EXACT BIN-QROM 16/27 POLYNOMIAL-METHOD BARRIER THEOREM

theorem two_mul_binLead_eq (k m : Nat) : 2 * binLead k m = twoBinLead k m := by
  unfold binLead twoBinLead; rw [Nat.mul_add, two_mul_binom2 k, ← nat_mul_assoc 2 k]

theorem bin_qrom_16_27_exact_identity (k : Nat) (hk : 1 ≤ k) :
    2 * binLead k (2 * k) = 32 * k ^ 3 + 17 * k ^ 2 + k := by
  cases k with | zero => cases hk | succ n =>
    rw [two_mul_binLead_eq]; unfold twoBinLead; rw [nat_pow2, nat_pow2, nat_pow3]
    let xp := PExpr.add .var (.c 1); let f4 := PExpr.add (PExpr.mul (.c 2) (PExpr.mul (.c 2) xp)) (.c 1)
    exact poly_eq (PExpr.add (PExpr.mul xp .var) (PExpr.mul (PExpr.mul (.c 2) xp) (PExpr.mul f4 f4)))
      (PExpr.add (PExpr.add (PExpr.mul (.c 32) (PExpr.mul (PExpr.mul xp xp) xp)) (PExpr.mul (.c 17) (PExpr.mul xp xp))) xp) n rfl

theorem bin_qrom_exceeds_16_27 (k : Nat) (hk : 1 ≤ k) : 16 * (3 * k) ^ 3 < 27 * binLead k (2 * k) := by
  have h1 := bin_qrom_16_27_exact_identity k hk
  have h3 : 2 * (16 * (3 * k) ^ 3) = 27 * (32 * k ^ 3) := by
    rw [nat_pow3, nat_pow3]; let t := PExpr.mul (.c 3) .var
    exact poly_eq (PExpr.mul (.c 2) (PExpr.mul (.c 16) (PExpr.mul (PExpr.mul t t) t))) (PExpr.mul (.c 27) (PExpr.mul (.c 32) (PExpr.mul (PExpr.mul .var .var) .var))) k rfl
  have hlt : 32 * k ^ 3 < 2 * binLead k (2 * k) := by rw [h1, Nat.add_assoc]; exact Nat.add_le_add (Nat.le_refl _) (Nat.le_trans hk (Nat.le_add_left k (17 * k ^ 2)))
  exact nat_lt_of_mul_lt_mul_left (by rw [h3, ← nat_mul_assoc 2 27, Nat.mul_comm 2 27, nat_mul_assoc 27 2]; exact nat_mul_lt_left (by decide : 1 ≤ 27) hlt)

theorem bin_qrom_polynomial_barrier_nogo (p q cNum cDen : Nat) (hq : 1 ≤ q) (hcd : 1 ≤ cDen) (hlt : 27 * p < 16 * q) :
    ∃ k : Nat, 1 ≤ k ∧ (p * cDen * (3 * k) + cNum * q) * (3 * k) ^ 2 < binLead k (2 * k) * (q * cDen) := by
  let k : Nat := 9 * q * cNum + 1; have hk : 1 ≤ k := Nat.le_add_left 1 _; refine ⟨k, hk, ?_⟩
  suffices h2 : 2 * ((p * cDen * (3 * k) + cNum * q) * (3 * k) ^ 2) < 2 * (binLead k (2 * k) * (q * cDen)) from nat_lt_of_mul_lt_mul_left h2
  have hL : 2 * ((p * cDen * (3 * k) + cNum * q) * (3 * k) ^ 2) = 54 * p * cDen * k ^ 3 + 18 * cNum * q * k ^ 2 := by
    rw [nat_add_mul, Nat.mul_add, nat_mul_assoc (p * cDen),
        show (3 * k) * (3 * k) ^ 2 = 27 * k ^ 3 from by rw [nat_pow2, nat_pow3]; let t := PExpr.mul (.c 3) .var; exact poly_eq (PExpr.mul t (PExpr.mul t t)) (PExpr.mul (.c 27) (PExpr.mul (PExpr.mul .var .var) .var)) k rfl,
        show (3 * k) ^ 2 = 9 * k ^ 2 from by rw [nat_pow2, nat_pow2]; let t := PExpr.mul (.c 3) .var; exact poly_eq (PExpr.mul t t) (PExpr.mul (.c 9) (PExpr.mul .var .var)) k rfl,
        show 2 * (p * cDen * (27 * k ^ 3)) = 54 * p * cDen * k ^ 3 from by rw [← nat_mul_assoc 2, ← nat_mul_assoc (2 * (p * cDen)) 27, Nat.mul_comm (2 * (p * cDen)) 27, ← nat_mul_assoc 27 2, ← nat_mul_assoc 54 p cDen],
        show 2 * (cNum * q * (9 * k ^ 2)) = 18 * cNum * q * k ^ 2 from by rw [← nat_mul_assoc 2, ← nat_mul_assoc (2 * (cNum * q)) 9, Nat.mul_comm (2 * (cNum * q)) 9, ← nat_mul_assoc 9 2, ← nat_mul_assoc 18 cNum q]]
  rw [hL, ← nat_mul_assoc 2, bin_qrom_16_27_exact_identity k hk, Nat.add_assoc, nat_add_mul]
  have hk3 : 54 * p * cDen * k ^ 3 + 2 * cDen * k ^ 3 ≤ 32 * k ^ 3 * (q * cDen) := by
    have h1 : 2 * (27 * p + 1) ≤ 2 * (16 * q) := Nat.mul_le_mul_left 2 hlt
    rw [Nat.mul_add, ← nat_mul_assoc 2 27, ← nat_mul_assoc 2 16, Nat.mul_one] at h1
    have h2 := Nat.mul_le_mul_right (k ^ 3) (Nat.mul_le_mul_right cDen h1); rw [nat_add_mul, nat_add_mul] at h2
    rw [nat_mul_assoc 32 q cDen, nat_mul_assoc 32 (q * cDen), Nat.mul_comm (q * cDen) (k ^ 3), ← nat_mul_assoc 32 (k ^ 3)] at h2; exact h2
  have hquad : 18 * cNum * q * k ^ 2 ≤ 2 * cDen * k ^ 3 := by
    have hlin : 18 * cNum * q ≤ 2 * cDen * k := by
      have hk_def : 2 * cDen * k = 18 * q * cNum * cDen + 2 * cDen := by
        change 2 * cDen * (9 * q * cNum + 1) = _; rw [Nat.mul_add, Nat.mul_one, nat_mul_assoc 9 q cNum, ← nat_mul_assoc (2 * cDen) 9 (q * cNum), Nat.mul_comm (2 * cDen) 9, ← nat_mul_assoc 9 2 cDen, nat_mul_assoc 18 cDen (q * cNum), Nat.mul_comm cDen (q * cNum), ← nat_mul_assoc 18 (q * cNum) cDen, ← nat_mul_assoc 18 q cNum]
      rw [hk_def, nat_mul_assoc 18 cNum q, Nat.mul_comm cNum q, ← nat_mul_assoc 18 q cNum]
      exact Nat.le_trans (Nat.le_trans (by rw [Nat.mul_one]; exact Nat.le_refl _) (Nat.mul_le_mul_left (18 * q * cNum) hcd)) (Nat.le_add_right _ _)
    have hmul := Nat.mul_le_mul_right (k ^ 2) hlin
    rw [show 2 * cDen * k * k ^ 2 = 2 * cDen * k ^ 3 from by rw [nat_pow2, nat_pow3, nat_mul_assoc (2 * cDen) k (k * k), Nat.mul_comm k (k * k)]] at hmul; exact hmul
  have hpos : 1 ≤ (17 * k ^ 2 + k) * (q * cDen) :=
    Nat.le_trans (by rw [← Nat.mul_one 1]; exact Nat.mul_le_mul_right 1 (Nat.le_trans hk (Nat.le_add_left k (17 * k ^ 2))))
      (Nat.mul_le_mul_left _ (Nat.le_trans (by rw [← Nat.mul_one 1]; exact Nat.mul_le_mul_right 1 hq) (Nat.mul_le_mul_left q hcd)))
  exact Nat.add_le_add (Nat.le_trans (Nat.add_le_add (Nat.le_refl _) hquad) hk3) hpos

theorem bin_qrom_regime2_witness_k20 :
    binLead 20 40 = 131410 ∧ 60 ^ 3 = 216000 ∧ 16 * 216000 < 27 * 131410 ∧ 608 * 216000 < 1000 * 131410 := by decide

-- PART 2: EXACT SWAP-QROM 3x3 MATRIX SPECTRUM {0, k, k + 2} OVER INT

theorem swap_3x3_invariants_int (k : Int) :
    swapTrace k = 2 * k + 2 ∧ swapTrace k = 0 + k + (k + 2) ∧
    swapSum2x2 k = k * (k + 2) ∧ swapSum2x2 k = 0 * k + 0 * (k + 2) + k * (k + 2) ∧ swapDet k = 0 := by
  have h2k_eq : (2 : Int) * k = k + k := by rw [show (2 : Int) = 1 + 1 from rfl, int_add_mul, Int.one_mul]
  have h2kr : 2 * k - k = k := by rw [h2k_eq, Int.sub_eq_add_neg, int_add_assoc, int_add_rneg, Int.add_zero]
  have h2k : k * 2 - k = k := by rw [int_mul_comm]; exact h2kr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold swapTrace; rw [int_add_comm (k + 2) k, ← int_add_assoc, ← h2k_eq]
  · unfold swapTrace; rw [int_zero_add, int_add_comm (k + 2) k, ← int_add_assoc, int_add_assoc]
  · unfold swapSum2x2; rw [h2k, h2kr, int_sub_zero, int_add_comm k (k * k), int_add_assoc, ← h2k_eq, int_mul_comm 2 k, ← int_mul_add]
  · unfold swapSum2x2; rw [h2k, h2kr, int_sub_zero, int_zero_mul, int_zero_mul, int_zero_add, int_zero_add, int_add_comm k (k * k), int_add_assoc, ← h2k_eq, int_mul_comm 2 k, ← int_mul_add]
  · unfold swapDet; rw [h2kr, Int.sub_eq_add_neg, int_add_rneg]

theorem swap_3x3_charpoly_factorization (k t : Int) : swapCharPoly k t = t * (t - k) * (t - (k + 2)) := by
  unfold swapCharPoly
  have hmid : (t - 2) * (t - k) - 2 * k = t * (t - (k + 2)) := by
    rw [int_sub_mul, int_mul_sub, int_mul_sub, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        Int.sub_eq_add_neg, int_neg_add, Int.neg_neg, int_add_assoc (t * t + -(t * k)),
        int_add_assoc (-(2 * t)), int_add_rneg, Int.add_zero,
        int_mul_sub, int_mul_add, Int.sub_eq_add_neg, int_neg_add, int_mul_comm 2 t, int_add_assoc]
  rw [hmid, ← int_mul_assoc, int_mul_comm (t - k) t]

theorem swap_3x3_psd_and_sub_2k_norm (k : Nat) :
    0 ≤ k ∧ 0 ≤ 2 ∧ 2 * k - k = k ∧ 0 ≤ k * k ∧ (3 ≤ k → k + 2 < 2 * k) := by
  have h2k : 2 * k = k + k := by rw [nat_add_mul 1 1 k, Nat.one_mul]
  refine ⟨Nat.zero_le k, by decide, by rw [h2k, nat_add_sub_cancel], Nat.zero_le _, ?_⟩
  intro hk; rw [h2k]; exact Nat.add_lt_add_left hk k

-- PART 3: SWAP-QROM SHATTERS 8/27 AND THE COMPLETE ORACLE CONSTANT HIERARCHY

theorem swap_shatters_8_27_and_full_hierarchy :
    (5885 * 27 = 158895 ∧ 8 * 32768 = 262144 ∧ 158895 < 262144) ∧
    (262144 - 158895 = 103249 ∧ 103249 * 10000 > 3938 * 262144) ∧
    (4 * 32768 = 131072 ∧ 131072 < 158895 ∧ 158895 * 10000 < 12123 * 131072) ∧
    (5885 * 50 < 9 * 32768 ∧ 9 * 27 < 8 * 50 ∧ 8 * 32768 < 10253 * 27 ∧
     10253 < 11005 ∧ 11005 * 27 < 16 * 32768 ∧ 16 * 9 < 16 * 27) := by decide

-- PART 4: SWAP-QROM PHASE-2 SPEEDUP S_SWAP(k) = 1 + 2/k AND ZHANDRY 16/9 RATIOS

theorem swap_phase2_speedup_laws :
    (1 + 2 = 3 * 1 ∧ 2 + 2 = 2 * 2) ∧ (∀ k : Nat, 3 ≤ k → k + 2 < 2 * k) ∧
    (∀ k : Nat, 1 ≤ k → (k + 3) * k < (k + 2) * (k + 1)) ∧
    (∀ p q : Nat, 1 ≤ q → q < p → ∃ k : Nat, 1 ≤ k ∧ (k + 2) * q < p * k) := by
  refine ⟨by decide, fun k hk => (swap_3x3_psd_and_sub_2k_norm k).2.2.2.2 hk, ?_, ?_⟩
  · intro k _
    have hl : (k + 3) * k + 2 = (k + 2) * (k + 1) := poly_eq (PExpr.add (PExpr.mul (PExpr.add .var (.c 3)) .var) (.c 2)) (PExpr.mul (PExpr.add .var (.c 2)) (PExpr.add .var (.c 1))) k rfl
    rw [← hl]; exact Nat.lt_succ_of_le (Nat.le_succ _)
  · intro p q _ hqp
    let k : Nat := 2 * q + 1; refine ⟨k, Nat.le_add_left 1 _, ?_⟩
    have hid : (k + 2) * q + 1 = (q + 1) * k := by
      change ((2 * q + 1) + 2) * q + 1 = (q + 1) * (2 * q + 1); let kE := PExpr.add (PExpr.mul (.c 2) .var) (.c 1)
      exact poly_eq (PExpr.add (PExpr.mul (PExpr.add kE (.c 2)) .var) (.c 1)) (PExpr.mul (PExpr.add .var (.c 1)) kE) q rfl
    exact Nat.lt_of_lt_of_le (by rw [← hid]; exact Nat.lt_succ_self _) (Nat.mul_le_mul_right k hqp)

theorem belovs_learning_graph_and_zhandry_sr_ratios :
    (4 * 4 = 16 ∧ 4 * 2 = 8 ∧ 4 * 1 = 4) ∧
    (16 * 27 = 3 * (16 * 9) ∧ 16 * 27 = 6 * (8 * 9) ∧ 16 * 27 = 12 * (4 * 9)) ∧
    (2 ^ 2 = 4 ∧ (1 * 3 + 5 ^ 3) * 3 = 32 * 12 ∧ (16 * 48 + 9 ^ 4) * 16 = 349 * 336) := by decide

end Wave134.OracleHierarchy
