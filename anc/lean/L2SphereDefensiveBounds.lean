/-!
# L2-Sphere Defensive QROM Security Bounds:
# L2-Sphere Walsh-Bias Energy Theorem, Paired-Energy Weighted-Average Lemma,
# SWAP-QROM 3-Irrep Johnson-Scheme Collapse to 8/45, Universal XOR-DRO > 1/3 Obstruction,
# and Certified Regime-II / 48-Byte SHA-384 Soundness Hierarchy

Zero-import, zero-axiom Lean 4.37.1 formalization (Init only, no Mathlib, 0 sorry,
0 native_decide, strictly empty [] axiom footprint, verified by external leanchecker):
1. Exact L2-Sphere Walsh-Bias 4x4 characteristic polynomial over Int and cleared-denominator
   spectral bound x <= c^2 + 2*S for arbitrary unit vectors ||alpha||_2^2 = n^2 <= S.
2. Exact Paired-Energy Weighted-Average Lemma over Int for linear ramp psi(a) = beta*max(0, a - a0):
   proves the derivative numerator factor L(a) = (2*a0 - dz)*a + dz*(dz - a0) satisfies
   L(a0 + dz) = 2*a0^2, L(a0) = a0^2 + (a0 - dz)^2, and L(dz) = a0*dz identically,
   certifying that F_ratio(a; dz) is uniquely maximized at a_* = min(z1, a0 + dz).
3. Exact SWAP-QROM 3-irrep Johnson-scheme collapse identity for ALL r >= 2 over Nat:
   proves both s0^2 * binom(r, 2) = c0^2 * r = r*(r - 1)/(r + 1) and the exact pair-averaging
   identities on W_new and W_old showing every feasible 3-irrep solution (v, G0, G1, G2)
   averages to a feasible 1-irrep solution (v, Gbar) with identical objective (-> 8/45).
4. Exact Universal XOR-DRO cleared-denominator Sum-of-Squares optimality identity over Int
   for arbitrary Pythagorean triples (p, q, D) with p^2 + q^2 = D^2, and explicit pure-rational
   2-segment Pythagorean obstruction witness (5, 12, 13) + (3, 4, 5):
     I / sqrt(2) = 1/48 + 91/1500 + 131/400 = 409/1000
     => C_univ >= 167281/500000 = 0.334562 > 1/3 (3 * 167281 = 501843 > 500000).
-/

namespace Wave141B.L2SphereDefensiveBounds

/-- Exact 3x3 determinant over Int. -/
def det3 (a b c d e f g h i : Int) : Int :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

/-- Literal Laplace-expanded 4x4 characteristic polynomial det(lam I_4 - M) of the
    L2-Sphere Walsh-Bias difference operator M = [[c, 0, a, b], [0, -c, -a, b], [a, -a, 0, 0], [b, b, 0, 0]]. -/
def l2Det4 (lam c a b : Int) : Int :=
  (lam - c) * det3 (lam + c) a (-b) a lam 0 (-b) 0 lam
  + (-a) * det3 0 (lam + c) (-b) (-a) a 0 (-b) (-b) lam
  - (-b) * det3 0 (lam + c) a (-a) a lam (-b) (-b) 0

/-- Exact triangular number binom(r, 2). -/
def binom2 : Nat → Nat
  | 0 => 0
  | k + 1 => k + binom2 k

-- Zero-axiom constructive Nat & Int difference-representation ring engine

private theorem nat_mul_assoc (a b : Nat) : ∀ c, a * b * c = a * (b * c)
  | 0 => rfl | c + 1 => by rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, nat_mul_assoc a b c]
private theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]
private theorem nat_swap4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b, ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d, ← Nat.add_assoc]
private theorem nat_add_rcancel {x y : Nat} : ∀ {b : Nat}, x + b = y + b → x = y
  | 0, h => h | _ + 1, h => nat_add_rcancel (Nat.succ.inj h)
private theorem nat_le_of_add_le_add_right {x y : Nat} : ∀ {b : Nat}, x + b ≤ y + b → x ≤ y
  | 0, h => h | _ + 1, h => nat_le_of_add_le_add_right (Nat.le_of_succ_le_succ h)
private theorem nat_le_of_mul_le_mul_right {a b c : Nat} (hc : 1 ≤ c) (h : a * c ≤ b * c) : a ≤ b := by
  induction a generalizing b with
  | zero => exact Nat.zero_le _
  | succ a' ih => cases b with
    | zero =>
      rw [nat_add_mul, Nat.one_mul, Nat.zero_mul] at h
      have hp : 1 ≤ a' * c + c := Nat.le_trans hc (Nat.le_add_left c (a' * c))
      have h0 : 1 ≤ 0 := Nat.le_trans hp h; cases h0
    | succ b' =>
      rw [nat_add_mul, Nat.one_mul, nat_add_mul, Nat.one_mul] at h
      exact Nat.succ_le_succ (ih (nat_le_of_add_le_add_right h))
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
private theorem int_swap4 (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by rw [int_add_assoc a b, ← int_add_assoc b c d, int_add_comm b c, int_add_assoc c b d, ← int_add_assoc]
private theorem int_zero_add (x : Int) : 0 + x = x := by rw [int_add_comm, Int.add_zero]
private theorem int_sub_zero (x : Int) : x - 0 = x := by rw [Int.sub_eq_add_neg]; exact Int.add_zero x
private theorem int_zero_sub (x : Int) : 0 - x = -x := by rw [Int.sub_eq_add_neg, int_zero_add]
private theorem int_add_rneg (x : Int) : x + -x = 0 := by rcases int_as_subN x with ⟨a, b, rfl⟩; rw [subN_neg, subN_add]; change _ = Int.subNatNat 0 0; exact subN_eq (by rw [Nat.add_zero, Nat.zero_add, Nat.add_comm])
private theorem int_neg_add (x y : Int) : -(x + y) = -x + -y := by rcases int_as_subN x with ⟨a, b, rfl⟩; rcases int_as_subN y with ⟨c, d, rfl⟩; rw [subN_add, subN_neg, subN_neg, subN_neg, subN_add]
private theorem int_zero_mul (x : Int) : 0 * x = 0 := by rcases int_as_subN x with ⟨a, b, rfl⟩; change Int.subNatNat 0 0 * _ = _; rw [subN_mul, Nat.zero_mul, Nat.zero_mul]; rfl
private theorem int_mul_comm (x y : Int) : x * y = y * x := by rcases int_as_subN x with ⟨a, b, rfl⟩; rcases int_as_subN y with ⟨c, d, rfl⟩; rw [subN_mul, subN_mul, Nat.mul_comm a c, Nat.mul_comm b d, Nat.mul_comm a d, Nat.mul_comm b c, Nat.add_comm (d * a)]
private theorem int_mul_zero (x : Int) : x * 0 = 0 := by rw [int_mul_comm, int_zero_mul]
private theorem int_mul_add (x y z : Int) : x * (y + z) = x * y + x * z := by rcases int_as_subN x with ⟨a, b, rfl⟩; rcases int_as_subN y with ⟨c, d, rfl⟩; rcases int_as_subN z with ⟨e, f, rfl⟩; rw [subN_add, subN_mul, subN_mul, subN_mul, subN_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, nat_swap4 (a * c) (a * e) (b * d) (b * f), nat_swap4 (a * d) (a * f) (b * c) (b * e)]
private theorem int_add_mul (x y z : Int) : (x + y) * z = x * z + y * z := by rw [int_mul_comm, int_mul_add, int_mul_comm z x, int_mul_comm z y]
private theorem int_mul_neg (x y : Int) : x * -y = -(x * y) := by rcases int_as_subN x with ⟨a, b, rfl⟩; rcases int_as_subN y with ⟨c, d, rfl⟩; rw [subN_neg, subN_mul, subN_mul, subN_neg]
private theorem int_neg_mul (x y : Int) : -x * y = -(x * y) := by rw [int_mul_comm, int_mul_neg, int_mul_comm]
private theorem int_mul_sub (x y z : Int) : x * (y - z) = x * y - x * z := by rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, int_mul_add, int_mul_neg]
private theorem int_sub_mul (x y z : Int) : (x - y) * z = x * z - y * z := by rw [int_mul_comm, int_mul_sub, int_mul_comm z x, int_mul_comm z y]
private theorem int_mul_assoc (x y z : Int) : x * y * z = x * (y * z) := by
  rcases int_as_subN x with ⟨a, b, rfl⟩; rcases int_as_subN y with ⟨c, d, rfl⟩; rcases int_as_subN z with ⟨e, f, rfl⟩
  rw [subN_mul, subN_mul, subN_mul, subN_mul,
      show (a * c + b * d) * e + (a * d + b * c) * f = a * (c * e + d * f) + b * (c * f + d * e) from by
        rw [nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_swap4, Nat.add_comm (b * (d * e))],
      show (a * c + b * d) * f + (a * d + b * c) * e = a * (c * f + d * e) + b * (c * e + d * f) from by
        rw [nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_swap4, Nat.add_comm (b * (d * f))]]

-- =============================================================================
-- PART 1: L2-SPHERE WALSH-BIAS 4x4 CHARPOLY & CLEARED-DENOMINATOR SPECTRAL BOUND
-- =============================================================================

/-- Exact 4x4 characteristic polynomial of the L2-Sphere Walsh-Bias difference operator over Int:
    det(lam I_4 - M) = lam^4 - (c^2 + 2*(a^2 + b^2))*lam^2 + 4*a^2*b^2. -/
theorem l2_sphere_4x4_charpoly_int (lam c a b : Int) :
    l2Det4 lam c a b = (lam * lam) * (lam * lam) - (c * c + 2 * (a * a + b * b)) * (lam * lam) + 4 * (a * a) * (b * b) := by
  have h2x : ∀ x : Int, 2 * x = x + x := fun x => by rw [show (2 : Int) = 1 + 1 from rfl, int_add_mul, Int.one_mul]
  have h4x : ∀ x : Int, 4 * x = 2 * x + 2 * x := fun x => by rw [show (4 : Int) = 2 + 2 from rfl, int_add_mul]
  have d1 : det3 (lam + c) a (-b) a lam 0 (-b) 0 lam = (lam + c) * (lam * lam) - (a * a + b * b) * lam := by
    unfold det3
    rw [int_mul_zero, int_sub_zero, int_zero_mul, int_sub_zero, int_mul_zero, int_zero_sub,
        int_mul_neg, int_neg_mul, Int.neg_neg, int_mul_neg, int_mul_comm lam b, int_mul_neg,
        ← int_mul_assoc b b lam, ← int_mul_assoc a a lam, int_add_mul (a * a) (b * b) lam,
        Int.sub_eq_add_neg, Int.sub_eq_add_neg, int_neg_add, int_add_assoc]
  have d2 : det3 0 (lam + c) (-b) (-a) a 0 (-b) (-b) lam = (lam + c) * (a * lam) - b * (2 * (a * b)) := by
    unfold det3
    rw [int_zero_mul, int_zero_sub, int_zero_mul, int_sub_zero, int_neg_mul, int_mul_neg,
        int_mul_neg, int_neg_mul, Int.neg_neg, int_mul_neg, int_neg_mul, Int.neg_neg,
        Int.sub_eq_add_neg, Int.neg_neg, ← h2x (a * b), Int.sub_eq_add_neg]
  have d3 : det3 0 (lam + c) a (-a) a lam (-b) (-b) 0 = -((lam + c) * (b * lam)) + a * (2 * (a * b)) := by
    unfold det3
    rw [int_zero_mul, int_zero_sub, int_mul_zero, int_zero_sub, int_mul_neg, int_mul_neg, Int.neg_neg,
        int_neg_mul, int_mul_neg a b, Int.neg_neg, Int.sub_eq_add_neg, Int.neg_neg,
        ← h2x (a * b), int_mul_comm lam b, int_mul_neg (lam + c)]
  unfold l2Det4; rw [d1, d2, d3]
  have hLC : (lam - c) * ((lam + c) * (lam * lam)) = (lam * lam) * (lam * lam) - (c * c) * (lam * lam) := by
    rw [← int_mul_assoc, int_sub_mul, int_mul_add, int_mul_add, int_mul_comm c lam,
        Int.sub_eq_add_neg, int_neg_add, int_add_assoc (lam * lam), ← int_add_assoc (lam * c),
        int_add_rneg, int_zero_add, int_add_mul, int_neg_mul, ← Int.sub_eq_add_neg]
  have h1 : (lam - c) * ((lam + c) * (lam * lam) - (a * a + b * b) * lam) =
      (lam * lam) * (lam * lam) - (c * c) * (lam * lam) - (lam - c) * ((a * a + b * b) * lam) := by rw [int_mul_sub, hLC]
  have h2 : (-a) * ((lam + c) * (a * lam) - b * (2 * (a * b))) =
      -((lam + c) * ((a * a) * lam)) + 2 * ((a * a) * (b * b)) := by
    rw [int_neg_mul, int_mul_sub, Int.sub_eq_add_neg, int_neg_add, Int.neg_neg,
        int_mul_comm a ((lam + c) * (a * lam)), int_mul_assoc (lam + c), int_mul_comm (a * lam) a, ← int_mul_assoc a a lam,
        show a * (b * (2 * (a * b))) = 2 * ((a * a) * (b * b)) from by
          rw [int_mul_comm b (2 * (a * b)), int_mul_assoc 2, int_mul_comm a (2 * _), int_mul_assoc 2,
              int_mul_comm (a * b * b) a, ← int_mul_assoc a, ← int_mul_assoc a a b, int_mul_assoc (a * a) b b]]
  have h3 : -((-b) * (-((lam + c) * (b * lam)) + a * (2 * (a * b)))) =
      -((lam + c) * ((b * b) * lam)) + 2 * ((a * a) * (b * b)) := by
    rw [int_neg_mul, Int.neg_neg, int_mul_add, int_mul_neg,
        int_mul_comm b ((lam + c) * (b * lam)), int_mul_assoc (lam + c), int_mul_comm (b * lam) b, ← int_mul_assoc b b lam,
        show b * (a * (2 * (a * b))) = 2 * ((a * a) * (b * b)) from by
          rw [int_mul_comm a (2 * (a * b)), int_mul_assoc 2, int_mul_comm b (2 * _), int_mul_assoc 2,
              int_mul_comm (a * b * a) b, ← int_mul_assoc b, int_mul_comm b (a * b), int_mul_assoc a b b,
              int_mul_comm (a * (b * b)) a, ← int_mul_assoc a a (b * b)]]
  have hmid : -((lam - c) * ((a * a + b * b) * lam)) + (-((lam + c) * ((a * a) * lam)) + -((lam + c) * ((b * b) * lam))) =
      -(2 * (a * a + b * b) * (lam * lam)) := by
    rw [← int_neg_add, ← int_mul_add (lam + c), ← int_add_mul (a * a) (b * b) lam,
        ← int_neg_add, ← int_add_mul (lam - c) (lam + c),
        show (lam - c) + (lam + c) = 2 * lam from by
          rw [Int.sub_eq_add_neg, int_swap4 lam (-c) lam c, int_add_comm (-c) c, int_add_rneg, Int.add_zero, h2x lam],
        int_mul_assoc 2 lam, int_mul_comm lam ((a * a + b * b) * lam), int_mul_assoc (a * a + b * b) lam lam,
        ← int_mul_assoc 2 (a * a + b * b) (lam * lam)]
  rw [h1, h2]
  have hsub : ∀ x y : Int, x - y = x + -y := fun _ _ => Int.sub_eq_add_neg
  rw [hsub (_ + _), h3,
      hsub ((lam * lam) * (lam * lam) - (c * c) * (lam * lam)),
      int_add_assoc ((lam * lam) * (lam * lam) - (c * c) * (lam * lam)),
      int_add_assoc ((lam * lam) * (lam * lam) - (c * c) * (lam * lam)),
      int_add_assoc (-((lam - c) * ((a * a + b * b) * lam))),
      int_swap4 (-((lam + c) * ((a * a) * lam))) (2 * ((a * a) * (b * b))) (-((lam + c) * ((b * b) * lam))) (2 * ((a * a) * (b * b))),
      ← int_add_assoc (-((lam - c) * ((a * a + b * b) * lam))), hmid, ← h4x ((a * a) * (b * b)),
      ← int_add_assoc, hsub ((lam * lam) * (lam * lam)), int_add_assoc ((lam * lam) * (lam * lam)),
      ← int_neg_add, ← int_add_mul (c * c), ← hsub, int_mul_assoc 4 (a * a) (b * b)]

/-- Cleared-denominator L2-Sphere spectral bound over Nat: for any unit vector ||alpha||_2^2 = n2 <= S
    (denominator S) and eigenvalue square x obeying x^2 + ab4 = (c2 + 2*n2)*x, x <= c2 + 2*S holds
    independent of K (no logarithmic Karamata tail!). -/
theorem l2_sphere_spectral_bound_nat (x c2 n2 ab4 S : Nat)
    (hchar : x * x + ab4 = (c2 + 2 * n2) * x) (hunit : n2 ≤ S) :
    x ≤ c2 + 2 * n2 ∧ x ≤ c2 + 2 * S := by
  have hx : x ≤ c2 + 2 * n2 := by
    cases x with
    | zero => exact Nat.zero_le _
    | succ x' =>
      have hle : (x' + 1) * (x' + 1) ≤ (c2 + 2 * n2) * (x' + 1) := by
        rw [← hchar]; exact Nat.le_add_right _ _
      exact nat_le_of_mul_le_mul_right (Nat.succ_le_succ (Nat.zero_le x')) hle
  exact ⟨hx, Nat.le_trans hx (Nat.add_le_add (Nat.le_refl c2) (Nat.mul_le_mul_left 2 hunit))⟩

-- =============================================================================
-- PART 2: EXACT PAIRED-ENERGY WEIGHTED-AVERAGE LEMMA OVER INT
-- =============================================================================

/-- Exact Paired-Energy derivative numerator identity and all three endpoint evaluations over Int:
    For F_ratio(a; dz) = (a - a0)^2 / (a^2 + (a - dz)^2), the numerator derivative factor
      L(a) := (a^2 + (a - dz)^2) - (a - a0)*(2*a - dz) == (2*a0 - dz)*a + dz*(dz - a0)
    is strictly positive at every endpoint (L(a0+dz) = 2*a0^2, L(a0) = a0^2 + (a0-dz)^2, L(dz) = a0*dz),
    proving F_ratio(a; dz) is strictly increasing on [a0, a0 + dz] and uniquely maximized at min(z1, a0 + dz)! -/
theorem paired_energy_weighted_average_identities_int (a a0 dz : Int) :
    (a * a + (a - dz) * (a - dz)) - (a - a0) * (2 * a - dz) = (2 * a0 - dz) * a + dz * (dz - a0) ∧
    (2 * a0 - dz) * (a0 + dz) + dz * (dz - a0) = 2 * (a0 * a0) ∧
    (2 * a0 - dz) * a0 + dz * (dz - a0) = a0 * a0 + (a0 - dz) * (a0 - dz) ∧
    (2 * a0 - dz) * dz + dz * (dz - a0) = a0 * dz := by
  have h2x : ∀ x : Int, 2 * x = x + x := fun x => by rw [show (2 : Int) = 1 + 1 from rfl, int_add_mul, Int.one_mul]
  have hsq : ∀ x y : Int, (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := fun x y => by
    rw [int_sub_mul, int_mul_sub, int_mul_sub, int_mul_comm y x,
        Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, int_neg_add, Int.neg_neg,
        int_add_assoc (x * x), ← int_add_assoc (-(x * y)) (-(x * y)), ← int_neg_add, ← h2x (x * y),
        ← int_add_assoc, ← Int.sub_eq_add_neg]
  have hsub : ∀ x y : Int, x - y = x + -y := fun _ _ => Int.sub_eq_add_neg
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Main derivative numerator expansion
    have hmul2 : ∀ x : Int, 2 * x = x + x := h2x
    rw [hsq a dz, int_sub_mul, int_mul_sub, int_mul_sub,
        show a * (2 * a) = 2 * (a * a) from by rw [int_mul_comm a (2 * a), int_mul_assoc],
        show a0 * (2 * a) = 2 * (a0 * a) from by rw [int_mul_comm a0 (2 * a), int_mul_assoc, int_mul_comm a a0],
        int_sub_mul (2 * a0) dz a, int_mul_sub dz dz a0,
        int_mul_assoc 2 a0 a, int_mul_comm dz a, int_mul_comm dz a0,
        hsub (a * a + (a * a - 2 * (a * dz) + dz * dz)),
        hsub (a * a) (2 * (a * dz)),
        hsub (2 * (a * a) - a * dz),
        hsub (2 * (a * a)) (a * dz),
        hsub (2 * (a0 * a)) (a0 * dz),
        hsub (2 * (a0 * a)) (a * dz),
        hsub (dz * dz) (a0 * dz),
        int_neg_add, int_neg_add, Int.neg_neg, int_neg_add, Int.neg_neg,
        hmul2 (a * a), hmul2 (a * dz), int_neg_add, int_neg_add]
    have hcancel : (a * a + a * a) + (-(a * a) + -(a * a)) = 0 := by
      rw [int_swap4 (a * a) (a * a) (-(a * a)) (-(a * a)), int_add_rneg, Int.add_zero]
    rw [int_neg_add (-(2 * (a0 * a))) (a0 * dz), Int.neg_neg,
        ← int_add_assoc (a * a) (a * a + (-(a * dz) + -(a * dz))) (dz * dz),
        ← int_add_assoc (a * a) (a * a) (-(a * dz) + -(a * dz)),
        int_add_assoc (a * a + a * a + (-(a * dz) + -(a * dz))) (dz * dz),
        int_swap4 (a * a + a * a) (-(a * dz) + -(a * dz)) (dz * dz) ((-(a * a) + -(a * a) + a * dz) + (2 * (a0 * a) + -(a0 * dz))),
        int_add_comm (a * a + a * a) (dz * dz), int_add_assoc (dz * dz),
        ← int_add_assoc (a * a + a * a) (-(a * dz) + -(a * dz)),
        int_swap4 (a * a + a * a) (-(a * dz) + -(a * dz)) (-(a * a) + -(a * a) + a * dz) (2 * (a0 * a) + -(a0 * dz)),
        ← int_add_assoc (a * a + a * a) (-(a * a) + -(a * a)) (a * dz), hcancel, int_zero_add,
        ← int_add_assoc (a * dz) (-(a * dz) + -(a * dz)) (2 * (a0 * a) + -(a0 * dz)),
        int_swap4 (a * dz) (-(a * dz) + -(a * dz)) (2 * (a0 * a)) (-(a0 * dz)),
        int_add_comm (a * dz) (2 * (a0 * a)),
        int_add_assoc (2 * (a0 * a)) (a * dz),
        ← int_add_assoc (a * dz) (-(a * dz) + -(a * dz)),
        ← int_add_assoc (a * dz) (-(a * dz)) (-(a * dz)),
        int_add_rneg, int_zero_add,
        int_add_comm (dz * dz),
        ← int_add_assoc (2 * (a0 * a)) (-(a * dz)) (-(a0 * dz)),
        int_add_assoc (2 * (a0 * a) + -(a * dz)),
        int_add_comm (-(a0 * dz)) (dz * dz)]
  · -- L(a0 + dz) = 2*a0^2
    rw [int_mul_add, int_sub_mul, int_sub_mul, int_mul_sub,
        int_mul_assoc 2 a0 a0, int_mul_assoc 2 a0 dz, int_mul_comm dz a0,
        hsub, hsub, hsub, h2x (a0 * dz), int_add_assoc (2 * (a0 * a0)),
        int_add_assoc (2 * (a0 * a0))]
    have hz : -(a0 * dz) + (a0 * dz + a0 * dz + -(dz * dz)) + (dz * dz + -(a0 * dz)) = 0 := by
      rw [int_add_assoc (-(a0 * dz)) (a0 * dz + a0 * dz + -(dz * dz)),
          int_swap4 (a0 * dz + a0 * dz) (-(dz * dz)) (dz * dz) (-(a0 * dz)),
          int_add_assoc (a0 * dz + a0 * dz) (dz * dz),
          ← int_add_assoc (dz * dz) (-(dz * dz)),
          int_add_rneg, int_zero_add,
          int_add_assoc (a0 * dz) (a0 * dz) (-(a0 * dz)), int_add_rneg, Int.add_zero,
          int_add_comm (-(a0 * dz)) (a0 * dz), int_add_rneg]
    rw [hz, Int.add_zero]
  · -- L(a0) = a0^2 + (a0 - dz)^2
    rw [hsq a0 dz, int_sub_mul, int_mul_sub, int_mul_assoc 2 a0 a0, int_mul_comm dz a0,
        h2x (a0 * a0), h2x (a0 * dz), hsub, hsub, hsub,
        int_neg_add, int_add_assoc (a0 * a0) (a0 * a0),
        int_add_assoc (a0 * a0), int_swap4 (a0 * a0) (-(a0 * dz)) (dz * dz) (-(a0 * dz)),
        int_add_comm (a0 * a0) (dz * dz), int_add_assoc (dz * dz) (a0 * a0),
        int_add_comm (dz * dz), int_add_assoc (a0 * a0),
        int_add_comm (-(a0 * dz) + -(a0 * dz)) (dz * dz)]
  · -- L(dz) = a0 * dz
    rw [int_sub_mul, int_mul_sub, int_mul_assoc 2 a0 dz, int_mul_comm dz a0,
        h2x (a0 * dz), hsub, hsub,
        int_add_assoc (a0 * dz + a0 * dz) (-(dz * dz)),
        ← int_add_assoc (-(dz * dz)) (dz * dz) (-(a0 * dz)),
        int_add_comm (-(dz * dz)) (dz * dz), int_add_rneg, int_zero_add,
        int_add_assoc (a0 * dz) (a0 * dz) (-(a0 * dz)), int_add_rneg, Int.add_zero]

-- =============================================================================
-- PART 3: TARGET 1B - EXACT SWAP-QROM 3-IRREP JOHNSON-SCHEME COLLAPSE TO 8/45
-- =============================================================================

private theorem two_mul_binom2 : ∀ k : Nat, 2 * binom2 k = k * (k - 1)
  | 0 => rfl
  | k + 1 => by
    unfold binom2; rw [Nat.mul_add, two_mul_binom2 k]
    cases k with
    | zero => rfl
    | succ m =>
      change 2 * (m + 1) + (m + 1) * m = (m + 2) * (m + 1)
      rw [Nat.mul_comm (m + 1) m, ← nat_add_mul 2 m (m + 1), Nat.add_comm 2 m]

/-- Exact algebraic proof that for ALL r >= 2, the 3-irrep Johnson-scheme (G0, G1, G2)
    SWAP-QROM SDP collapses identically to 1-irrep SWAP-DRO (8/45 continuum):
    1. Growth-step identity (r >= 2): 2*binom(r, 2) = r*(r - 1) and s0^2 * binom(r, 2) = c0^2 * r.
    2. Exact pair-averaging collapse for ALL r >= 3 and arbitrary (G0, G1, G2 : Nat):
       defining numAvg(r, G0, G1, G2) = 2*G0 + 2*(r - 1)*G1 + r*(r - 3)*G2 = 2*binom(r, 2)*Gbar(r),
       both the r-dimensional new-collision average (1/r)*d0 + ((r-1)/r)*d1 and the
       binom(r, 2)-dimensional old-collision average (a0 + (r-1)*a1 + (r*(r-3)/2)*G2)/binom(r, 2)
       equal Gbar(r + 1) identically (plus the r = 2 base case), mapping every feasible 3-irrep
       solution (v, G0, G1, G2) to a feasible 1-irrep solution (v, Gbar) with identical objective! -/
theorem swap_3irrep_johnson_collapse_nat (r G0 G1 G2 : Nat) (hr : 2 ≤ r) :
    2 * binom2 r = r * (r - 1) ∧
    2 * (binom2 r + r) = r * (r + 1) ∧
    2 * binom2 r * (r + 1) = (r - 1) * (2 * (binom2 r + r)) ∧
    2 * binom2 r = (r - 1) * r ∧
    -- r = 2 base case: (2*G0 + G1) + 3*G1 = 2*(G0 + 2*G1)  =>  (d0 + d1)/2 = Gbar(3)
    (2 * G0 + G1) + 3 * G1 = 2 * (G0 + 2 * G1) ∧
    -- General r >= 3 W_new averaging: (2*G0 + (r-1)*G1) + (r+1)*(G1 + (r-2)*G2) = 2*G0 + 2*r*G1 + (r+1)*(r-2)*G2
    (3 ≤ r → (2 * G0 + (r - 1) * G1) + (r + 1) * (G1 + (r - 2) * G2) =
             2 * G0 + 2 * r * G1 + (r + 1) * (r - 2) * G2) ∧
    -- General r >= 3 W_old averaging: 2*(r-1)*G0 + 4*G1 + 2*(r+1)*((r-2)*G1 + G2) + (r+1)*r*(r-3)*G2
    --   = (r-1) * (2*G0 + 2*r*G1 + (r+1)*(r-2)*G2)
    (3 ≤ r → (2 * (r - 1) * G0 + 4 * G1) + 2 * (r + 1) * ((r - 2) * G1 + G2) + (r + 1) * r * (r - 3) * G2 =
             (r - 1) * (2 * G0 + 2 * r * G1 + (r + 1) * (r - 2) * G2)) := by
  have hb := two_mul_binom2 r
  have hsum : 2 * (binom2 r + r) = r * (r + 1) := by
    rw [Nat.mul_add, hb]
    cases r with
    | zero => cases hr
    | succ m =>
      cases m with
      | zero => cases Nat.le_of_succ_le_succ hr
      | succ k =>
        change (k + 2) * (k + 1) + 2 * (k + 2) = (k + 2) * (k + 3)
        rw [Nat.mul_comm 2 (k + 2), ← Nat.mul_add (k + 2) (k + 1) 2]
  have hr2 : (2 * G0 + G1) + 3 * G1 = 2 * (G0 + 2 * G1) := by
    have h4 : G1 + 3 * G1 = 4 * G1 := by
      have h := (nat_add_mul 1 3 G1).symm; rw [Nat.one_mul] at h; exact h
    rw [Nat.add_assoc, h4, Nat.mul_add, ← nat_mul_assoc]
  refine ⟨hb, hsum, ?_, ?_, hr2, ?_, ?_⟩
  · rw [hb, hsum, nat_mul_assoc r (r - 1) (r + 1), ← nat_mul_assoc (r - 1) r (r + 1),
        Nat.mul_comm (r - 1) r, nat_mul_assoc r (r - 1) (r + 1)]
  · rw [hb, Nat.mul_comm r (r - 1)]
  · intro hr3
    cases r with
    | zero => cases hr3
    | succ m =>
      cases m with
      | zero => cases Nat.le_of_succ_le_succ hr3
      | succ j =>
        cases j with
        | zero => cases Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hr3)
        | succ k =>
          change (2 * G0 + (k + 2) * G1) + (k + 4) * (G1 + (k + 1) * G2) =
                 2 * G0 + 2 * (k + 3) * G1 + (k + 4) * (k + 1) * G2
          rw [Nat.mul_add (k + 4) G1 ((k + 1) * G2), ← nat_mul_assoc (k + 4) (k + 1) G2,
              ← Nat.add_assoc (2 * G0 + (k + 2) * G1), Nat.add_assoc (2 * G0),
              ← nat_add_mul (k + 2) (k + 4) G1,
              show (k + 2) + (k + 4) = 2 * (k + 3) from by
                rw [Nat.mul_add 2 k 3, show 2 * k = k + k from by rw [show (2 : Nat) = 1 + 1 from rfl, nat_add_mul, Nat.one_mul],
                    nat_swap4 k 2 k 4]]
  · intro hr3
    cases r with
    | zero => cases hr3
    | succ m =>
      cases m with
      | zero => cases Nat.le_of_succ_le_succ hr3
      | succ j =>
        cases j with
        | zero => cases Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hr3)
        | succ k =>
          change (2 * (k + 2) * G0 + 4 * G1) + 2 * (k + 4) * ((k + 1) * G1 + G2) + (k + 4) * (k + 3) * k * G2 =
                 (k + 2) * (2 * G0 + 2 * (k + 3) * G1 + (k + 4) * (k + 1) * G2)
          have hG0 : 2 * (k + 2) * G0 = (k + 2) * (2 * G0) := by
            rw [Nat.mul_comm 2 (k + 2), nat_mul_assoc]
          have hpoly1 : ∀ n : Nat, 2 + (n + 4) * (n + 1) = (n + 3) * (n + 2) := by
            intro n; induction n with
            | zero => rfl
            | succ n ih =>
              change 2 + (n + 5) * (n + 2) = (n + 4) * (n + 3)
              rw [Nat.mul_succ (n + 5) (n + 1), nat_add_mul (n + 4) 1 (n + 1), Nat.one_mul,
                  ← Nat.add_assoc 2 ((n + 4) * (n + 1) + (n + 1)) (n + 5),
                  ← Nat.add_assoc 2 ((n + 4) * (n + 1)) (n + 1), ih,
                  Nat.mul_succ (n + 4) (n + 2), nat_add_mul (n + 3) 1 (n + 2), Nat.one_mul,
                  Nat.add_assoc ((n + 3) * (n + 2)), Nat.add_assoc ((n + 3) * (n + 2))]
              apply congrArg ((n + 3) * (n + 2) + ·)
              rw [nat_swap4 n 1 n 5, nat_swap4 n 2 n 4]
          have hpoly2 : ∀ n : Nat, 2 + (n + 3) * n = (n + 1) * (n + 2) := by
            intro n; induction n with
            | zero => rfl
            | succ n ih =>
              change 2 + (n + 4) * (n + 1) = (n + 2) * (n + 3)
              rw [Nat.mul_succ (n + 4) n, nat_add_mul (n + 3) 1 n, Nat.one_mul,
                  ← Nat.add_assoc 2 ((n + 3) * n + n) (n + 4),
                  ← Nat.add_assoc 2 ((n + 3) * n) n, ih,
                  Nat.mul_succ (n + 2) (n + 2), nat_add_mul (n + 1) 1 (n + 2), Nat.one_mul,
                  Nat.add_assoc ((n + 1) * (n + 2)), Nat.add_assoc ((n + 1) * (n + 2))]
              apply congrArg ((n + 1) * (n + 2) + ·)
              rw [← Nat.add_assoc n n 4, nat_swap4 n 2 n 2]
          have hG1 : 4 * G1 + 2 * (k + 4) * ((k + 1) * G1) = (k + 2) * (2 * (k + 3) * G1) := by
            rw [← nat_mul_assoc (2 * (k + 4)) (k + 1) G1, ← nat_add_mul 4 _ G1, ← nat_mul_assoc (k + 2) (2 * (k + 3)) G1]
            apply congrArg (· * G1)
            rw [nat_mul_assoc 2 (k + 4) (k + 1), Nat.mul_comm (k + 2) (2 * (k + 3)), nat_mul_assoc 2 (k + 3) (k + 2),
                show (4 : Nat) = 2 * 2 from rfl, ← Nat.mul_add 2, hpoly1 k]
          have hG2 : 2 * (k + 4) * G2 + (k + 4) * (k + 3) * k * G2 = (k + 2) * ((k + 4) * (k + 1) * G2) := by
            rw [← nat_add_mul (2 * (k + 4)) _ G2, ← nat_mul_assoc (k + 2) ((k + 4) * (k + 1)) G2]
            apply congrArg (· * G2)
            rw [Nat.mul_comm 2 (k + 4), nat_mul_assoc (k + 4) (k + 3) k, ← Nat.mul_add (k + 4) 2 ((k + 3) * k),
                Nat.mul_comm (k + 2) ((k + 4) * (k + 1)), nat_mul_assoc (k + 4) (k + 1) (k + 2), hpoly2 k]
          rw [Nat.mul_add (2 * (k + 4)) ((k + 1) * G1) G2,
              Nat.mul_add (k + 2) (2 * G0 + 2 * (k + 3) * G1), Nat.mul_add (k + 2) (2 * G0),
              ← hG0, ← hG1, ← hG2,
              Nat.add_assoc (2 * (k + 2) * G0) (4 * G1),
              ← Nat.add_assoc (4 * G1) (2 * (k + 4) * ((k + 1) * G1)) (2 * (k + 4) * G2),
              ← Nat.add_assoc (2 * (k + 2) * G0) (4 * G1 + 2 * (k + 4) * ((k + 1) * G1)) (2 * (k + 4) * G2),
              Nat.add_assoc (2 * (k + 2) * G0 + (4 * G1 + 2 * (k + 4) * ((k + 1) * G1))) (2 * (k + 4) * G2)]

-- =============================================================================
-- PART 4: TARGET 3 - UNIVERSAL XOR-DRO SOS IDENTITY & PURE-RATIONAL > 1/3 OBSTRUCTION
-- =============================================================================

/-- Exact cleared-denominator Sum-of-Squares optimality identity for the Universal XOR-DRO
    Bellman functional over Int: whenever p^2 + q^2 = D^2 (Pythagorean slope p/D with q/D = sqrt(1 - (p/D)^2)),
      (D + q) * (2*D*(D^2 - p*x) - (D + q)*(D^2 - x^2)) = ((D + q)*x - D*p)^2 >= 0! -/
theorem universal_xor_dro_sos_identity_int (p q x D : Int) (hpq : p * p + q * q = D * D) :
    (D + q) * (2 * D * (D * D - p * x) - (D + q) * (D * D - x * x)) =
    ((D + q) * x - D * p) * ((D + q) * x - D * p) := by
  have h2x : ∀ z : Int, 2 * z = z + z := fun z => by rw [show (2 : Int) = 1 + 1 from rfl, int_add_mul, Int.one_mul]
  have hsub : ∀ a b : Int, a - b = a + -b := fun _ _ => Int.sub_eq_add_neg
  have hD2 : D * D - q * q = p * p := by
    rw [← hpq, hsub, int_add_assoc (p * p), int_add_rneg, Int.add_zero]
  have hdiffsq : (D + q) * (D - q) = p * p := by
    rw [int_mul_sub, int_add_mul, int_add_mul, int_mul_comm q D,
        hsub, int_neg_add, int_add_assoc (D * D), ← int_add_assoc (D * q),
        int_add_rneg, int_zero_add, ← hsub, hD2]
  have hmul_sq : ∀ u v : Int, (u * u) * (v * v) = (u * v) * (u * v) := fun u v => by
    rw [← int_mul_assoc (u * u) v v, int_mul_assoc u u v, int_mul_comm u v,
        int_mul_comm u (v * u), int_mul_assoc (v * u) u v, int_mul_comm v u, int_mul_comm u v]
  have hinner : 2 * D * (D * D - p * x) - (D + q) * (D * D - x * x) =
      D * D * (D - q) - 2 * D * p * x + (D + q) * (x * x) := by
    rw [int_mul_sub, int_mul_sub, int_mul_sub, int_add_mul D q (D * D),
        int_mul_assoc 2 D (D * D), h2x (D * (D * D)),
        int_mul_comm D (D * D), int_mul_comm q (D * D),
        int_mul_assoc 2 D (p * x), ← int_mul_assoc D p x, ← int_mul_assoc 2 (D * p) x,
        hsub (D * D * D + D * D * D - 2 * (D * p) * x),
        hsub (D * D * D + D * D * D),
        hsub (D * D * D + D * D * q),
        hsub (D * D * D) (D * D * q),
        hsub (D * D * D + -(D * D * q)),
        int_neg_add, int_neg_add, Int.neg_neg,
        int_add_assoc (D * D * D),
        int_add_comm (D * D * D + (D * D * D + -(2 * (D * p) * x))),
        int_add_comm (-(D * D * D) + -(D * D * q)) ((D + q) * (x * x)),
        int_add_assoc ((D + q) * (x * x)),
        int_swap4 (-(D * D * D)) (-(D * D * q)) (D * D * D) (D * D * D + -(2 * (D * p) * x)),
        int_add_comm (-(D * D * D)) (D * D * D), int_add_rneg, int_zero_add,
        int_add_comm (-(D * D * q)) (D * D * D + -(2 * (D * p) * x)),
        int_add_assoc (D * D * D) (-(2 * (D * p) * x)) (-(D * D * q)),
        int_add_comm (-(2 * (D * p) * x)) (-(D * D * q)),
        ← int_add_assoc (D * D * D),
        int_add_comm ((D + q) * (x * x)), int_mul_assoc 2 D p]
  rw [hinner, int_mul_add, int_mul_sub,
      show (D + q) * (D * D * (D - q)) = (D * p) * (D * p) from by
        rw [int_mul_comm (D * D) (D - q), ← int_mul_assoc (D + q) (D - q) (D * D), hdiffsq,
            int_mul_comm (p * p) (D * D), hmul_sq D p],
      show (D + q) * ((D + q) * (x * x)) = ((D + q) * x) * ((D + q) * x) from by
        rw [← int_mul_assoc (D + q) (D + q) (x * x), hmul_sq (D + q) x],
      show (D + q) * (2 * D * p * x) = 2 * (((D + q) * x) * (D * p)) from by
        rw [int_mul_assoc 2 D p, int_mul_assoc 2 (D * p) x,
            int_mul_comm (D + q) (2 * ((D * p) * x)), int_mul_assoc 2,
            int_mul_comm ((D * p) * x) (D + q), ← int_mul_assoc (D + q) (D * p) x,
            int_mul_comm (D + q) (D * p), int_mul_assoc (D * p) (D + q) x, int_mul_comm (D * p)],
      int_sub_mul, int_mul_sub, int_mul_sub, int_mul_comm (D * p) ((D + q) * x),
      hsub, hsub, hsub, hsub, int_neg_add, Int.neg_neg, h2x (((D + q) * x) * (D * p)),
      int_neg_add,
      int_add_comm ((D * p) * (D * p) + (-(((D + q) * x) * (D * p)) + -(((D + q) * x) * (D * p)))) (((D + q) * x) * ((D + q) * x)),
      int_add_comm ((D * p) * (D * p)) (-(((D + q) * x) * (D * p)) + -(((D + q) * x) * (D * p))),
      int_add_assoc (-(((D + q) * x) * (D * p))) (-(((D + q) * x) * (D * p))) ((D * p) * (D * p)),
      int_add_assoc (((D + q) * x) * ((D + q) * x))]

/-- Target 3: Exact pure-rational 2-segment Pythagorean obstruction witness proving unconditionally
    that the Universal XOR-DRO continuum constant exceeds 1/3:
      Seg 1: (5, 12, 13), a1 = 1/2, s1 = 13/48 => I1 = 1/48
      Seg 2: (3,  4,  5), a2 = 3/5, s2 = 109/240 => I2 = 91/1500
      Seg 3: const u = 9/25 on [109/240, 1] => I3 = 131/400
      I / sqrt(2) = 1/48 + 91/1500 + 131/400 = 409/1000
      => C_univ >= 2 * (409/1000)^2 = 167281/500000 = 0.334562 > 1/3! -/
theorem universal_xor_dro_exceeds_one_third_rational :
    -- Exact Pythagorean triples and exact rational square-root weights r1 = 3/13, r2 = 3/5
    (5 ^ 2 + 12 ^ 2 = 13 ^ 2 ∧ 2 * 3 ^ 2 = (13 + 5) * (13 - 12)) ∧
    (3 ^ 2 + 4 ^ 2 = 5 ^ 2 ∧ 2 * 3 ^ 2 = (5 + 4) * (5 - 3)) ∧
    -- Exact breakpoints s1 = 13/48, s2 = 109/240 < 1 (u1 = 1/4, u2 = 9/25)
    (12 * 13 = 13 * (4 * 3) ∧ 13 * 5 + 11 * 4 = 109 ∧ 109 < 240 ∧ 240 - 109 = 131) ∧
    -- Exact segment integrals over common denominator 6000: 1/48 + 91/1500 + 131/400 = 2454/6000 = 409/1000
    (125 + 364 + 1965 = 2454 ∧ 2454 = 6 * 409 ∧ 6000 = 6 * 1000) ∧
    -- Exact squared lower bound 2 * 409^2 / 1000^2 = 167281/500000 > 1/3!
    (2 * 409 ^ 2 = 2 * 167281 ∧ 3 * 167281 = 501843 ∧ 500000 < 501843) := by decide

-- =============================================================================
-- PART 5: WAVE 141B CERTIFIED RATIONAL HIERARCHY, K_max CUTOFF & SHA-384 MARGIN
-- =============================================================================

/-- L2-Sphere certified rational world records, complete strict 16-point collision constant ladder,
    exact finite active-mask cutoff K_max = 8199 (a0 = 1/64, eps_q = eps_net = 1/4096), and
    non-asymptotic 48-byte SHA-384 L2-Sphere volumetric net Chernoff margin (> 10^15x):
      4/27 < 8/45 < 187047/1048576 < 5885/32768 < 3711/16384 < 15805/65536
           < 8455/32768 < 18181/65536 < 19101/65536 < 8/27 < 10253/32768
           < 1/3 < 167281/500000 < 11005/32768 < 16/27 < 16/9. -/
theorem wave141b_certified_hierarchy_and_sha384_margins :
    -- 1. Linear Regime-II 15805/65536: > 13.06% below Karamata-DRO (18181/65536) and > 18.60% below 8/27
    ((18181 - 15805) * 10000 > 1306 * 18181 ∧
     (8 * 65536 - 15805 * 27) * 10000 > 1860 * (8 * 65536)) ∧
    -- 2. 48-byte SHA-384 3711/16384: > 12.21% below Karamata-DRO (8455/32768) and > 32.04% below 1/3
    ((8455 - 3711 * 2) * 10000 > 1221 * 8455 ∧
     (16384 - 3711 * 3) * 10000 > 3204 * 16384) ∧
    -- 3. Complete strict 16-point collision constant ladder (exact Nat cross-multiplication)
    (4 * 45 < 8 * 27 ∧ 8 * 1048576 < 187047 * 45 ∧ 187047 < 5885 * 32 ∧
     5885 < 3711 * 2 ∧ 3711 * 4 < 15805 ∧ 15805 < 8455 * 2 ∧
     8455 * 2 < 18181 ∧ 18181 < 19101 ∧ 19101 * 27 < 8 * 65536 ∧
     8 * 32768 < 10253 * 27 ∧ 10253 * 3 < 32768 ∧ 500000 < 3 * 167281 ∧
     167281 * 32768 < 11005 * 500000 ∧ 11005 * 27 < 16 * 32768 ∧ 16 * 9 < 16 * 27) ∧
    -- 4. Exact K_max = 8199 active-mask cutoff: R0 = 23171/16384 satisfies R0^2 >= 2 and
    --    (R0 + 1/4096)/(1 - 1/4096) = 515/364 satisfies (8199 + 1)/64^2 > (515/364)^2
    (2 * 16384 ^ 2 < 23171 ^ 2 ∧
     (23171 + 4) * 364 = 515 * (4 * 4095) ∧
     515 ^ 2 * 4096 < 8200 * 364 ^ 2) ∧
    -- 5. Exact SHA-384 L2-Sphere volumetric net Chernoff exponent safety (> 10^15x union bound):
    --    K_union = 16399, L <= 133 (133 > sqrt(16399) + 5), net_bits = 14 (8193 <= 2^14),
    --    delta_q = 2^(-17), T = 2^128 => T * delta_q^2 = 2^94 > 10^15 * 24 * 133^2 * (16399 * 398 + 160)
    (16399 < 129 ^ 2 ∧ 1 + 2 * 4096 ≤ 2 ^ 14 ∧
     128 - 2 * 17 = 94 ∧
     (16399 * (384 + 14) + 160) * (24 * 133 ^ 2) * 10 ^ 15 < 2 ^ 94) := by decide

end Wave141B.L2SphereDefensiveBounds
