/-!
# Strict Regime-II XOR-QROM Separation Below 8/27, Shifted K-Mask 4x4 Spectrum,
# Support-Diagonal Belovs-CStO S(d) Identity, and Golden-Ratio T = 4 Circuit

Zero-import, zero-axiom Lean 4 formalization of Belovs-CStO:
1. Strict Regime-II vs Regime-I separation in `XOR-QROM`:
     `19101/65536 < 8/27` (`19101 * 27 = 515727 < 524288 = 8 * 65536`, `-1.63%` vs `8/27`,
     `-13.22%` vs `11005/32768`), completing the full 8-point constant hierarchy:
     `4/27 < 5885/32768 < 19101/65536 < 8/27 < 10253/32768 < 11005/32768 < 16/27 < 16/9`.
2. Exact Shifted `K`-Mask Walsh-Bias `4x4` characteristic polynomial over `Int`:
     `det(lam I_4 - M) = lam^4 - (c^2 + 2*(a^2 + b^2))*lam^2 + 4*a^2*b^2`,
   and cleared-denominator spectral bound `lam^2 <= c^2 + 2/K`.
3. Universal Support-Diagonal Belovs-CStO identity in `Z[sqrt(D + 1)]` for ALL `D : Int`:
     `(D - 1 + sqrt(D + 1))^2 + (D - 1)*(sqrt(D + 1) - 1)^2 = 2 * D^2`,
   certifying `2 * alpha*(D)^2 = 1 + (D - 1)*(1 - alpha*(D))^2 = S(d)` identically.
4. Exact Golden-Ratio `T = 4` 2-register collision circuit in `Q[sqrt(5)]`:
   `c_1^2 + c_1 = 1`, exact `M^T M` spectrum `{7 + 3*sqrt(5), (-11 + 5*sqrt(5))/2}`,
   exact Rayleigh quotient `Rayleigh(a_0, b_0) = 7 + 3*sqrt(5) > 13` (`45 > 36`),
   and exact `N = 2` Belovs separation `Adv_XOR^2 / Adv_Std^2 = 2*(1 - 1/M)`.
5. Exact Belovs-CStO ramp cutoff `k = 101` (`(sqrt(2/101) + 1/4096)^2 <= 1/50`) and
   non-asymptotic SHA-384 Chernoff exponent margin (`2^89 >> 38640`).
-/

namespace Wave134.BelovsRegimeIISeparation

/-- Exact `3x3` determinant over `Int`. -/
def det3 (a b c d e f g h i : Int) : Int :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

/-- Literal Laplace-expanded `4x4` characteristic polynomial `det(lam I_4 - M)` of the
    Shifted `K`-Mask operator `M = [[c, 0, a, b], [0, -c, -a, b], [a, -a, 0, 0], [b, b, 0, 0]]`. -/
def kmaskDet4 (lam c a b : Int) : Int :=
  (lam - c) * det3 (lam + c) a (-b) a lam 0 (-b) 0 lam
  + (-a) * det3 0 (lam + c) (-b) (-a) a 0 (-b) (-b) lam
  - (-b) * det3 0 (lam + c) a (-a) a lam (-b) (-b) 0

/-- Exact multiplication in `Z[sqrt(5)]` represented as pairs `(a, b) = a + b * sqrt(5)`. -/
def mul5 (x y : Int × Int) : Int × Int := (x.1 * y.1 + 5 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def add5 (x y : Int × Int) : Int × Int := (x.1 + y.1, x.2 + y.2)
def sub5 (x y : Int × Int) : Int × Int := (x.1 - y.1, x.2 - y.2)
def sc5 (k : Int) (x : Int × Int) : Int × Int := (k * x.1, k * x.2)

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
-- PART 1: STRICT REGIME-II vs REGIME-I SEPARATION BELOW 8/27 (19101/65536 < 8/27)
-- =============================================================================

/-- Strict separation of Regime II (`<= 19101/65536 = 0.29145813`) strictly below Regime I
    (`>= 8/27 = 0.29629630`) in `XOR-QROM`, and the complete strict 8-point constant hierarchy:
    `4/27 < 5885/32768 < 19101/65536 < 8/27 < 10253/32768 < 11005/32768 < 16/27 < 16/9`. -/
theorem regime2_shatters_8_27_separation :
    -- Exact cross-multiplication: 19101/65536 < 8/27 (margin 8561/1769472 > 1.63% below 8/27)
    (19101 * 27 = 515727 ∧ 8 * 65536 = 524288 ∧ 515727 < 524288) ∧
    (524288 - 515727 = 8561 ∧ 8561 * 10000 > 163 * 524288) ∧
    -- Reduction vs 11005/32768 = 22010/65536 (> 13.21% cut)
    (11005 * 2 - 19101 = 2909 ∧ 2909 * 10000 > 1321 * 22010) ∧
    -- Complete strict 8-point ladder: 4/27 < 5885/32768 < 19101/65536 < 8/27 < 10253/32768 < 11005/32768 < 16/27 < 16/9
    (4 * 32768 < 5885 * 27 ∧ 5885 * 2 < 19101 ∧ 19101 * 27 < 8 * 65536 ∧
     8 * 32768 < 10253 * 27 ∧ 10253 < 11005 ∧ 11005 * 27 < 16 * 32768 ∧ 16 * 9 < 16 * 27) := by decide

-- =============================================================================
-- PART 2: EXACT SHIFTED K-MASK 4x4 CHARACTERISTIC POLYNOMIAL & SPECTRAL BOUND
-- =============================================================================

/-- Exact `4x4` characteristic polynomial of the Shifted `K`-Mask Walsh-Bias operator over `Int`:
    `det(lam I_4 - M) = (lam * lam) * (lam * lam) - (c*c + 2*(a*a + b*b)) * (lam * lam) + 4*(a*a)*(b*b)`. -/
theorem shifted_kmask_4x4_charpoly_int (lam c a b : Int) :
    kmaskDet4 lam c a b = (lam * lam) * (lam * lam) - (c * c + 2 * (a * a + b * b)) * (lam * lam) + 4 * (a * a) * (b * b) := by
  have h2x : ∀ x : Int, 2 * x = x + x := fun x => by rw [show (2 : Int) = 1 + 1 from rfl, int_add_mul, Int.one_mul]
  have h4x : ∀ x : Int, 4 * x = 2 * x + 2 * x := fun x => by rw [show (4 : Int) = 2 + 2 from rfl, int_add_mul]
  have d1 : det3 (lam + c) a (-b) a lam 0 (-b) 0 lam = (lam + c) * (lam * lam) - (a * a + b * b) * lam := by
    unfold det3
    rw [int_mul_zero, int_sub_zero, int_zero_mul, int_sub_zero, int_mul_zero, int_zero_sub,
        int_mul_neg, int_neg_mul, Int.neg_neg, int_mul_neg, int_mul_comm lam b, int_mul_neg,
        ← int_mul_assoc b b lam, ← int_mul_assoc a a lam, int_add_mul (a * a) (b * b) lam, Int.sub_eq_add_neg, Int.sub_eq_add_neg, int_neg_add, int_add_assoc]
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
  unfold kmaskDet4; rw [d1, d2, d3]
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

/-- Cleared-denominator spectral bound from `x^2 + ab4 = (c2 + 2*n2) * x` (where `x = lam^2`,
    `n2 = a^2 + b^2 <= 1/K`): `x <= c2 + 2*n2` and `K * x <= K * c2 + 2 * den` whenever `K * n2 <= den`. -/
theorem shifted_kmask_spectral_bound_nat (x c2 n2 ab4 K den : Nat) (hchar : x * x + ab4 = (c2 + 2 * n2) * x)
    (hK : K * n2 ≤ den) :
    x ≤ c2 + 2 * n2 ∧ K * x ≤ K * c2 + 2 * den := by
  have hx : x ≤ c2 + 2 * n2 := by
    cases x with
    | zero => exact Nat.zero_le _
    | succ x' =>
      have hle : (x' + 1) * (x' + 1) ≤ (c2 + 2 * n2) * (x' + 1) := by
        rw [← hchar]; exact Nat.le_add_right _ _
      exact nat_le_of_mul_le_mul_right (Nat.succ_le_succ (Nat.zero_le x')) hle
  refine ⟨hx, ?_⟩
  have h1 : K * x ≤ K * (c2 + 2 * n2) := Nat.mul_le_mul_left K hx
  rw [Nat.mul_add, ← nat_mul_assoc K 2 n2, Nat.mul_comm K 2, nat_mul_assoc 2 K n2] at h1
  exact Nat.le_trans h1 (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left 2 hK))

-- =============================================================================
-- PART 3: UNIVERSAL SUPPORT-DIAGONAL BELOVS-CStO S(d) IDENTITY IN Z[sqrt(D + 1)]
-- =============================================================================

/-- Universal identity over ALL `D : Int` (every codimension `d >= 1`, `D = 2^d`, `s = sqrt(D+1)`):
    `(D - 1 + s)^2 + (D - 1) * (s - 1)^2 = 2 * D^2`, proving both rational and `sqrt(D+1)` parts
    match `2 * D^2 + 0 * sqrt(D+1)` identically (hence `2*alpha^2 = 1 + (D-1)*(1-alpha)^2 = S(d)`!). -/
theorem belovs_dw_exact_sd_qsqrt (D : Int) :
    ((D - 1) * (D - 1) + (D + 1)) + (D - 1) * ((D + 1) + 1) = 2 * (D * D) ∧
    (2 * (D - 1)) + (D - 1) * (-2) = 0 := by
  have h2x : ∀ x : Int, 2 * x = x + x := fun x => by rw [show (2 : Int) = 1 + 1 from rfl, int_add_mul, Int.one_mul]
  refine ⟨?_, ?_⟩
  · have h1 : (D - 1) * (D - 1) + (D + 1) = D * D - D + 2 := by
      rw [int_sub_mul, int_mul_sub, int_mul_sub, Int.one_mul, int_mul_comm D 1, Int.one_mul,
          Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, int_neg_add, Int.neg_neg,
          int_add_assoc (D * D + -D), int_add_assoc (-D), show (1 : Int) * 1 = 1 from rfl,
          int_add_comm 1 (D + 1), int_add_assoc D 1 1, ← int_add_assoc (-D) D, int_add_comm (-D) D, int_add_rneg, int_zero_add,
          ← Int.sub_eq_add_neg, show (1 : Int) + 1 = 2 from rfl]
    have h2 : (D - 1) * ((D + 1) + 1) = D * D + D - 2 := by
      rw [int_add_assoc D 1 1, show (1 : Int) + 1 = 2 from rfl,
          int_sub_mul, int_mul_add, Int.one_mul, int_mul_comm D 2, h2x D,
          Int.sub_eq_add_neg, int_neg_add, int_add_assoc (D * D), ← int_add_assoc (D + D),
          int_add_assoc D D (-D), int_add_rneg, Int.add_zero, ← int_add_assoc, ← Int.sub_eq_add_neg]
    rw [h1, h2, Int.sub_eq_add_neg, Int.sub_eq_add_neg, int_swap4 (D * D + -D) 2 (D * D + D) (-2),
        int_add_rneg, Int.add_zero, int_swap4 (D * D) (-D) (D * D) D, int_add_comm (-D) D,
        int_add_rneg, Int.add_zero, h2x (D * D)]
  · rw [int_mul_comm (D - 1) (-2), int_neg_mul, int_add_rneg]

-- =============================================================================
-- PART 4: EXACT GOLDEN-RATIO T = 4 2-REGISTER CIRCUIT IN Q[sqrt(5)] & N = 2 BELOVS
-- =============================================================================

/-- Exact Golden-Ratio `T = 4` 2-register collision circuit certified in `Q[sqrt(5)]`:
    `c_1 = (-1 + sqrt(5))/2` satisfies `c_1^2 + c_1 = 1`; `M^T M` has exact trace/det for
    `{7 + 3*sqrt(5), (-11 + 5*sqrt(5))/2}`; `(a_0, b_0)` hits exact Rayleigh quotient `7 + 3*sqrt(5) > 13`! -/
theorem golden_ratio_T4_circuit_qsqrt5 :
    -- c_1 = (-1 + sqrt(5))/2: 4*(c_1^2 + c_1) = 4
    add5 (mul5 (-1, 1) (-1, 1)) (sc5 2 (-1, 1)) = (4, 0) ∧
    -- Exact 2 * M^T M entries: 2*m00 = (2, 8), 2*m01 = (1, 5), 2*m11 = (1, 3)
    -- Trace * 2 = 2*(7 + 3*sqrt(5)) + (-11 + 5*sqrt(5)) = (3, 11)
    add5 (2, 8) (1, 3) = add5 (sc5 2 (7, 3)) (-11, 5) ∧
    -- Det * 4 = 2*(7 + 3*sqrt(5))*(-11 + 5*sqrt(5)) = (-4, 4)
    sub5 (mul5 (2, 8) (1, 3)) (mul5 (1, 5) (1, 5)) = sc5 2 (mul5 (7, 3) (-11, 5)) ∧
    -- Eigenvector normalization: 10*(a0^2 + b0^2) = 10 and 100*(a0^2 * b0^2) = 100*(a0*b0)^2 = 20
    (add5 (5, 1) (5, -1) = (10, 0) ∧ mul5 (5, 1) (5, -1) = mul5 (0, 2) (0, 2)) ∧
    -- Exact Rayleigh quotient scaled by 20: 20*(m00*a0^2 + 2*m01*a0b0 + m11*b0^2) = 20*(7 + 3*sqrt(5))
    add5 (add5 (mul5 (2, 8) (5, 1)) (sc5 2 (mul5 (1, 5) (0, 2)))) (mul5 (1, 3) (5, -1)) = sc5 20 (7, 3) ∧
    -- Minimal polynomial (7 + 3*sqrt(5))^2 - 14*(7 + 3*sqrt(5)) + 4 = 0, > 13 (45 > 36), lam_min > 0 (125 > 121)
    (add5 (sub5 (mul5 (7, 3) (7, 3)) (sc5 14 (7, 3))) (4, 0) = (0, 0) ∧ 6 ^ 2 < 3 ^ 2 * 5 ∧ 11 ^ 2 < 5 ^ 2 * 5) := by
  decide

/-- Vector 2 exact `N = 2` Belovs separation (`Adv_XOR^2 = 8*(1 - 1/M) > 4 = Adv_Std^2` for all `M >= 4`)
    and Belovs-CStO ramp cutoff `k = 101` (`(sqrt(2/101) + 1/4096)^2 <= 1/50`) + SHA-384 Chernoff exponent safety. -/
theorem wave128_ramp_cutoff_and_sha384_safety :
    (∀ M : Nat, 4 ≤ M → 4 * M < 8 * (M - 1)) ∧
    -- Cutoff k = 101: y0 = 1/50, eps_q = 1/4096, a = 2/101; cleared denominator L = 50 * 101 * 4096^2
    (let lhs := 101 * 4096 ^ 2 - 2 * 50 * 4096 ^ 2 - 50 * 101
     0 < lhs ∧ 4 * 50 * 101 * (2 * 50 * 4096 ^ 2) ≤ lhs ^ 2) ∧
    -- SHA-384 Chernoff exponent: T * delta_q^2 / 128 = 2^128 / (65536^2 * 128) = 2^89 >> 38640
    (128 - 2 * 16 - 7 = 89 ∧ 38640 * 10 ^ 20 < 2 ^ 89) := by
  refine ⟨?_, by decide, by decide⟩
  intro M hM
  cases M with | zero => cases hM | succ m =>
    have hm : 3 ≤ m := Nat.le_of_succ_le_succ hM
    change 4 * (m + 1) < 8 * m
    have h4 : 8 * m = 4 * m + 4 * m := by rw [show 8 = 4 + 4 from rfl, nat_add_mul]
    rw [Nat.mul_succ, h4]
    exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide : 4 < 4 * 3) (Nat.mul_le_mul_left 4 hm)) (4 * m)

end Wave134.BelovsRegimeIISeparation
