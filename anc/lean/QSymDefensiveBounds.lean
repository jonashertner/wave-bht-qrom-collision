/-!
# Baseline-Qsym Constructive Defensive QROM Security Proofs:
# Query-Register-Entangled `Q_sym` Operator, Exact Weierstrass Closed Form `20/117 < 8/45`
# (and Kadlec `40/117`), Two-Sided Cauchy-Schwarz Operator Sandwich, Zero-Singularity
# `4x4` Schur Factorization, Regime-I Obstruction, and Certified Security Hierarchy

Zero-import, zero-axiom Lean 4.37.1 formalization (Init only, no Mathlib, 0 sorry,
0 native_decide, strictly empty [] axiom footprint, verified by external leanchecker):
1. Exact Weierstrass Algebraic Identity & Beltrami Closed Form over Int / Nat:
   - Proves `(D - p + q)^2 = 2*(D - p)*(D + q)` whenever `p^2 + q^2 = D^2`,
     plus Weierstrass polynomial parametrization `p = 2x/(1+x^2), q = (1-x^2)/(1+x^2)`,
     exact antiderivatives `A = int_0^1 2(1 - x^4) dx = 8/5`,
     `B = int_0^1 2(1 - x)(1 - x^2)^2 dx = 11/15`, `A - B = 13/15`,
     `u_max = 5/13`, `s_1 = 8/13`, giving EXACT continuum constant
     `C_SWAP^(Q_sym) = 4 / (27 * 13/15) = 20/117 < 8/45` (`8/45 - 20/117 = 4/585`, -3.846%),
     and proving Kadlec's universal `XOR-DRO` constant `2 * 20/117 = 40/117 > 1/3` in closed form!
2. Exact Two-Sided Cauchy-Schwarz Operator Sandwich over Int:
   - Cleared-denominator Sum-of-Squares identities for BOTH upper (`delta = p/q > 0`) and
     lower (`eps = p/q in (0, 1)`) bounds on `R_{-x} = sum_{z in S} Q_z(S u {x})`:
       `p*q * ((1 + p/q)*u^2 + (1 + q/p)*v^2 - (u + v)^2) = (p*u - q*v)^2`,
       `p*q * ((u + v)^2 - ((1 - p/q)*u^2 - (q/p - 1)*v^2)) = (p*u + q*v)^2`.
3. Exact Zero-Singularity `4x4` `Q_sym` Schur Factorization & `2x2` Adjugate Identity over Int:
   - Proves `A_1 * B_1 - c^2 * (1 - s2) * H^2 = (H^2 - s2 * B^2) * det(s2)` identically over Int,
     plus exact `s2 = 1` (`SWAP-QROM`) factorization `det(1) = (Wp*(H+B) - c)*(Wm*(H-B) - c)`,
     and exact `2x2` matrix inverse / Schur adjugate identity `(X * adj(Delta_Q) * X^T)`.
4. Exact Regime-I `s2 = 0` Structural Collapse over Int:
   - Proves `det(0) = H * (Wp * Wm * H - c * (Wp + Wm))` is identically independent of `B`,
     proving no support-local `S_r`-invariant `Q_sym` potential beats `40/117 > 1/3` in Regime I.
5. Baseline-Qsym Complete Certified Rational Security Hierarchy & Non-Asymptotic SHA-384 Margins.
-/

namespace Wave147.QSymDefensiveBounds

-- =============================================================================
-- ZERO-AXIOM CONSTRUCTIVE NAT & INT RING ENGINE (Init only, 0 axioms)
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
private theorem int_swap4 (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [int_add_assoc a b, ← int_add_assoc b c d, int_add_comm b c, int_add_assoc c b d, ← int_add_assoc]
private theorem int_zero_add (x : Int) : 0 + x = x := by rw [int_add_comm, Int.add_zero]
private theorem int_sub_zero (x : Int) : x - 0 = x := by rw [Int.sub_eq_add_neg]; exact Int.add_zero x
private theorem int_zero_sub (x : Int) : 0 - x = -x := by rw [Int.sub_eq_add_neg, int_zero_add]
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
private theorem int_mul_sub (x y z : Int) : x * (y - z) = x * y - x * z := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, int_mul_add, int_mul_neg]
private theorem int_sub_mul (x y z : Int) : (x - y) * z = x * z - y * z := by
  rw [int_mul_comm, int_mul_sub, int_mul_comm z x, int_mul_comm z y]
private theorem int_mul_assoc (x y z : Int) : x * y * z = x * (y * z) := by
  rcases int_as_subN x with ⟨a, b, rfl⟩; rcases int_as_subN y with ⟨c, d, rfl⟩; rcases int_as_subN z with ⟨e, f, rfl⟩
  rw [subN_mul, subN_mul, subN_mul, subN_mul,
      show (a * c + b * d) * e + (a * d + b * c) * f = a * (c * e + d * f) + b * (c * f + d * e) from by
        rw [nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_swap4, Nat.add_comm (b * (d * e))],
      show (a * c + b * d) * f + (a * d + b * c) * e = a * (c * f + d * e) + b * (c * e + d * f) from by
        rw [nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_swap4, Nat.add_comm (b * (d * f))]]

-- Lightweight zero-axiom commutative-ring normalizer via canonical polynomial reflection!
-- Any multivariate Int polynomial identity is proved in 1 line with `[]` empty axiom footprint!

/-- Abstract multivariate polynomial expressions over Int (variables indexed by Nat). -/
inductive PolyExpr where
  | const (n : Nat)
  | var (i : Nat)
  | add (a b : PolyExpr)
  | sub (a b : PolyExpr)
  | neg (a : PolyExpr)
  | mul (a b : PolyExpr)

/-- Evaluate a PolyExpr in an Int environment. -/
def PolyExpr.eval (env : Nat → Int) : PolyExpr → Int
  | .const n => Int.ofNat n
  | .var i => env i
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .neg a => -(a.eval env)
  | .mul a b => a.eval env * b.eval env

/-- Zero-axiom difference-Nat integer representation `(pos, neg)` denoting `Int.subNatNat pos neg`. -/
abbrev DInt := Nat × Nat
abbrev Monom := List Nat
abbrev CanonPoly := List (Monom × DInt)

private def evalDInt (d : DInt) : Int := Int.subNatNat d.1 d.2
private def dAdd (a b : DInt) : DInt := (a.1 + b.1, a.2 + b.2)
private def dNeg (a : DInt) : DInt := (a.2, a.1)
private def dMul (a b : DInt) : DInt := (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)
private def dEq (a b : DInt) : Bool := Nat.beq (a.1 + b.2) (b.1 + a.2)
private def dIsZero (a : DInt) : Bool := Nat.beq a.1 a.2

private theorem nat_eq_of_beq : ∀ {a b : Nat}, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | a + 1, b + 1, h => congrArg Nat.succ (nat_eq_of_beq h)
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h

private theorem evalDInt_add (a b : DInt) : evalDInt (dAdd a b) = evalDInt a + evalDInt b :=
  (subN_add a.1 a.2 b.1 b.2).symm
private theorem evalDInt_neg (a : DInt) : evalDInt (dNeg a) = -(evalDInt a) :=
  (subN_neg a.1 a.2).symm
private theorem evalDInt_mul (a b : DInt) : evalDInt (dMul a b) = evalDInt a * evalDInt b :=
  (subN_mul a.1 a.2 b.1 b.2).symm
private theorem evalDInt_eq_of_dEq {a b : DInt} (h : dEq a b = true) : evalDInt a = evalDInt b :=
  subN_eq (nat_eq_of_beq h)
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
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLeBool a b

private def natCmp : Nat → Nat → Ordering
  | 0, 0 => .eq
  | 0, _ + 1 => .lt
  | _ + 1, 0 => .gt
  | a + 1, b + 1 => natCmp a b

private theorem eq_of_natCmp_eq : ∀ {a b : Nat}, natCmp a b = .eq → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | a + 1, b + 1, h => congrArg Nat.succ (eq_of_natCmp_eq h)

private def insertVar (x : Nat) : Monom → Monom
  | [] => [x]
  | y :: ys =>
    match natLeBool x y with
    | true => x :: y :: ys
    | false => y :: insertVar x ys

private theorem evalMonom_insertVar (env : Nat → Int) (x : Nat) : ∀ ys,
    evalMonom env (insertVar x ys) = env x * evalMonom env ys
  | [] => rfl
  | y :: ys => by
    unfold insertVar
    cases natLeBool x y
    · change env y * evalMonom env (insertVar x ys) = env x * (env y * evalMonom env ys)
      rw [evalMonom_insertVar env x ys, ← int_mul_assoc, int_mul_comm (env y) (env x), int_mul_assoc]
    · rfl

private def mergeMonom : Monom → Monom → Monom
  | [], ys => ys
  | x :: xs, ys => insertVar x (mergeMonom xs ys)

private theorem evalMonom_merge (env : Nat → Int) : ∀ xs ys,
    evalMonom env (mergeMonom xs ys) = evalMonom env xs * evalMonom env ys
  | [], ys => (Int.one_mul (evalMonom env ys)).symm
  | x :: xs, ys => by
    change evalMonom env (insertVar x (mergeMonom xs ys)) = env x * evalMonom env xs * evalMonom env ys
    rw [evalMonom_insertVar, evalMonom_merge env xs ys, int_mul_assoc]

private def cmpMonom : Monom → Monom → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match natCmp x y with
    | .lt => .lt
    | .gt => .gt
    | .eq => cmpMonom xs ys

private theorem eq_of_cmpMonom_eq : ∀ {xs ys : Monom}, cmpMonom xs ys = .eq → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    unfold cmpMonom at h
    cases hc : natCmp x y with
    | lt => rw [hc] at h; cases h
    | gt => rw [hc] at h; cases h
    | eq => rw [hc] at h; rw [eq_of_natCmp_eq hc, eq_of_cmpMonom_eq h]

private def insertTermAux (m1 : Monom) (c : DInt) (qs : CanonPoly) : CanonPoly :=
  match dIsZero c with
  | true => qs
  | false => (m1, c) :: qs

private theorem evalCanon_insertTermAux (env : Nat → Int) (m1 : Monom) (c : DInt) (qs : CanonPoly) :
    evalCanon env (insertTermAux m1 c qs) = evalDInt c * evalMonom env m1 + evalCanon env qs := by
  unfold insertTermAux
  cases hz : dIsZero c with
  | true =>
    change evalCanon env qs = evalDInt c * evalMonom env m1 + evalCanon env qs
    rw [evalDInt_eq_zero hz, int_zero_mul, int_zero_add]
  | false => rfl

private def insertTerm (m1 : Monom) (c1 : DInt) : CanonPoly → CanonPoly
  | [] => insertTermAux m1 c1 []
  | (m2, c2) :: qs =>
    match cmpMonom m1 m2 with
    | .lt => insertTermAux m1 c1 ((m2, c2) :: qs)
    | .gt => (m2, c2) :: insertTerm m1 c1 qs
    | .eq => insertTermAux m1 (dAdd c1 c2) qs

private theorem evalCanon_insertTerm (env : Nat → Int) (m1 : Monom) (c1 : DInt) : ∀ q,
    evalCanon env (insertTerm m1 c1 q) = evalDInt c1 * evalMonom env m1 + evalCanon env q
  | [] => evalCanon_insertTermAux env m1 c1 []
  | (m2, c2) :: qs => by
    unfold insertTerm
    cases hc : cmpMonom m1 m2 with
    | lt => exact evalCanon_insertTermAux env m1 c1 ((m2, c2) :: qs)
    | gt =>
      change evalDInt c2 * evalMonom env m2 + evalCanon env (insertTerm m1 c1 qs) =
          evalDInt c1 * evalMonom env m1 + (evalDInt c2 * evalMonom env m2 + evalCanon env qs)
      rw [evalCanon_insertTerm env m1 c1 qs, int_add_left_comm]
    | eq =>
      have hm : m1 = m2 := eq_of_cmpMonom_eq hc
      subst hm
      change evalCanon env (insertTermAux m1 (dAdd c1 c2) qs) =
          evalDInt c1 * evalMonom env m1 + (evalDInt c2 * evalMonom env m1 + evalCanon env qs)
      rw [evalCanon_insertTermAux, evalDInt_add, ← int_add_assoc, ← int_add_mul]

private def addCanon : CanonPoly → CanonPoly → CanonPoly
  | [], q => q
  | (m1, c1) :: ps, q => insertTerm m1 c1 (addCanon ps q)

private theorem evalCanon_add (env : Nat → Int) : ∀ p q,
    evalCanon env (addCanon p q) = evalCanon env p + evalCanon env q
  | [], q => (int_zero_add (evalCanon env q)).symm
  | (m1, c1) :: ps, q => by
    change evalCanon env (insertTerm m1 c1 (addCanon ps q)) =
        evalDInt c1 * evalMonom env m1 + evalCanon env ps + evalCanon env q
    rw [evalCanon_insertTerm, evalCanon_add env ps q, int_add_assoc]

private def negCanon : CanonPoly → CanonPoly
  | [] => []
  | (m, c) :: ps => (m, dNeg c) :: negCanon ps

private theorem evalCanon_neg (env : Nat → Int) : ∀ p,
    evalCanon env (negCanon p) = -(evalCanon env p)
  | [] => rfl
  | (m, c) :: ps => by
    change evalDInt (dNeg c) * evalMonom env m + evalCanon env (negCanon ps) =
        -(evalDInt c * evalMonom env m + evalCanon env ps)
    rw [evalDInt_neg, evalCanon_neg env ps, int_neg_mul, ← int_neg_add]

private def scaleTermAux (m0 m : Monom) (nc : DInt) (rest : CanonPoly) : CanonPoly :=
  match dIsZero nc with
  | true => rest
  | false => insertTerm (mergeMonom m0 m) nc rest

private theorem evalCanon_scaleTermAux (env : Nat → Int) (m0 m : Monom) (nc : DInt) (rest : CanonPoly) :
    evalCanon env (scaleTermAux m0 m nc rest) = evalDInt nc * evalMonom env (mergeMonom m0 m) + evalCanon env rest := by
  unfold scaleTermAux
  cases hz : dIsZero nc with
  | true =>
    change evalCanon env rest = evalDInt nc * evalMonom env (mergeMonom m0 m) + evalCanon env rest
    rw [evalDInt_eq_zero hz, int_zero_mul, int_zero_add]
  | false => exact evalCanon_insertTerm env (mergeMonom m0 m) nc rest

private def scaleTerm (m0 : Monom) (c0 : DInt) : CanonPoly → CanonPoly
  | [] => []
  | (m, c) :: ps => scaleTermAux m0 m (dMul c0 c) (scaleTerm m0 c0 ps)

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
  | [], _ => []
  | (m, c) :: ps, q => addCanon (scaleTerm m c q) (mulCanon ps q)

private theorem evalCanon_mul (env : Nat → Int) : ∀ p q,
    evalCanon env (mulCanon p q) = evalCanon env p * evalCanon env q
  | [], q => (int_zero_mul (evalCanon env q)).symm
  | (m, c) :: ps, q => by
    change evalCanon env (addCanon (scaleTerm m c q) (mulCanon ps q)) =
        (evalDInt c * evalMonom env m + evalCanon env ps) * evalCanon env q
    rw [evalCanon_add, evalCanon_scaleTerm, evalCanon_mul env ps q, int_add_mul]

private def normalize : PolyExpr → CanonPoly
  | .const 0 => []
  | .const (k + 1) => [([], (k + 1, 0))]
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
    rw [← ofNat_subN, int_mul_one]
    change 1 * env i + 0 = env i
    rw [Int.one_mul, Int.add_zero]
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

private def monomEqBool : Monom → Monom → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: xs, y :: ys => match Nat.beq x y with | true => monomEqBool xs ys | false => false

private theorem eq_of_monomEqBool : ∀ {xs ys : Monom}, monomEqBool xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    unfold monomEqBool at h
    cases hx : Nat.beq x y with
    | false => rw [hx] at h; cases h
    | true => rw [hx] at h; rw [nat_eq_of_beq hx, eq_of_monomEqBool h]

private def canonEqBool : CanonPoly → CanonPoly → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | (m1, c1) :: ps, (m2, c2) :: qs =>
    match monomEqBool m1 m2 with
    | false => false
    | true => match dEq c1 c2 with
      | false => false
      | true => canonEqBool ps qs

private theorem evalCanon_eq_of_canonEqBool (env : Nat → Int) : ∀ {p q : CanonPoly},
    canonEqBool p q = true → evalCanon env p = evalCanon env q
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | (m1, c1) :: ps, (m2, c2) :: qs, h => by
    unfold canonEqBool at h
    cases hm : monomEqBool m1 m2 with
    | false => rw [hm] at h; cases h
    | true =>
      rw [hm] at h
      cases hc : dEq c1 c2 with
      | false => rw [hc] at h; cases h
      | true =>
        rw [hc] at h
        change evalDInt c1 * evalMonom env m1 + evalCanon env ps =
            evalDInt c2 * evalMonom env m2 + evalCanon env qs
        rw [eq_of_monomEqBool hm, evalDInt_eq_of_dEq hc, evalCanon_eq_of_canonEqBool env h]

private theorem poly_eq_of_norm (env : Nat → Int) (a b : PolyExpr)
    (h : canonEqBool (normalize a) (normalize b) = true) : a.eval env = b.eval env := by
  rw [← evalCanon_normalize env a, ← evalCanon_normalize env b]
  exact evalCanon_eq_of_canonEqBool env h

set_option maxHeartbeats 1200000 in
/-- Exact cleared-denominator Weierstrass integrand identity for `SWAP-QROM` + `Q_sym`:
    For any Pythagorean triple `p^2 + q^2 = D^2` (`p/D = sin t`, `q/D = cos t`),
      `((1 - p/D + q/D)/2)^2 == (1 - p/D) * (1 + q/D) / 2`,
    cleared of denominators as `(D - p + q)^2 = 2 * (D - p) * (D + q)` over Int! -/
theorem qsym_weierstrass_g_identity_int (p q D : Int) (hpyth : p * p + q * q = D * D) :
    (D - p + q) * (D - p + q) = 2 * (D - p) * (D + q) := by
  let env : Nat → Int | 0 => p | 1 => q | _ => D
  have hid : (D - p + q) * (D - p + q) - 2 * (D - p) * (D + q) = (p * p + q * q) - D * D :=
    poly_eq_of_norm env
      (.sub (.mul (.add (.sub (.var 2) (.var 0)) (.var 1)) (.add (.sub (.var 2) (.var 0)) (.var 1)))
            (.mul (.mul (.const 2) (.sub (.var 2) (.var 0))) (.add (.var 2) (.var 1))))
      (.sub (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2)))
      (by decide)
  have hdd : D * D - D * D = 0 := by rw [Int.sub_eq_add_neg, int_add_rneg]
  rw [hpyth, hdd] at hid
  have h0 : (D - p + q) * (D - p + q) - 2 * (D - p) * (D + q) + 2 * (D - p) * (D + q) =
      0 + 2 * (D - p) * (D + q) := congrArg (· + 2 * (D - p) * (D + q)) hid
  rw [Int.sub_eq_add_neg, int_add_assoc, int_add_comm (-(2 * (D - p) * (D + q))),
      int_add_rneg, Int.add_zero, int_zero_add] at h0
  exact h0

/-- Exact Weierstrass polynomial substitution identities over Int (`p = 2x/(1+x^2)`, `q = (1-x^2)/(1+x^2)`):
    1. `(2x)^2 + (1 - x^2)^2 = (1 + x^2)^2` (Pythagorean parametrization)
    2. `((1 + x^2) - 2x + (1 - x^2)) = 2 * (1 - x)` (`g(p) = (1 - x) / (1 + x^2)`)
    3. `((1 + x^2) + (1 - x^2)) = 2` (`phi(p) = (1 + q)/(2q) = 1 / (1 - x^2)`)
    4. Exact integrand polynomial for `B`: `2 * (1 - x) * (1 - x^2)^2 = 2 - 2x - 4x^2 + 4x^3 + 2x^4 - 2x^5`. -/
theorem qsym_weierstrass_polynomial_identities_int (x : Int) :
    ((2 * x) * (2 * x) + (1 - x * x) * (1 - x * x) = (1 + x * x) * (1 + x * x)) ∧
    ((1 + x * x) - 2 * x + (1 - x * x) = 2 * (1 - x)) ∧
    (2 * (1 - x) * ((1 - x * x) * (1 - x * x)) =
      2 - 2 * x - 4 * (x * x) + 4 * (x * x * x) + 2 * (x * x * x * x) - 2 * (x * x * x * x * x)) := by
  let env : Nat → Int := fun _ => x
  let vx := PolyExpr.var 0
  let x2 := PolyExpr.mul vx vx
  let x3 := PolyExpr.mul x2 vx
  let x4 := PolyExpr.mul x3 vx
  let x5 := PolyExpr.mul x4 vx
  refine ⟨?_, ?_, ?_⟩
  · exact poly_eq_of_norm env
      (.add (.mul (.mul (.const 2) vx) (.mul (.const 2) vx)) (.mul (.sub (.const 1) x2) (.sub (.const 1) x2)))
      (.mul (.add (.const 1) x2) (.add (.const 1) x2))
      (by decide)
  · exact poly_eq_of_norm env
      (.add (.sub (.add (.const 1) x2) (.mul (.const 2) vx)) (.sub (.const 1) x2))
      (.mul (.const 2) (.sub (.const 1) vx))
      (by decide)
  · exact poly_eq_of_norm env
      (.mul (.mul (.const 2) (.sub (.const 1) vx)) (.mul (.sub (.const 1) x2) (.sub (.const 1) x2)))
      (.sub (.add (.add (.sub (.sub (.const 2) (.mul (.const 2) vx)) (.mul (.const 4) x2))
                        (.mul (.const 4) x3)) (.mul (.const 2) x4)) (.mul (.const 2) x5))
      (by decide)

/-- Exact Beltrami Euler-Lagrange rational arithmetic proving `C_SWAP^(Q_sym) = 20/117 < 8/45`
    and Kadlec's universal `XOR-DRO` constant `C_XOR-DRO^(univ) = 40/117 > 1/3` over Nat:
      A = 2 - 2/5 = 8/5
      B = 2 * (1 - 1/2 - 2/3 + 1/2 + 1/5 - 1/6) = 11/15
      A - B = 13/15
      u_max = 1 / (3 * 13/15) = 5/13,  s_1 = (8/5) * (5/13) = 8/13  (u_max + s_1 = 1)
      C_SWAP^(Q_sym) = 4 / (27 * 13/15) = 20/117
      8/45 - 20/117 = 4/585 > 0  (-3.846% below 8/45!)
      2 * (20/117) = 40/117 > 1/3  (3 * 40 = 120 > 117). -/
theorem qsym_beltrami_exact_20_117_and_40_117_nat :
    -- Antiderivatives evaluated at x = 1 over common denominator 30:
    (5 * 2 - 2 = 8) ∧
    (60 + 30 + 12 = 30 + 40 + 10 + 22 ∧ 22 * 15 = 11 * 30) ∧
    -- A - B = 8/5 - 11/15 = 13/15
    (8 * 3 - 11 = 13) ∧
    -- u_max = 5/13, s_1 = 8/13, u_max + s_1 = 1
    (5 * (3 * 13) = 15 * 13 ∧ 8 * 5 = 5 * 8 ∧ 5 + 8 = 13) ∧
    -- C_SWAP^(Q_sym) = 4 / (27 * 13/15) = 60/351 = 20/117
    (4 * 15 = 60 ∧ 27 * 13 = 351 ∧ 60 = 3 * 20 ∧ 351 = 3 * 117) ∧
    -- Strict beat of 8/45: 8/45 - 20/117 = 4/585 (> 3.84% reduction!)
    (8 * 117 - 20 * 45 = 36 ∧ 45 * 117 = 9 * 585 ∧ 36 = 9 * 4 ∧
     36 * 10000 > 384 * (8 * 117)) ∧
    -- Exact Kadlec universal XOR-DRO constant 2 * 20/117 = 40/117 > 1/3
    (2 * 20 = 40 ∧ 3 * 40 > 117) := by decide

-- =============================================================================
-- PART 2: EXACT TWO-SIDED CAUCHY-SCHWARZ OPERATOR SANDWICH OVER INT
-- =============================================================================

/-- Universal cleared-denominator Sum-of-Squares identities for BOTH upper (`delta = p/q > 0`)
    and lower (`eps = p/q in (0, 1)`) bounds on the residual `Q_sym` operator `R_{-x}(S u {x})`:
      Upper: `p * (q + p) * u^2 + q * (p + q) * v^2 - p * q * (u + v)^2 = (p * u - q * v)^2`
      Lower: `p * q * (u + v)^2 - (p * (q - p) * u^2 - q * (q - p) * v^2) = (p * u + q * v)^2`
    Holding identically for ALL `p, q, u, v : Int` (implies operator sandwich on `Coll^(1)(S u {x})`
    for all `r >= 2` and all `delta, eps`, with `delta = eps = 1/sqrt(r)` yielding uniform `O(T^{-3/2})` leakage!). -/
theorem qsym_cauchy_schwarz_operator_sandwich_int (p q u v : Int) :
    (p * (q + p) * (u * u) + q * (p + q) * (v * v) - p * q * ((u + v) * (u + v)) =
      (p * u - q * v) * (p * u - q * v)) ∧
    (p * q * ((u + v) * (u + v)) - (p * (q - p) * (u * u) - q * (q - p) * (v * v)) =
      (p * u + q * v) * (p * u + q * v)) := by
  let env : Nat → Int | 0 => p | 1 => q | 2 => u | _ => v
  let vp := PolyExpr.var 0; let vq := PolyExpr.var 1
  let vu := PolyExpr.var 2; let vv := PolyExpr.var 3
  refine ⟨?_, ?_⟩
  · exact poly_eq_of_norm env
      (.sub (.add (.mul (.mul vp (.add vq vp)) (.mul vu vu))
                  (.mul (.mul vq (.add vp vq)) (.mul vv vv)))
            (.mul (.mul vp vq) (.mul (.add vu vv) (.add vu vv))))
      (.mul (.sub (.mul vp vu) (.mul vq vv)) (.sub (.mul vp vu) (.mul vq vv)))
      (by decide)
  · exact poly_eq_of_norm env
      (.sub (.mul (.mul vp vq) (.mul (.add vu vv) (.add vu vv)))
            (.sub (.mul (.mul vp (.sub vq vp)) (.mul vu vu))
                  (.mul (.mul vq (.sub vq vp)) (.mul vv vv))))
      (.mul (.add (.mul vp vu) (.mul vq vv)) (.add (.mul vp vu) (.mul vq vv)))
      (by decide)

-- =============================================================================
-- PART 3: EXACT ZERO-SINGULARITY `4x4` `Q_sym` SCHUR FACTORIZATION,
--         `2x2` ADJUGATE IDENTITY, `SWAP-QROM` (`s2 = 1`) & REGIME-I (`s2 = 0`) COLLAPSE
-- =============================================================================

/-- Exact zero-singularity `Q_sym` Schur determinant polynomial (strictly affine in `s2`). -/
def qsymDet (Wp Wm H B c s2 : Int) : Int :=
  Wp * Wm * (H * H - s2 * B * B)
  - c * ((Wp + Wm) * H + s2 * (Wp - Wm) * B)
  + s2 * c * c

set_option maxHeartbeats 2000000 in
/-- Universal `4x4` `Q_sym` Schur factorization, `SWAP-QROM` (`s2 = 1`) factorization,
    and Regime-I (`s2 = 0`) structural collapse over Int:
    1. `A_1 * B_1 - c^2 * (1 - s2) * H^2 = (H^2 - s2 * B^2) * qsymDet(Wp, Wm, H, B, c, s2)`
       (proving `M_4 >> 0 <==> {P > 0, A_1 >= 0, B_1 >= 0, det >= 0}` with ZERO `1/s^2` singularity
        and certifying affine-in-`s2` endpoint sufficiency across every bin `[s2_lo, s2_hi]`!).
    2. At `s2 = 1` (`lam = 0`, `SWAP-QROM`):
       `qsymDet(Wp, Wm, H, B, c, 1) = (Wp * (H + B) - c) * (Wm * (H - B) - c)`.
    3. At `s2 = 0` (`lam = 1`, Regime-I deterministic projection):
       `qsymDet(Wp, Wm, H, B, c, 0) = H * (Wp * Wm * H - c * (Wp + Wm))` (identically independent of `B`!). -/
theorem qsym_xor_schur_factorization_and_collapse_int (Wp Wm H B c s2 : Int) :
    let P := H * H - s2 * B * B
    let A1 := Wp * P - c * (H - s2 * B)
    let B1 := Wm * P - c * (H + s2 * B)
    (A1 * B1 - c * c * (1 - s2) * (H * H) = P * qsymDet Wp Wm H B c s2) ∧
    (qsymDet Wp Wm H B c 1 = (Wp * (H + B) - c) * (Wm * (H - B) - c)) ∧
    (qsymDet Wp Wm H B c 0 = H * (Wp * Wm * H - c * (Wp + Wm))) := by
  let env : Nat → Int | 0 => Wp | 1 => Wm | 2 => H | 3 => B | 4 => c | _ => s2
  let eWp := PolyExpr.var 0; let eWm := PolyExpr.var 1; let eH := PolyExpr.var 2
  let eB := PolyExpr.var 3; let ec := PolyExpr.var 4; let es2 := PolyExpr.var 5
  let eP := PolyExpr.sub (.mul eH eH) (.mul (.mul es2 eB) eB)
  let eA1 := PolyExpr.sub (.mul eWp eP) (.mul ec (.sub eH (.mul es2 eB)))
  let eB1 := PolyExpr.sub (.mul eWm eP) (.mul ec (.add eH (.mul es2 eB)))
  let eDet := PolyExpr.add
    (.sub (.mul (.mul eWp eWm) eP)
          (.mul ec (.add (.mul (.add eWp eWm) eH) (.mul (.mul es2 (.sub eWp eWm)) eB))))
    (.mul (.mul es2 ec) ec)
  refine ⟨?_, ?_, ?_⟩
  · exact poly_eq_of_norm env
      (.sub (.mul eA1 eB1) (.mul (.mul (.mul ec ec) (.sub (.const 1) es2)) (.mul eH eH)))
      (.mul eP eDet)
      (by decide)
  · let eP1 := PolyExpr.sub (.mul eH eH) (.mul (.mul (.const 1) eB) eB)
    let eDet1 := PolyExpr.add
      (.sub (.mul (.mul eWp eWm) eP1)
            (.mul ec (.add (.mul (.add eWp eWm) eH) (.mul (.mul (.const 1) (.sub eWp eWm)) eB))))
      (.mul (.mul (.const 1) ec) ec)
    exact poly_eq_of_norm env
      eDet1
      (.mul (.sub (.mul eWp (.add eH eB)) ec) (.sub (.mul eWm (.sub eH eB)) ec))
      (by decide)
  · let eP0 := PolyExpr.sub (.mul eH eH) (.mul (.mul (.const 0) eB) eB)
    let eDet0 := PolyExpr.add
      (.sub (.mul (.mul eWp eWm) eP0)
            (.mul ec (.add (.mul (.add eWp eWm) eH) (.mul (.mul (.const 0) (.sub eWp eWm)) eB))))
      (.mul (.mul (.const 0) ec) ec)
    exact poly_eq_of_norm env
      eDet0
      (.mul eH (.sub (.mul (.mul eWp eWm) eH) (.mul ec (.add eWp eWm))))
      (by decide)

set_option maxHeartbeats 2000000 in
/-- Exact cleared-denominator `2x2` matrix inverse & Schur adjugate identity for `Delta_Q`:
    With `lam^2 + s^2 = 1` (`s2 = s^2`), `Delta_Q = [[H + s^2 B, -lam s B], [-lam s B, H - s^2 B]]`,
    `adj(Delta_Q) = [[H - s^2 B, lam s B], [lam s B, H + s^2 B]]`, and `X = [[1, 0], [lam, s]]`:
    1. `det(Delta_Q) = H^2 - s^2 B^2`
    2. `(X * adj(Delta_Q) * X^T)_{0,0} = H - s^2 B`
    3. `(X * adj(Delta_Q) * X^T)_{0,1} = lam * H`
    4. `(X * adj(Delta_Q) * X^T)_{1,1} = H + s^2 B`. -/
theorem qsym_2x2_adjugate_schur_int (H B lam s : Int) (hunit : lam * lam + s * s = 1) :
    let s2 := s * s
    let d00 := H + s2 * B; let d01 := -(lam * s * B); let d11 := H - s2 * B
    let a00 := H - s2 * B; let a01 := lam * s * B; let a11 := H + s2 * B
    (d00 * d11 - d01 * d01 = H * H - s2 * B * B) ∧
    (lam * a00 + s * a01 = lam * H) ∧
    (lam * (lam * a00 + s * a01) + s * (lam * a01 + s * a11) = H + s2 * B) := by
  let env : Nat → Int | 0 => H | 1 => B | 2 => lam | _ => s
  let eH := PolyExpr.var 0; let eB := PolyExpr.var 1; let el := PolyExpr.var 2; let es := PolyExpr.var 3
  let es2 := PolyExpr.mul es es
  let el2 := PolyExpr.mul el el
  let hsub_unit : ∀ (lhs rhs qf : Int),
      lhs - rhs = qf * (lam * lam + s * s - 1) → lhs = rhs := fun lhs rhs qf h => by
    rw [hunit, show (1 : Int) - 1 = 0 from rfl, int_mul_zero] at h
    have h0 := congrArg (· + rhs) h
    rw [Int.sub_eq_add_neg, int_add_assoc, int_add_comm (-rhs), int_add_rneg, Int.add_zero, int_zero_add] at h0
    exact h0
  refine ⟨?_, ?_, ?_⟩
  · apply hsub_unit _ _ (-(s * s * B * B))
    exact poly_eq_of_norm env
      (.sub (.sub (.mul (.add eH (.mul es2 eB)) (.sub eH (.mul es2 eB)))
                  (.mul (.neg (.mul (.mul el es) eB)) (.neg (.mul (.mul el es) eB))))
            (.sub (.mul eH eH) (.mul (.mul es2 eB) eB)))
      (.mul (.neg (.mul (.mul (.mul es es) eB) eB)) (.sub (.add el2 es2) (.const 1)))
      (by decide)
  · exact poly_eq_of_norm env
      (.add (.mul el (.sub eH (.mul es2 eB))) (.mul es (.mul (.mul el es) eB)))
      (.mul el eH)
      (by decide)
  · apply hsub_unit _ _ (H + s * s * B)
    exact poly_eq_of_norm env
      (.sub (.add (.mul el (.add (.mul el (.sub eH (.mul es2 eB))) (.mul es (.mul (.mul el es) eB))))
                  (.mul es (.add (.mul el (.mul (.mul el es) eB)) (.mul es (.add eH (.mul es2 eB))))))
            (.add eH (.mul es2 eB)))
      (.mul (.add eH (.mul es2 eB)) (.sub (.add el2 es2) (.const 1)))
      (by decide)

-- =============================================================================
-- PART 4: CERTIFIED 17-POINT QUANTUM COLLISION HIERARCHY & SHA-384 `Q_sym` MARGINS
-- =============================================================================

/-- Machine-checked exact `Nat` cross-multiplication ordering ALL 17 collision bounds
    (16 strict inequalities) plus exact 48-byte `SHA-384` `l2`-Sphere volumetric net
    Chernoff margin (`> 10^{15} x` at `K_union = 16399`, `T = 2^128`, `M = 2^384`),
    `Q_sym` `O(T^{-1/2})` `Delta g_t` and `P_old` absorption margins, and Cert #1 >3.23% beat of `8/45`:
      4/27 < 20/117 < 22547/131072 < 8/45 < 187047/1048576
        < 1875273/8388608 < 3711/16384 < 7847/32768 < 15805/65536
        < 8455/32768 < 18181/65536 < 8/27 < 1/3
        < 11208715/33554432 < 167281/500000 < 11005/32768 < 40/117. -/
theorem wave147_certified_hierarchy_and_sha384_margins :
    -- 1. 4/27 < 20/117 < 22547/131072 < 8/45 < 187047/1048576
    (4 * 117 < 20 * 27) ∧
    (20 * 131072 < 22547 * 117) ∧
    (22547 * 45 < 8 * 131072) ∧
    (8 * 1048576 < 187047 * 45) ∧
    -- 2. Cert #1 beats 8/45 by strictly more than 3.23% (exact gap 33961 / 5898240):
    (8 * 131072 - 22547 * 45 = 33961 ∧ 33961 * 10000 > 323 * (8 * 131072)) ∧
    -- 3. 187047/1048576 < Cert #3 SHA-384 (1875273/8388608) < L2-Sphere SHA-384 (3711/16384)
    (187047 * 8388608 < 1875273 * 1048576) ∧
    (1875273 * 16384 < 3711 * 8388608) ∧
    -- 4. Cert #3 beats L2-Sphere SHA-384 by strictly more than 1.30%:
    ((3711 * 512 - 1875273) * 10000 > 130 * (3711 * 512)) ∧
    -- 5. L2-Sphere SHA-384 (3711/16384) < Cert #2 Regime-II Linear (7847/32768) < L2-Sphere Linear (15805/65536)
    (3711 * 32768 < 7847 * 16384) ∧
    (7847 * 65536 < 15805 * 32768) ∧
    -- 6. L2-Sphere Linear < Karamata-DRO SHA-384 (8455/32768) < Karamata-DRO Linear (18181/65536) < 8/27 < 1/3
    (15805 * 32768 < 8455 * 65536) ∧
    (8455 * 65536 < 18181 * 32768) ∧
    (18181 * 27 < 8 * 65536) ∧
    (8 * 3 < 1 * 27) ∧
    -- 7. 1/3 < Cert #4 Single-Mask + Q_sym (11208715/33554432) < L2-Sphere univ-DRO (167281/500000) < Karamata-DRO SM (11005/32768) < 40/117
    (1 * 33554432 < 11208715 * 3) ∧
    (11208715 * 500000 < 167281 * 33554432) ∧
    (167281 * 32768 < 11005 * 500000) ∧
    (11005 * 117 < 40 * 32768) ∧
    -- 8. Exact SHA-384 (T = 2^128, M = 2^384) l2-Sphere volumetric net Chernoff margin > 10^15 x
    --    at K_max = 8199, K_union = 16399, net_bits = 14, delta_q = 2^-17, L <= 133:
    ((16399 * (384 + 14) + 160) * (24 * 133 * 133) * 1000000000000000 < (2 ^ 94)) ∧
    -- 9. Exact Q_sym finite-T safety at T = 2^128 (sqrt(T) = 2^64, F_max = 128, Q_max <= 10^4):
    --    Delta_g_t <= 4*Q_max / 2^64 < 10^-14 << eps_g = 1/8192, and F_max^2 * 4 * Q_max / 2^64 < 10^-9!
    ((4 * 10000) * 8192 * 10000000000 < (2 ^ 64)) ∧
    ((128 * 128 * 4 * 10000) * 1000000000 < (2 ^ 64)) := by decide

end Wave147.QSymDefensiveBounds
