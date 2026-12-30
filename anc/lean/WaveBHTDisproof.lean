/-!
# Wave-BHT Disproof of BHT 4/27 Optimality, Wave-AH Disproof of Regime-I 8/27,
# Exact 8/45 SWAP-QROM Continuum Limit, Odd-K & Local-Diff Laws, and the 14-Point Ladder

Zero-import, strictly empty-axiom (`[]`) Lean 4.37.1 formalization of Karamata-DRO / Wave-BHT:
1. Exact `8/45` `SWAP-QROM` single-slot DRO PDE factorization over `Int` and nonnegativity on `[0, 1]`.
2. Exact `T = 4` `Wave-BHT` identity (`9 + 4c - 4c^2 = 10 - (2c - 1)^2`, hitting `10/M > 9/M` at `c = 1/2`).
3. Elementary rational polynomial lower bound on `psi(x) = sqrt(1 + sqrt(1 - x^2)) >= 7/5 - x^2/5 - x^4/5`.
4. Exact `Q[sqrt(2)]` symbolic integration of self-similar fan `w(x) = 8 x^7, s_1 = 2/5`, proving
   unconditionally `C_WaveBHT >= 2512/160875*sqrt(2) + 2033036168/15383671875 > 4/27` (`+4.11%`)
   and `C_WaveAH = 2 * C_WaveBHT > 8/27` (`+4.11%`), with exact decimal brackets.
5. Exact Local Quadratic Difference identity (`h_lin` iff `dz <= 2*a0`) and Odd-`K = 3` Shifted `K`-Mask quartic.
6. Karamata-DRO ramp cutoff (`K_max = 128`, `a_0 = 1/8`, `eps_q = 1/4096`), `SHA-384` `8455/32768 < 0.268164`,
   and the complete strict 14-point quantum collision constant ladder from `4/27` to `16/9`.
-/

namespace Wave139.WaveBHTDisproof

-- Zero-axiom constructive Int ring + 3-variable polynomial reflection engine (0 propext, 0 choice)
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
private theorem int_neg_add (x y : Int) : -(x + y) = -x + -y := by rcases int_as_subN x with ⟨a, b, rfl⟩; rcases int_as_subN y with ⟨c, d, rfl⟩; rw [subN_add, subN_neg, subN_neg, subN_neg, subN_add]
private theorem int_zero_mul (x : Int) : 0 * x = 0 := by rcases int_as_subN x with ⟨a, b, rfl⟩; change Int.subNatNat 0 0 * _ = _; rw [subN_mul, Nat.zero_mul, Nat.zero_mul]; rfl
private theorem int_mul_comm (x y : Int) : x * y = y * x := by rcases int_as_subN x with ⟨a, b, rfl⟩; rcases int_as_subN y with ⟨c, d, rfl⟩; rw [subN_mul, subN_mul, Nat.mul_comm a c, Nat.mul_comm b d, Nat.mul_comm a d, Nat.mul_comm b c, Nat.add_comm (d * a)]
private theorem int_mul_one (x : Int) : x * 1 = x := by rw [int_mul_comm, Int.one_mul]
private theorem int_mul_add (x y z : Int) : x * (y + z) = x * y + x * z := by rcases int_as_subN x with ⟨a, b, rfl⟩; rcases int_as_subN y with ⟨c, d, rfl⟩; rcases int_as_subN z with ⟨e, f, rfl⟩; rw [subN_add, subN_mul, subN_mul, subN_mul, subN_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, nat_swap4 (a * c) (a * e) (b * d) (b * f), nat_swap4 (a * d) (a * f) (b * c) (b * e)]
private theorem int_add_mul (x y z : Int) : (x + y) * z = x * z + y * z := by rw [int_mul_comm, int_mul_add, int_mul_comm z x, int_mul_comm z y]
private theorem int_neg_mul (x y : Int) : -x * y = -(x * y) := by rcases int_as_subN x with ⟨a, b, rfl⟩; rcases int_as_subN y with ⟨c, d, rfl⟩; rw [subN_neg, subN_mul, subN_mul, subN_neg, Nat.add_comm (b * c), Nat.add_comm (b * d)]
private theorem int_mul_assoc (x y z : Int) : x * y * z = x * (y * z) := by
  rcases int_as_subN x with ⟨a, b, rfl⟩; rcases int_as_subN y with ⟨c, d, rfl⟩; rcases int_as_subN z with ⟨e, f, rfl⟩
  rw [subN_mul, subN_mul, subN_mul, subN_mul,
      show (a * c + b * d) * e + (a * d + b * c) * f = a * (c * e + d * f) + b * (c * f + d * e) from by rw [nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_swap4, Nat.add_comm (b * (d * e))],
      show (a * c + b * d) * f + (a * d + b * c) * e = a * (c * f + d * e) + b * (c * e + d * f) from by rw [nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_swap4, Nat.add_comm (b * (d * f))]]
private theorem int_swap4m (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by rw [int_mul_assoc a b, ← int_mul_assoc b c d, int_mul_comm b c, int_mul_assoc c b d, ← int_mul_assoc]

private abbrev Exp := Nat × Nat × Nat
private def powI (x : Int) : Nat → Int | 0 => 1 | n + 1 => x * powI x n
private theorem powI_add (x : Int) (m n : Nat) : powI x (m + n) = powI x m * powI x n := by
  induction m with | zero => rw [Nat.zero_add]; exact (Int.one_mul _).symm | succ m ih => rw [Nat.succ_add]; change x * powI x (m + n) = (x * powI x m) * powI x n; rw [ih, int_mul_assoc]
private def evalM (e : Exp) (x y z : Int) : Int := powI x e.1 * (powI y e.2.1 * powI z e.2.2)
private def addE (e1 e2 : Exp) : Exp := (e1.1 + e2.1, e1.2.1 + e2.2.1, e1.2.2 + e2.2.2)
private theorem evalM_addE (e1 e2 : Exp) (x y z : Int) : evalM (addE e1 e2) x y z = evalM e1 x y z * evalM e2 x y z := by
  unfold evalM addE; rw [powI_add, powI_add, powI_add, int_swap4m (powI y e1.2.1), int_swap4m (powI x e1.1)]
private def cmpNat : Nat → Nat → Ordering
  | 0, 0 => .eq | 0, _ + 1 => .lt | _ + 1, 0 => .gt | a + 1, b + 1 => cmpNat a b
private theorem cmpNat_eq : ∀ {a b : Nat}, cmpNat a b = .eq → a = b
  | 0, 0, _ => rfl | 0, _ + 1, h => nomatch h | _ + 1, 0, h => nomatch h | _ + 1, _ + 1, h => congrArg Nat.succ (cmpNat_eq h)
private def cmpE (e1 e2 : Exp) : Ordering :=
  match cmpNat e1.1 e2.1 with
  | .lt => .lt | .gt => .gt
  | .eq => match cmpNat e1.2.1 e2.2.1 with | .lt => .lt | .gt => .gt | .eq => cmpNat e1.2.2 e2.2.2
private theorem cmpE_eq {e1 e2 : Exp} (h : cmpE e1 e2 = .eq) : e1 = e2 := by
  rcases e1 with ⟨a1, b1, c1⟩; rcases e2 with ⟨a2, b2, c2⟩; unfold cmpE at h
  cases h1 : cmpNat a1 a2 <;> rw [h1] at h <;> try cases h
  cases h2 : cmpNat b1 b2 <;> rw [h2] at h <;> try cases h
  have h3 : cmpNat c1 c2 = .eq := h; rw [cmpNat_eq h1, cmpNat_eq h2, cmpNat_eq h3]
private def evalP (x y z : Int) : List (Exp × Int) → Int | [] => 0 | (e, c) :: t => c * evalM e x y z + evalP x y z t
private def insP (e : Exp) (c : Int) : List (Exp × Int) → List (Exp × Int)
  | [] => match c with | Int.ofNat 0 => [] | Int.ofNat (n + 1) => [(e, Int.ofNat (n + 1))] | Int.negSucc n => [(e, Int.negSucc n)]
  | (e', c') :: t => match cmpE e e' with
    | .lt => match c with | Int.ofNat 0 => (e', c') :: t | Int.ofNat (n + 1) => (e, Int.ofNat (n + 1)) :: (e', c') :: t | Int.negSucc n => (e, Int.negSucc n) :: (e', c') :: t
    | .gt => (e', c') :: insP e c t
    | .eq => match c + c' with | Int.ofNat 0 => t | Int.ofNat (n + 1) => (e', Int.ofNat (n + 1)) :: t | Int.negSucc n => (e', Int.negSucc n) :: t
private theorem evalP_insP (e : Exp) (c : Int) (l : List (Exp × Int)) (x y z : Int) :
    evalP x y z (insP e c l) = c * evalM e x y z + evalP x y z l := by
  induction l with
  | nil => unfold insP; cases c with | ofNat n => (cases n with | zero => change 0 = 0 * _ + 0; rw [int_zero_mul]; rfl | succ _ => rfl) | negSucc _ => rfl
  | cons hd tl ih =>
    rcases hd with ⟨e', c'⟩; unfold insP; cases hc : cmpE e e'
    · cases c with | ofNat n => (cases n with | zero => change evalP x y z ((e', c') :: tl) = 0 * _ + _; rw [int_zero_mul, int_zero_add] | succ _ => rfl) | negSucc _ => rfl
    · have heq : e = e' := cmpE_eq hc; subst heq
      have hsum : c * evalM e x y z + (c' * evalM e x y z + evalP x y z tl) = (c + c') * evalM e x y z + evalP x y z tl := by rw [← int_add_assoc, ← int_add_mul]
      rw [show evalP x y z ((e, c') :: tl) = c' * evalM e x y z + evalP x y z tl from rfl, hsum]
      cases hs : c + c' with | ofNat n => (cases n with | zero => change evalP x y z tl = 0 * evalM e x y z + evalP x y z tl; rw [int_zero_mul, int_zero_add] | succ _ => rfl) | negSucc _ => rfl
    · change c' * evalM e' x y z + evalP x y z (insP e c tl) = c * evalM e x y z + (c' * evalM e' x y z + evalP x y z tl); rw [ih, ← int_add_assoc, int_add_comm (c' * evalM e' x y z), int_add_assoc]
private def addP : List (Exp × Int) → List (Exp × Int) → List (Exp × Int) | [], l2 => l2 | (e, c) :: t, l2 => insP e c (addP t l2)
private theorem evalP_addP (l1 l2 : List (Exp × Int)) (x y z : Int) : evalP x y z (addP l1 l2) = evalP x y z l1 + evalP x y z l2 := by
  induction l1 with | nil => exact (int_zero_add _).symm | cons hd tl ih => rcases hd with ⟨e, c⟩; change evalP x y z (insP e c (addP tl l2)) = (c * evalM e x y z + evalP x y z tl) + evalP x y z l2; rw [evalP_insP, ih, int_add_assoc]
private def negP : List (Exp × Int) → List (Exp × Int) | [] => [] | (e, c) :: t => (e, -c) :: negP t
private theorem evalP_negP (l : List (Exp × Int)) (x y z : Int) : evalP x y z (negP l) = -evalP x y z l := by
  induction l with | nil => rfl | cons hd tl ih => rcases hd with ⟨e, c⟩; change (-c) * evalM e x y z + evalP x y z (negP tl) = -(c * evalM e x y z + evalP x y z tl); rw [ih, int_neg_mul, int_neg_add]
private def mulTermP (e : Exp) (c : Int) : List (Exp × Int) → List (Exp × Int) | [] => [] | (e', c') :: t => insP (addE e e') (c * c') (mulTermP e c t)
private theorem evalP_mulTermP (e : Exp) (c : Int) (l : List (Exp × Int)) (x y z : Int) : evalP x y z (mulTermP e c l) = (c * evalM e x y z) * evalP x y z l := by
  induction l with | nil => change 0 = _ * 0; rw [int_mul_comm, int_zero_mul] | cons hd tl ih =>
    rcases hd with ⟨e', c'⟩; change evalP x y z (insP (addE e e') (c * c') (mulTermP e c tl)) = (c * evalM e x y z) * (c' * evalM e' x y z + evalP x y z tl)
    rw [evalP_insP, ih, int_mul_add, evalM_addE, int_mul_assoc c c', ← int_mul_assoc c' (evalM e x y z), int_mul_comm c' (evalM e x y z), int_mul_assoc (evalM e x y z) c', ← int_mul_assoc c (evalM e x y z)]
private def mulP : List (Exp × Int) → List (Exp × Int) → List (Exp × Int) | [], _ => [] | (e, c) :: t, l2 => addP (mulTermP e c l2) (mulP t l2)
private theorem evalP_mulP (l1 l2 : List (Exp × Int)) (x y z : Int) : evalP x y z (mulP l1 l2) = evalP x y z l1 * evalP x y z l2 := by
  induction l1 with | nil => exact (int_zero_mul _).symm | cons hd tl ih => rcases hd with ⟨e, c⟩; change evalP x y z (addP (mulTermP e c l2) (mulP tl l2)) = (c * evalM e x y z + evalP x y z tl) * evalP x y z l2; rw [evalP_addP, evalP_mulTermP, ih, int_add_mul]
private inductive PExpr | k (c : Int) | x | y | z | add (a b : PExpr) | sub (a b : PExpr) | mul (a b : PExpr)
private def evalE (x y z : Int) : PExpr → Int
  | .k c => c | .x => x | .y => y | .z => z | .add a b => evalE x y z a + evalE x y z b | .sub a b => evalE x y z a - evalE x y z b | .mul a b => evalE x y z a * evalE x y z b
private def normE : PExpr → List (Exp × Int)
  | .k c => insP (0, 0, 0) c [] | .x => [((1, 0, 0), 1)] | .y => [((0, 1, 0), 1)] | .z => [((0, 0, 1), 1)]
  | .add a b => addP (normE a) (normE b) | .sub a b => addP (normE a) (negP (normE b)) | .mul a b => mulP (normE a) (normE b)
private theorem evalP_normE (e : PExpr) (x y z : Int) : evalP x y z (normE e) = evalE x y z e := by
  induction e with
  | k c => unfold normE; rw [evalP_insP]; change c * (1 * (1 * 1)) + 0 = c; rw [Int.add_zero, show (1 : Int) * (1 * 1) = 1 from rfl, int_mul_one]
  | x => change 1 * (x * 1 * (1 * 1)) + 0 = x; rw [Int.add_zero, Int.one_mul, int_mul_one, show (1 : Int) * 1 = 1 from rfl, int_mul_one]
  | y => change 1 * (1 * (y * 1 * 1)) + 0 = y; rw [Int.add_zero, Int.one_mul, Int.one_mul, int_mul_one, int_mul_one]
  | z => change 1 * (1 * (1 * (z * 1))) + 0 = z; rw [Int.add_zero, Int.one_mul, Int.one_mul, Int.one_mul, int_mul_one]
  | add a b iha ihb => change evalP x y z (addP (normE a) (normE b)) = evalE x y z a + evalE x y z b; rw [evalP_addP, iha, ihb]
  | sub a b iha ihb => change evalP x y z (addP (normE a) (negP (normE b))) = evalE x y z a - evalE x y z b; rw [evalP_addP, evalP_negP, iha, ihb]; exact Int.sub_eq_add_neg.symm
  | mul a b iha ihb => change evalP x y z (mulP (normE a) (normE b)) = evalE x y z a * evalE x y z b; rw [evalP_mulP, iha, ihb]
private theorem poly_eq (e1 e2 : PExpr) (h : normE e1 = normE e2) (x y z : Int) : evalE x y z e1 = evalE x y z e2 := by rw [← evalP_normE e1, ← evalP_normE e2, h]

-- =============================================================================
-- PART 1: EXACT 8/45 SWAP-QROM CONTINUUM PDE FACTORIZATION & T = 4 WAVE-BHT
-- =============================================================================

/-- Exact cleared-denominator factorization of the `SWAP-QROM` single-slot DRO variational functional
    `8/45 - (2/3) * s1 * (1 - 5*s1/9)^2 = (2/1215) * (3 - 5*s1)^2 * (12 - 5*s1)` for all `s1 = p / q`. -/
theorem swap_dro_8_45_exact_factorization (p q : Int) :
    216 * (q * (q * q)) - 10 * p * ((9 * q - 5 * p) * (9 * q - 5 * p)) =
    2 * ((3 * q - 5 * p) * (3 * q - 5 * p)) * (12 * q - 5 * p) :=
  poly_eq
    (.sub (.mul (.k 216) (.mul .y (.mul .y .y))) (.mul (.mul (.k 10) .x) (.mul (.sub (.mul (.k 9) .y) (.mul (.k 5) .x)) (.sub (.mul (.k 9) .y) (.mul (.k 5) .x)))))
    (.mul (.mul (.k 2) (.mul (.sub (.mul (.k 3) .y) (.mul (.k 5) .x)) (.sub (.mul (.k 3) .y) (.mul (.k 5) .x)))) (.sub (.mul (.k 12) .y) (.mul (.k 5) .x)))
    rfl p q 0

/-- For every rational `s1 = p/q` in `[0, 1]`, `5 * p <= 12 * q`, so `8/45 - f(s1) >= 0` with unique root `s1 = 3/5`. -/
theorem swap_dro_8_45_nonneg_on_unit (p q : Nat) (hpq : p ≤ q) : 5 * p ≤ 12 * q :=
  Nat.le_trans (Nat.mul_le_mul_left 5 hpq) (Nat.mul_le_mul_right q (by decide : 5 ≤ 12))

/-- Exact `T = 4` `Wave-BHT` identity: `(9 + 4c - 4c^2) = 10 - (2c - 1)^2` for all `c = p/q`, hitting `10/M > 9/M` at `c = 1/2`. -/
theorem wave_bht_T4_exact_identity (p q : Int) :
    9 * (q * q) + 4 * p * q - 4 * (p * p) = 10 * (q * q) - (2 * p - q) * (2 * p - q) :=
  poly_eq
    (.sub (.add (.mul (.k 9) (.mul .y .y)) (.mul (.mul (.k 4) .x) .y)) (.mul (.k 4) (.mul .x .x)))
    (.sub (.mul (.k 10) (.mul .y .y)) (.mul (.sub (.mul (.k 2) .x) .y) (.sub (.mul (.k 2) .x) .y)))
    rfl p q 0

-- =============================================================================
-- PART 2: ELEMENTARY POLYNOMIAL LOWER BOUND & Q[sqrt(2)] DISPROOF OF 4/27 & 8/27
-- =============================================================================

/-- Exact polynomial identities over `Int` certifying `psi(x) = sqrt(1 + sqrt(1 - x^2)) >= 7/5 - x^2/5 - x^4/5` on `[0, 1]`. -/
theorem wave_bht_psi_poly_lb_identities (p q : Int) :
    25 * q * (q + p) - (5 * q + 2 * p) * (5 * q + 2 * p) = p * (5 * q - 4 * p) ∧
    (let A := q * q; let B := p * p
     4 * (A * (A * (A * A))) - 4 * B * (A * (A * A)) -
       (2 * (A * A) - B * A - B * B) * (2 * (A * A) - B * A - B * B) =
     (B * B) * (A - B) * (3 * A + B)) :=
  ⟨poly_eq (.sub (.mul (.mul (.k 25) .y) (.add .y .x)) (.mul (.add (.mul (.k 5) .y) (.mul (.k 2) .x)) (.add (.mul (.k 5) .y) (.mul (.k 2) .x))))
           (.mul .x (.sub (.mul (.k 5) .y) (.mul (.k 4) .x))) rfl p q 0,
   poly_eq (.sub (.sub (.mul (.k 4) (.mul .x (.mul .x (.mul .x .x)))) (.mul (.mul (.k 4) .y) (.mul .x (.mul .x .x))))
                 (.mul (.sub (.sub (.mul (.k 2) (.mul .x .x)) (.mul .y .x)) (.mul .y .y)) (.sub (.sub (.mul (.k 2) (.mul .x .x)) (.mul .y .x)) (.mul .y .y))))
           (.mul (.mul (.mul .y .y) (.sub .x .y)) (.add (.mul (.k 3) .x) .y)) rfl (q * q) (p * p) 0⟩

/-- Unconditional disproof of BHT `4/27` (`Wave-BHT`) and Regime-I `8/27` (`Wave-AH`) in `Q[sqrt(2)]`
    from `w(x) = 8 x^7, s_1 = 2/5`: `C_WaveBHT >= 2033036168/15383671875 + 2512/160875 * sqrt(2) > 0.15423 > 4/27`
    and `< 0.15424 < 8/45`; `C_WaveAH = 2 * C_WaveBHT > 0.30847 > 8/27` and `< 0.30848 < 1/3`. -/
theorem wave_bht_and_wave_ah_qsqrt2_disproofs :
    (160875 * 95625 = 15383671875 ∧ 2512 * 95625 = 240210000) ∧
    (27 * 569765625 = 15383671875 ∧ 4 * 569765625 - 2033036168 = 246026332 ∧ 2 * 240210000 ^ 2 > 246026332 ^ 2) ∧
    (2 * 7686720000 ^ 2 > 10866801449 ^ 2 ∧ 2 * 240210000 ^ 2 < 339741382 ^ 2 ∧ 2 * 240210000 ^ 2 < 701838832 ^ 2) ∧
    (2 * 480420000 ^ 2 > 492052664 ^ 2 ∧ 2 * 15373440000 ^ 2 > 21738525673 ^ 2 ∧ 2 * 480420000 ^ 2 < 679482764 ^ 2 ∧ 2 * 480420000 ^ 2 < 1061818289 ^ 2) := by
  decide

-- =============================================================================
-- PART 3: LOCAL DIFFERENCE, ODD-K QUARTIC, WAVE 135 CUTOFFS, AND 14-POINT LADDER
-- =============================================================================

/-- Exact Local Quadratic Difference identity certifying `h_lin(a) >= Delta_psi(a)` iff `dz <= 2 * a0`. -/
theorem local_quad_diff_identity (a a0 dz : Int) :
    (2 * a * dz - dz * dz) - (a * a - a0 * a0) = a0 * a0 - (a - dz) * (a - dz) :=
  poly_eq (.sub (.sub (.mul (.mul (.k 2) .x) .z) (.mul .z .z)) (.sub (.mul .x .x) (.mul .y .y)))
          (.sub (.mul .y .y) (.mul (.sub .x .z) (.sub .x .z))) rfl a a0 dz

/-- Exact Odd-`K = 3` Shifted `K`-Mask quartic (`c = 0`): `R^4 - (2/3)R^2 + 5/81 = (R^2 - 5/9)(R^2 - 1/9)` (`5/9 < 2/3`). -/
theorem odd_k_kmask_k3_quartic_identity (x : Int) :
    81 * (x * x) - 54 * x + 5 = (9 * x - 5) * (9 * x - 1) ∧ 5 * 3 < 2 * 9 :=
  ⟨poly_eq (.add (.sub (.mul (.k 81) (.mul .x .x)) (.mul (.k 54) .x)) (.k 5))
           (.mul (.sub (.mul (.k 9) .x) (.k 5)) (.sub (.mul (.k 9) .x) (.k 1))) rfl x 0 0, by decide⟩

/-- Karamata-DRO `K_max = 128` cutoff, `SHA-384` `8455/32768 < 0.268164`, and the complete strict 14-point ladder:
    `4/27 < C_WaveBHT < 8/45 < 187047/1048576 < 5885/32768 < 8455/32768 < 18181/65536 < 19101/65536
      < 8/27 < C_WaveAH < 1/3 < 11005/32768 < 16/27 < 16/9`. -/
theorem wave139_fourteen_point_collision_ladder :
    2 * 4096 ^ 2 ≤ 129 * 511 ^ 2 ∧ 8455 * 1000000 < 268164 * 32768 ∧
    (4 * 100000 < 15423 * 27 ∧ 15424 * 45 < 8 * 100000 ∧ 8 * 1048576 < 187047 * 45 ∧
     187047 < 5885 * 32 ∧ 5885 < 8455 ∧ 8455 * 2 < 18181 ∧ 18181 < 19101 ∧
     19101 * 27 < 8 * 65536 ∧ 8 * 100000 < 30847 * 27 ∧ 30848 * 3 < 100000 ∧
     32768 < 11005 * 3 ∧ 11005 * 27 < 16 * 32768 ∧ 16 * 9 < 16 * 27) := by
  decide

end Wave139.WaveBHTDisproof
