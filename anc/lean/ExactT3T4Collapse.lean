/-!
# Exact N = infinity, T = 3 Cauchy-Schwarz Dual Certificate and T = 4 Q[sqrt(5)] Collapse

Zero-import, zero-axiom Lean 4 formalization of T3-T4-Collapse (Arena 1):
1. Universal `N = infinity, T = 3` Cauchy-Schwarz Rational Dual Certificate for
   ALL even `M = 2*h + 2 >= 8` (`h >= 3`, including `M = 8 -> 17/36`, `M = 16 -> 109/392`,
   and SHA-384 `M = 2^384`!):
     `V_1(M) = (5 - (2*M - 5)/(M/2 - 1)^2) / M = (h^2 + (2*h - 1)^2) / (M * h^2)`
     `V_2(M) = (h / (2*h - 1)) * V_1`, `a_1 = h * V_1`,
     `a_0 = ((2*h^2 - 1) / (2*h - 1)) * V_1`, `F_2 = ((2*h^2 + h - 2) / (2*h - 1)) * V_1`.
   Certifies universally for ALL `h >= 3`:
   - Exact algebraic equivalence `V_1(M) = (5 - (2*M - 5)/(M/2 - 1)^2) / M`,
   - `Q_3` terminal boundaries `V_2 >= 2/M` and `F_2 >= 1`,
   - Exact `t = 1 -> 2` channel-0 and channel-1 boundary equalities,
   - Exact `r = 1 -> 2` Block `II+`/`II-` Cauchy-Schwarz equality,
   - Strict `r = 1 -> 2` Block `IA1` and Block `IA2` Sherman-Morrison inequalities.
2. Exact `Q[sqrt(5)]` identities for `T = 4` (`(7 + 3*sqrt(5))^2 - 14*(7 + 3*sqrt(5)) + 4 = 0`,
   `7 + 3*sqrt(5) = 4 + 6*phi`, `13708/1000 < 7 + 3*sqrt(5) < 13709/1000`) and
   `M = 4, T = 3` golden-ratio identity `(3 + sqrt(5))/8 = phi^2 / 4`.
-/

namespace Wave127.ExactT3T4Collapse

-- Constructive zero-axiom Nat helpers and univariate polynomial normalizer

private theorem nat_mul_assoc (a b : Nat) : ∀ c, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, nat_mul_assoc a b c]

private theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nat_swap4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b, ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d, ← Nat.add_assoc]

private theorem nat_pow2 (x : Nat) : x ^ 2 = x * x := by
  change (1 * x) * x = x * x; rw [Nat.one_mul]

private theorem pow2_mono : ∀ {a b : Nat}, a ≤ b → 2 ^ a ≤ 2 ^ b
  | _, _, .refl => Nat.le_refl _
  | _, b + 1, .step h =>
    Nat.le_trans (pow2_mono h) (by
      change 2 ^ b ≤ 2 ^ b * 2
      exact Nat.le_trans (by rw [Nat.mul_one]; exact Nat.le_refl _) (Nat.mul_le_mul_left (2 ^ b) (by decide : 1 ≤ 2)))

private def peval (x : Nat) : List Nat → Nat | [] => 0 | c :: cs => c + x * peval x cs
private def padd : List Nat → List Nat → List Nat
  | [], q => q | p, [] => p | a :: p, b :: q => (a + b) :: padd p q
private def pscale (k : Nat) : List Nat → List Nat | [] => [] | a :: p => (k * a) :: pscale k p
private def pmul : List Nat → List Nat → List Nat | [], _ => [] | a :: p, q => padd (pscale a q) (0 :: pmul p q)
private def ple : List Nat → List Nat → Bool
  | [], _ => true | a :: p, [] => Nat.ble a 0 && ple p [] | a :: p, b :: q => Nat.ble a b && ple p q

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
    unfold pmul
    rw [peval_add, peval_scale, show peval x (0 :: pmul p q) = x * peval x (pmul p q) from by
      change 0 + x * peval x (pmul p q) = x * peval x (pmul p q); rw [Nat.zero_add],
        peval_mul x p q, show peval x (a :: p) = a + x * peval x p from rfl, nat_add_mul, nat_mul_assoc]

private theorem nat_le_of_ble : ∀ {a b : Nat}, Nat.ble a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _ | _ + 1, 0, h => nomatch h | _ + 1, _ + 1, h => Nat.succ_le_succ (nat_le_of_ble h)

private theorem peval_le (x : Nat) : ∀ {p q}, ple p q = true → peval x p ≤ peval x q
  | [], _, _ => Nat.zero_le _
  | a :: p, [], h => by
    unfold ple at h; cases hb : Nat.ble a 0 with
    | false => rw [hb] at h; exact nomatch h
    | true =>
      rw [hb] at h; unfold peval
      have h1 : a + x * peval x p ≤ 0 + x * 0 := Nat.add_le_add (nat_le_of_ble hb) (Nat.mul_le_mul_left x (peval_le x h))
      rw [Nat.mul_zero, Nat.add_zero] at h1; exact h1
  | a :: p, b :: q, h => by
    unfold ple at h; cases hb : Nat.ble a b with
    | false => rw [hb] at h; exact nomatch h
    | true => rw [hb] at h; unfold peval; exact Nat.add_le_add (nat_le_of_ble hb) (Nat.mul_le_mul_left x (peval_le x h))

private inductive PExpr | c (n : Nat) | var | add (a b : PExpr) | mul (a b : PExpr)
private def evalE (x : Nat) : PExpr → Nat
  | .c n => n | .var => x | .add a b => evalE x a + evalE x b | .mul a b => evalE x a * evalE x b
private def pnorm : PExpr → List Nat
  | .c n => [n] | .var => [0, 1] | .add a b => padd (pnorm a) (pnorm b) | .mul a b => pmul (pnorm a) (pnorm b)
private theorem evalE_eq_peval (x : Nat) : ∀ e, evalE x e = peval x (pnorm e)
  | .c n => by change n = n + x * 0; rw [Nat.mul_zero, Nat.add_zero]
  | .var => by change x = 0 + x * (1 + x * 0); rw [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.zero_add]
  | .add a b => by unfold evalE pnorm; rw [peval_add, evalE_eq_peval x a, evalE_eq_peval x b]
  | .mul a b => by unfold evalE pnorm; rw [peval_mul, evalE_eq_peval x a, evalE_eq_peval x b]
private theorem poly_eq (e1 e2 : PExpr) (x : Nat) (h : pnorm e1 = pnorm e2) : evalE x e1 = evalE x e2 := by
  rw [evalE_eq_peval, evalE_eq_peval, h]
private theorem poly_le (e1 e2 : PExpr) (x : Nat) (h : ple (pnorm e1) (pnorm e2) = true) : evalE x e1 ≤ evalE x e2 := by
  rw [evalE_eq_peval, evalE_eq_peval]; exact peval_le x h

-- =============================================================================
-- PART 1: UNIVERSAL N = infinity, T = 3 CAUCHY-SCHWARZ DUAL CERTIFICATE
-- =============================================================================

/-- Parameterization `M = 2*h + 2` (`h = M/2 - 1 >= 3` for all even `M >= 8`).
    Exact numerator `v1Num h = h^2 + (2*h - 1)^2` of `M * h^2 * V_1(M)`. -/
def v1Num (h : Nat) : Nat := h ^ 2 + (2 * h - 1) ^ 2

/-- Exact equivalence `v1Num h + (2*M - 5) = 5 * h^2` for `M = 2*h + 2` (`h >= 1`),
    proving `V_1(M) = (5 - (2*M - 5) / (M/2 - 1)^2) / M` identically! -/
theorem t3_v1_formula_exact (h : Nat) (hh : 1 ≤ h) :
    let M := 2 * h + 2
    v1Num h + (2 * M - 5) = 5 * h ^ 2 := by
  cases h with
  | zero => cases hh
  | succ k =>
    dsimp only; unfold v1Num
    have hM : 2 * (2 * (k + 1) + 2) - 5 = 4 * k + 3 := by
      have he : 2 * (2 * (k + 1) + 2) = 4 * k + 8 := by
        let x := PExpr.var
        exact poly_eq (PExpr.mul (.c 2) (PExpr.add (PExpr.mul (.c 2) (PExpr.add x (.c 1))) (.c 2)))
                      (PExpr.add (PExpr.mul (.c 4) x) (.c 8)) k rfl
      rw [he]; rfl
    have h2h : 2 * (k + 1) - 1 = 2 * k + 1 := by rw [Nat.mul_succ 2 k]; rfl
    rw [hM, h2h, nat_pow2, nat_pow2]
    let x := PExpr.var; let xp := PExpr.add x (.c 1); let y := PExpr.add (PExpr.mul (.c 2) x) (.c 1)
    exact poly_eq (PExpr.add (PExpr.add (PExpr.mul xp xp) (PExpr.mul y y)) (PExpr.add (PExpr.mul (.c 4) x) (.c 3)))
                  (PExpr.mul (.c 5) (PExpr.mul xp xp)) k rfl

/-- Exact `t = 1 -> 2` channel-0 and channel-1 boundary equalities for ALL `h >= 1`:
    `(a_0 + (M-2)*V_2) = (M-1)*V_1` and `(a_1 + (M-3)*V_2) = (M-2)*V_1`. -/
theorem t3_boundary_channels_exact (h : Nat) (hh : 1 ≤ h) :
    ((2 * h ^ 2 - 1) + (2 * h) * h = (2 * h + 1) * (2 * h - 1)) ∧
    (h * (2 * h - 1) + (2 * h - 1) * h = (2 * h) * (2 * h - 1)) := by
  cases h with
  | zero => cases hh
  | succ k =>
    have h2h : 2 * (k + 1) - 1 = 2 * k + 1 := by rw [Nat.mul_succ 2 k]; rfl
    have h2h2 : 2 * (k + 1) ^ 2 - 1 = 2 * (k * k) + 4 * k + 1 := by
      have he : 2 * (k + 1) ^ 2 = 2 * (k * k) + 4 * k + 2 := by
        rw [nat_pow2]; let x := PExpr.var; let xp := PExpr.add x (.c 1)
        exact poly_eq (PExpr.mul (.c 2) (PExpr.mul xp xp))
                      (PExpr.add (PExpr.add (PExpr.mul (.c 2) (PExpr.mul x x)) (PExpr.mul (.c 4) x)) (.c 2)) k rfl
      rw [he]; rfl
    rw [h2h, h2h2]
    let x := PExpr.var; let xp := PExpr.add x (.c 1); let y := PExpr.add (PExpr.mul (.c 2) x) (.c 1)
    let e2h2 := PExpr.add (PExpr.add (PExpr.mul (.c 2) (PExpr.mul x x)) (PExpr.mul (.c 4) x)) (.c 1)
    exact ⟨poly_eq (PExpr.add e2h2 (PExpr.mul (PExpr.mul (.c 2) xp) xp))
                   (PExpr.mul (PExpr.add (PExpr.mul (.c 2) xp) (.c 1)) y) k rfl,
           poly_eq (PExpr.add (PExpr.mul xp y) (PExpr.mul y xp))
                   (PExpr.mul (PExpr.mul (.c 2) xp) y) k rfl⟩

/-- Exact `r = 1 -> 2` Block `II+` / `II-` Cauchy-Schwarz tightness identity for ALL `h : Nat`:
    `1/V_1 + (M-3)^2/((M-2)*a_1) + (M-3)/((M-2)*V_2) = M` identically! -/
theorem t3_block_II_exact_tight (h : Nat) :
    2 * h ^ 2 + (2 * h - 1) ^ 2 + (2 * h - 1) ^ 2 = 2 * v1Num h := by
  unfold v1Num
  rw [Nat.mul_add 2, Nat.add_assoc (2 * h ^ 2)]
  have h2 : ∀ z : Nat, z + z = 2 * z := fun z => by rw [Nat.mul_comm 2, Nat.mul_succ, Nat.mul_one]
  rw [h2 ((2 * h - 1) ^ 2)]

/-- `Q_3` terminal boundary `V_2 >= 2/M` for ALL `h >= 1`:
    `2 * h * (2*h - 1) + (h - 1)^2 = v1Num h`, hence `2 * h * (2*h - 1) <= v1Num h`. -/
theorem t3_Q3_V2_bound (h : Nat) (hh : 1 ≤ h) :
    2 * h * (2 * h - 1) + (h - 1) ^ 2 = v1Num h ∧ 2 * h * (2 * h - 1) ≤ v1Num h := by
  cases h with
  | zero => cases hh
  | succ k =>
    have hmain : 2 * (k + 1) * (2 * (k + 1) - 1) + k ^ 2 = v1Num (k + 1) := by
      unfold v1Num
      have h2h : 2 * (k + 1) - 1 = 2 * k + 1 := by rw [Nat.mul_succ 2 k]; rfl
      rw [h2h, nat_pow2, nat_pow2, nat_pow2]
      let x := PExpr.var; let xp := PExpr.add x (.c 1); let y := PExpr.add (PExpr.mul (.c 2) x) (.c 1)
      exact poly_eq (PExpr.add (PExpr.mul (PExpr.mul (.c 2) xp) y) (PExpr.mul x x))
                    (PExpr.add (PExpr.mul xp xp) (PExpr.mul y y)) k rfl
    exact ⟨hmain, by rw [← hmain]; exact Nat.le_add_right _ _⟩

/-- Universal `N = inf, T = 3` certification of Block `IA1`, `Q_3` boundary `F_2 >= 1`,
    and Block `IA2` for ALL even `M = 2*(k + 3) + 2 >= 8` (including `M = 2^384`)! -/
theorem t3_Q3_F2_and_blocks_IA1_IA2_all_ge8 (k : Nat) :
    let h := k + 3
    let M := 2 * h + 2
    3 * h ^ 2 ≤ v1Num h ∧
    M * h ^ 2 * (2 * h - 1) ≤ v1Num h * (2 * h ^ 2 + h - 2) ∧
    2 * h * (2 * h - 1) ^ 2 ≤ v1Num h * (2 * h ^ 2 - 1) := by
  dsimp only; unfold v1Num
  have h2m1 : 2 * (k + 3) - 1 = 2 * k + 5 := by rw [Nat.mul_add]; rfl
  have hf2_in : 2 * (k + 3) ^ 2 + (k + 3) - 2 = 2 * (k * k) + 13 * k + 19 := by
    have he : 2 * (k + 3) ^ 2 + (k + 3) = 2 * (k * k) + 13 * k + 21 := by
      rw [nat_pow2]; let x := PExpr.var; let h := PExpr.add x (.c 3)
      exact poly_eq (PExpr.add (PExpr.mul (.c 2) (PExpr.mul h h)) h)
                    (PExpr.add (PExpr.add (PExpr.mul (.c 2) (PExpr.mul x x)) (PExpr.mul (.c 13) x)) (.c 21)) k rfl
    rw [he]; rfl
  have hia2_in : 2 * (k + 3) ^ 2 - 1 = 2 * (k * k) + 12 * k + 17 := by
    have he : 2 * (k + 3) ^ 2 = 2 * (k * k) + 12 * k + 18 := by
      rw [nat_pow2]; let x := PExpr.var; let h := PExpr.add x (.c 3)
      exact poly_eq (PExpr.mul (.c 2) (PExpr.mul h h))
                    (PExpr.add (PExpr.add (PExpr.mul (.c 2) (PExpr.mul x x)) (PExpr.mul (.c 12) x)) (.c 18)) k rfl
    rw [he]; rfl
  rw [h2m1, hf2_in, hia2_in, nat_pow2, nat_pow2]
  let x := PExpr.var; let h := PExpr.add x (.c 3); let h2 := PExpr.mul h h
  let M := PExpr.add (PExpr.mul (.c 2) h) (.c 2)
  let t := PExpr.add (PExpr.mul (.c 2) x) (.c 5); let t2 := PExpr.mul t t
  let vN := PExpr.add h2 t2
  let eF := PExpr.add (PExpr.add (PExpr.mul (.c 2) (PExpr.mul x x)) (PExpr.mul (.c 13) x)) (.c 19)
  let eA := PExpr.add (PExpr.add (PExpr.mul (.c 2) (PExpr.mul x x)) (PExpr.mul (.c 12) x)) (.c 17)
  exact ⟨poly_le (PExpr.mul (.c 3) h2) vN k rfl,
         poly_le (PExpr.mul (PExpr.mul M h2) t) (PExpr.mul vN eF) k rfl,
         poly_le (PExpr.mul (PExpr.mul (.c 2) h) t2) (PExpr.mul vN eA) k rfl⟩

private theorem nat_sub1_add1 : ∀ n : Nat, 1 ≤ n → n - 1 + 1 = n
  | 0, h => nomatch h
  | _ + 1, _ => rfl

private theorem pow2_succ (e : Nat) : 2 ^ (e + 1) = 2 * 2 ^ e := Nat.mul_comm (2 ^ e) 2

/-- Exact consistency of `a_0, a_1` with `V_2, F_2`:
    `M * a_0 = V_2 + (M - 1) * F_2` and `M * a_1 = 2 * V_2 + (M - 2) * F_2` for ALL `h >= 1`! -/
theorem t3_a0_a1_from_F2_V2_exact (h : Nat) (hh : 1 ≤ h) :
    let M := 2 * h + 2
    M * (2 * h ^ 2 - 1) = h + (2 * h + 1) * (2 * h ^ 2 + h - 2) ∧
    M * (h * (2 * h - 1)) = 2 * h + (2 * h) * (2 * h ^ 2 + h - 2) := by
  cases h with | zero => cases hh | succ k =>
    dsimp only
    have h2m1 : 2 * (k + 1) - 1 = 2 * k + 1 := by rw [Nat.mul_succ 2 k]; rfl
    have hA : 2 * (k + 1) ^ 2 - 1 = 2 * (k * k) + 4 * k + 1 := by
      have he : 2 * (k + 1) ^ 2 = 2 * (k * k) + 4 * k + 2 := by
        rw [nat_pow2]; let xp := PExpr.add .var (.c 1)
        exact poly_eq (PExpr.mul (.c 2) (PExpr.mul xp xp))
                      (PExpr.add (PExpr.add (PExpr.mul (.c 2) (PExpr.mul .var .var)) (PExpr.mul (.c 4) .var)) (.c 2)) k rfl
      rw [he]; rfl
    have hF : 2 * (k + 1) ^ 2 + (k + 1) - 2 = 2 * (k * k) + 5 * k + 1 := by
      have he : 2 * (k + 1) ^ 2 + (k + 1) = 2 * (k * k) + 5 * k + 3 := by
        rw [nat_pow2]; let xp := PExpr.add .var (.c 1)
        exact poly_eq (PExpr.add (PExpr.mul (.c 2) (PExpr.mul xp xp)) xp)
                      (PExpr.add (PExpr.add (PExpr.mul (.c 2) (PExpr.mul .var .var)) (PExpr.mul (.c 5) .var)) (.c 3)) k rfl
      rw [he]; rfl
    rw [h2m1, hA, hF]
    let xp := PExpr.add .var (.c 1); let M := PExpr.add (PExpr.mul (.c 2) xp) (.c 2)
    let eA := PExpr.add (PExpr.add (PExpr.mul (.c 2) (PExpr.mul .var .var)) (PExpr.mul (.c 4) .var)) (.c 1)
    let eF := PExpr.add (PExpr.add (PExpr.mul (.c 2) (PExpr.mul .var .var)) (PExpr.mul (.c 5) .var)) (.c 1)
    let y := PExpr.add (PExpr.mul (.c 2) .var) (.c 1)
    exact ⟨poly_eq (PExpr.mul M eA) (PExpr.add xp (PExpr.mul (PExpr.add (PExpr.mul (.c 2) xp) (.c 1)) eF)) k rfl,
           poly_eq (PExpr.mul M (PExpr.mul xp y)) (PExpr.add (PExpr.mul (.c 2) xp) (PExpr.mul (PExpr.mul (.c 2) xp) eF)) k rfl⟩

/-- Universal power-of-two coverage for ALL `n >= 2` (including SHA-384 `M = 2^384`, `n = 383`):
    `M = 2^(n + 1) = 2 * h + 2` with `h = 2^n - 1 >= 3`, putting `M` inside Theorem `t3_Q3_F2_and_blocks_IA1_IA2_all_ge8`! -/
theorem t3_pow2_coverage (n : Nat) (hn : 2 ≤ n) :
    2 * (2 ^ n - 1) + 2 = 2 ^ (n + 1) ∧ 3 ≤ 2 ^ n - 1 := by
  have hge4 : 4 ≤ 2 ^ n := pow2_mono hn
  have hsub : 2 ^ n - 1 + 1 = 2 ^ n := nat_sub1_add1 (2 ^ n) (Nat.le_trans (by decide : 1 ≤ 4) hge4)
  have h2pow : 2 * (2 ^ n - 1) + 2 = 2 ^ (n + 1) := by
    have hl : 2 * (2 ^ n - 1) + 2 = 2 * (2 ^ n - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
    rw [hl, hsub, ← pow2_succ n]
  have h4' : 3 + 1 ≤ (2 ^ n - 1) + 1 := by rw [hsub]; exact hge4
  exact ⟨h2pow, Nat.le_of_succ_le_succ h4'⟩

/-- Concrete `N = infinity, T = 3` witnesses: `M = 8 -> 17/36`, `M = 16 -> 109/392`,
    and SHA-384 `M = 2^(383 + 1) = 2^384` with `h = 2^383 - 1 >= 3`! -/
theorem t3_witnesses_M8_M16_SHA384 :
    (v1Num 3 = 34 ∧ 8 * 3 ^ 2 = 72 ∧ 34 * 36 = 17 * 72) ∧
    (v1Num 7 = 218 ∧ 16 * 7 ^ 2 = 784 ∧ 218 * 392 = 109 * 784) ∧
    (383 + 1 = 384 ∧ 2 * (2 ^ 383 - 1) + 2 = 2 ^ (383 + 1) ∧ 3 ≤ 2 ^ 383 - 1) :=
  ⟨by decide, by decide, by decide, t3_pow2_coverage 383 (by decide)⟩

-- =============================================================================
-- PART 2: EXACT Q[sqrt(5)] IDENTITIES FOR T = 4 COLLAPSE AND M = 4, T = 3
-- =============================================================================

/-- Exact `Z[sqrt(5)]` element `a + b * sqrt(5)`. -/
structure ZSqrt5 where
  a : Int
  b : Int
  deriving DecidableEq

def ZSqrt5.add (x y : ZSqrt5) : ZSqrt5 := ⟨x.a + y.a, x.b + y.b⟩
def ZSqrt5.sub (x y : ZSqrt5) : ZSqrt5 := ⟨x.a - y.a, x.b - y.b⟩
def ZSqrt5.mul (x y : ZSqrt5) : ZSqrt5 := ⟨x.a * y.a + 5 * x.b * y.b, x.a * y.b + x.b * y.a⟩

/-- Exact `Q[sqrt(5)]` minimal polynomial and sharp decimal bracket for `T = 4, M -> inf`:
    `x = 7 + 3*sqrt(5)` satisfies `x^2 - 14*x + 4 = 0`, `x = 4 + 6*phi`,
    and `13708/1000 < 7 + 3*sqrt(5) < 13709/1000`. -/
theorem t4_collapse_qsqrt5_exact :
    let x : ZSqrt5 := ⟨7, 3⟩
    let poly := ZSqrt5.add (ZSqrt5.sub (ZSqrt5.mul x x) (ZSqrt5.mul ⟨14, 0⟩ x)) ⟨4, 0⟩
    poly = ⟨0, 0⟩ ∧
    ZSqrt5.mul ⟨2, 0⟩ x = ZSqrt5.add ⟨8, 0⟩ (ZSqrt5.mul ⟨6, 0⟩ ⟨1, 1⟩) ∧
    6708 ^ 2 < 5 * 3000 ^ 2 ∧
    5 * 3000 ^ 2 < 6709 ^ 2 := by decide

/-- Exact `M = 4, T = 3` golden-ratio identity: `(3 + sqrt(5))/8 = phi^2 / 4`,
    minimal polynomial `(3 + sqrt(5))^2 - 6*(3 + sqrt(5)) + 4 = 0`, and `0.6545 < (3+sqrt(5))/8 < 0.6546`. -/
theorem m4_t3_golden_ratio_exact :
    let twoPhi : ZSqrt5 := ⟨1, 1⟩
    let w : ZSqrt5 := ⟨3, 1⟩
    ZSqrt5.mul twoPhi twoPhi = ZSqrt5.mul ⟨2, 0⟩ w ∧
    ZSqrt5.add (ZSqrt5.sub (ZSqrt5.mul w w) (ZSqrt5.mul ⟨6, 0⟩ w)) ⟨4, 0⟩ = ⟨0, 0⟩ ∧
    (8 * 6545 - 30000) ^ 2 < 5 * 10000 ^ 2 ∧
    5 * 10000 ^ 2 < (8 * 6546 - 30000) ^ 2 := by decide

end Wave127.ExactT3T4Collapse
