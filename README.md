# Closing SWAP-QROM Quantum Collision Finding at 20/117 via Super-Wave-BHT, Walsh-Bias Energy Tightness, and Sharp QROM Collision Bounds at SHA-384 Parameters (`v5.0.0`)

Complete companion verification archive (**51 core verification files**: `paper/main.tex` + `40` allowed `anc/` files + `10` standalone C99 auditors, plus compiled blank-metadata `paper/main.pdf`, audit reports, and `SHA256SUMS.txt`) for QROM Paper #3 (`v5.0.0`, accompanying the 41-file HexagonMath source archive `wave-bht-qrom-collision-bounds-v5.zip` for `hexagon:2612.11700v2`).

## Why Two Aligned Archives?

HexagonMath's `anc/` allowlist accepts `.lean`, `.py`, and `.json` files and rejects `.c` files. The HexagonMath source zip (`wave-bht-qrom-collision-bounds-v5.zip`) therefore bundles **41 allowed files** (`main.tex` + `11` `.lean` + `13` `.py` + `16` `.json`, zero `.c` files), while this public `v5.0.0` GitHub release archives the byte-identical `paper/main.tex`, the compiled linearized blank-metadata `paper/main.pdf`, all `40` allowed `anc/` files, all **10** standalone C99 finite-Hilbert auditors (`anc/*.c`, `10/10` compiling with `0` warnings under `clang -O3 -Wall -Wextra -Werror -std=c99`), the hostile audit reports (`HOSTILE_AUDIT_V5.md` and `HOSTILE_AUDIT_WAVE160.md`), and cryptographic `SHA256SUMS.txt`.

## Headline Results (`v5.0.0`)

1. **Exact Zero-Gap Closure of `SWAP-QROM` at `C_coll^SWAP = 20/117 = 0.170940` (`Super-Wave-BHT`):**
   - Coherent merging of collision-preserving table growth (`OLD-grow`) via $S_N$-symmetrized sorted slots and two-channel matched diffusion beats classical BHT (`4/27`) by exact `15/13` (`+15.3846%`), beats `Wave-BHT` (`~0.1585`), and surpasses `1/6` by exact `+1/234` across every QROM model (`SWAP-QROM`, Regime-II `XOR-QROM`, `MOD-QROM`, `BIN-QROM`).
   - Paired with our output-symmetric collision potential $Q_{\mathrm{sym}}$ (exact Beltrami limit `20/117`, certified pure-integer upper bound **`89859 / 524288 = 0.171392`**, `384` leaves), `SWAP-QROM` closes to zero asymptotic gap (certified ratio **`1.002646x`**, a `0.26%` gap).
   - Full-space unitary extensions (`U_prep`, `U_sort`, `U_merge`, `U_pull`, `D_X`) verified on all `1,944` basis states of `(N = 4, M = 3)` (`<= 2.22e-16`), exhaustively averaged over all `45,664` concrete functions `H: [N] -> [M]` (`0` false positives in both `SWAP` and `XOR`), and deterministic `SO(2)` `C_2`-tracked circuit verified to `T = 8000` hitting **`0.17089853 = 20/117 - 1/(3T) + O(1/T^2)`**.
   - Exact finite-`T` accounting: at `T = 4`, strict in-memory `CI`-only is algebraically capped at **`9/M`** (`9 - (6 - b^2 + 4bd) = (1 - b)(3 - b) + 4b(1 - d) >= 0`, attained by `BHT-k2`), whereas `5 + 2*sqrt(6) = 9.898979/M` is `CO(2)` (requiring a 5th query); strict `CI`-only `OLD-grow` breakthroughs start at `T = 6` (`18 + 12*sqrt(2) = 34.9706/M`) and `T = 8` (`54 + 24*sqrt(2) = 87.9411/M`), and two-phase `Super-BHT-k` (`(k - 1)(T - k + sqrt(k/2))^2`, hitting exact `343/2000 = 0.1715` at `T = 20, k = 8`) proves the `+ Omega(T^{-1/2})` finite-`T` remainder is physically unavoidable.
   - Ordered nested cosets plus exact **`2^{-Delta k}`** coset-lifting overlap decay keep `Wave-AH` below Zhandry's `1/3` (`>= 0.308476` in $\mathbb{Q}[\sqrt{2}]$, finite-`T` `0.314162`, discrete `~0.3162`).
2. **Dynamic Physical Tightness of `kappa = 2.0` (`3`-State Coined Walsh-wave) & `2`-State `BIN-QROM` Coined Grover wave:**
   - Exact `3`-dimensional invariant subspace `U_3(K)^2 = I_3` (verified on literal single-slot and multi-slot Hilbert spaces) and Floquet velocity saturation attain exact finite-`D` **`kappa(D) = 2(D - 2)/(D - 1) -> 2.0`** and Legendre dual **`E(rho) = 2(1 - rho^2)`**, beating repeated `XOR-Belovs` (`8/pi^2`) by `pi^2/4 = 2.4674x`.
   - End-to-end physical quadrant walks starting strictly from empty database `|(0, 0, 0)>` with all Phase-1 preparation queries counted in `T_tot = T_init + T_run` hit **`kappa_E2E_ALL = 1.51377`** at `D = 64, T_tot = 4520` (`1.87x` above `8/pi^2`), converging to `2.0` for `N >> T^2, T >> D, D -> inf, M >> D T^2`. The `2`-state `BIN-QROM` cousin hits **`1.820/sqrt(D) -> 2.0/sqrt(D)`** (`pi/2 = 1.5708x` above repeated Grover `4/pi`).
   - Honest impossibility scope: rules out universal standalone $\ell_2$ Walsh-energy bounds with `kappa < 2.0` (including thresholded `a_0 = 1/128`), proving that beating `0.20` at SHA-384 parameters requires **joint coupling** of Walsh concentration with collision creation (does not rule out higher $\ell_p$/$\ell_\infty$ or jointly coupled potentials).
3. **Sharp Regime-II `XOR-QROM`, Idealized 48-Byte SHA-384 Parameters, Merkle Binding, and Zero-`D_w` Sub-`1/3` Bounds:**
   - Regime-II `XOR-QROM`: **`7775 / 32768 = 0.237274`** (`66,565` leaves, **`1.3881x`** above `Super-Wave-BHT` `20/117`).
   - Idealized `XOR-QROM` at 48-byte SHA-384 parameters ($M = 2^{384}, T = 2^{128}$) and level-tagged $d$-ary Merkle binding ($d \ge 2$): **`116453 / 524288 = 0.222116470337`** (`74,781` leaves) plus audited 80-digit remainder **`3.279451e-11 < 3.28e-11`** certifies **`P_coll^XOR <= 0.222116470370`** (**`1.2994x`** above `20/117`, `33.37%` below `1/3`), strictly in the idealized QROM.
   - Zero-`D_w` Single-Mask + $Q_{\mathrm{sym}}$: **`349103 / 1048576 = 0.332931 < 1/3`** (`2,909` leaves), alongside the `16/27` `BIN-QROM` polynomial barrier and Regime-I two-step parity cancellation (`40/117`).

## Verification Layers (51 Core Verification Files + PDF & Audit Reports)

- **11 standalone zero-import Lean 4.37.1 leaves (`anc/lean/*.lean`):** `4,677` total / `3,546` active lines, **`98` exported theorems**, `0` imports, `0` `sorry`, `0` warnings, `0` custom axioms, `0` `native_decide`, **`100%` strictly empty axiom footprint `[]`**, `11/11` external `leanchecker` PASS (algebraic, SOS, involution, finite-`T`, Chernoff, and hierarchy identities; infinite-dimensional Hilbert-space reductions and Floquet dynamics are proved in `paper/main.tex`).
- **9 zero-dependency Python stdlib pure-`Fraction` verifiers (`anc/verify_wave*.py` + `16` JSON certs):** Globally certify all `17` finite-mesh certificates (`144,639` flagship leaves), 80-digit remainders, and exact `20/117` / `kappa = 2.0` / `T = 4, 6, 8, 20` identities under `python3 -W error`.
- **4 Python finite-Hilbert and hostile auditors (`anc/audit_wave147_hilbert.py`, `anc/hostile_audit_wave147.py`, `anc/audit_wave160_hilbert.py`, `anc/hostile_audit_wave160.py`).**
- **10 standalone C99 auditors (`anc/*.c`, `10/10` compiling with `0` warnings under `clang -O3 -Wall -Wextra -Werror -std=c99`):**
  - `anc/audit_affine_hull_attack.c`
  - `anc/audit_wave122_full_hilbert.c`
  - `anc/audit_arena1_c99.c`
  - `anc/audit_wave128_c99.c`
  - `anc/audit_wave130_full_hilbert.c`
  - `anc/audit_wave135_c99.c`
  - `anc/hostile_referee_wave139.c`
  - `anc/hostile_super_wave_bht.c` (full-space unitarity, `45,664` concrete functions, `T = 4, 6, 8`, `SO(2)` `C_2`-tracked to `T = 8000`)
  - `anc/hostile_wallB_audit.c` (1-slot & multi-slot `U_3(K)`, Floquet velocities, `BIN-QROM` coined Grover wave)
  - `anc/hostile_wallB_e2e.c` (empty-database end-to-end `T_tot = T_init + T_run` physical quadrant walk)

## Independent Verification

```bash
# 1. Verify exact SHA-256 digests of all files
shasum -a 256 -c SHA256SUMS.txt

# 2. Compile and kernel-check all 11 standalone zero-import Lean 4.37.1 leaves
for f in anc/lean/*.lean; do
  lean "$f"
done

# 3. Run all 9 zero-dependency pure-Fraction Python verifiers
for f in anc/verify_wave*.py; do
  python3 -W error "$f"
done

# 4. Compile all 10 standalone C99 auditors with zero warnings
for f in anc/*.c; do
  clang -O3 -Wall -Wextra -Werror -std=c99 "$f" -lm -o "/tmp/$(basename "$f" .c)"
done
```

## License

- Code, Lean 4 formalizations, Python verifiers, JSON certificates, and C99/Python auditors (`anc/`): Apache License 2.0 (see `LICENSE`).
- Manuscript (`paper/main.tex`, `paper/main.pdf`) and audit reports (`HOSTILE_AUDIT_V5.md`, `HOSTILE_AUDIT_WAVE160.md`): Creative Commons Attribution 4.0 International (CC BY 4.0).
