# Closing SWAP-QROM Quantum Collision Finding at 20/117, Unrestricted QROM Separations Below BHT (17/120), Sharp QROM Bounds at SHA-384 Parameters, and Memory-Bounded Collision Lower Bounds (`v6.0.0`)

Complete companion verification archive (**54 core verification files**: `paper/main.tex` + `43` allowed `anc/` files + `10` standalone C99 auditors, plus compiled pure-black-ink linearized blank-metadata `paper/main.pdf`, audit reports, and `SHA256SUMS.txt`) for QROM Paper #3 (`v6.0.0`, accompanying the 44-file HexagonMath source archive `wave-bht-qrom-collision-bounds-v6.zip`).

## Why Two Aligned Archives?

HexagonMath's `anc/` allowlist accepts `.lean`, `.py`, and `.json` files and rejects `.c` files. The HexagonMath source zip (`wave-bht-qrom-collision-bounds-v6.zip`) therefore bundles **44 allowed files** (`main.tex` + `12` `.lean` + `14` `.py` + `17` `.json`, zero `.c` files), while this public `v6.0.0` GitHub release archives the byte-identical `paper/main.tex`, the compiled pure-black-ink linearized blank-metadata `paper/main.pdf` (65 pages), all `43` allowed `anc/` files, all **10** standalone C99 finite-Hilbert auditors (`anc/*.c`, `10/10` compiling with `0` warnings under `clang -O3 -Wall -Wextra -Werror -std=c99`), the hostile audit reports (`HOSTILE_AUDIT_V6.md`, `HOSTILE_AUDIT_V5.md`, `HOSTILE_AUDIT_WAVE160.md`), and cryptographic `SHA256SUMS.txt`.

## Headline Results (`v6.0.0`)

1. **Exact Zero-Gap Closure of `SWAP-QROM` at `C_coll^SWAP = 20/117 = 0.170940` (`Super-Wave-BHT`):**
   - Coherent merging of collision-preserving table growth (`OLD-grow`) via $S_N$-symmetrized sorted slots and two-channel matched diffusion beats classical BHT (`4/27`) by exact `15/13` (`+15.3846%`), beats `Wave-BHT` (`~0.1585`), and surpasses `1/6` by exact `+1/234` across all four reversible QROM models (`SWAP`, Regime-II `XOR`, `MOD`, `BIN`).
   - Paired with our output-symmetric collision potential $Q_{\mathrm{sym}}$ (exact Beltrami limit `20/117`, certified pure-integer upper bound **`89859 / 524288 = 0.171392`**, `384` leaves), `SWAP-QROM` closes to zero asymptotic gap (certified ratio **`1.002646x`**, a `0.26%` gap).
   - Full-space unitary extensions verified on all `1,944` basis states of `(N = 4, M = 3)` (`<= 2.22e-16`), exhaustively averaged over all `45,664` concrete functions (`0` false positives), and `SO(2)` `C_2`-tracked circuit verified to `T = 8000` hitting `0.17089853`. Strict `CI`-only at `T = 4` is capped at `9/M`, with `OLD-grow` breakthroughs starting at `T = 6, 8`, while `2^{-Delta k}` coset decay keeps `Wave-AH` below `1/3`.
2. **Dynamic Physical Tightness of `kappa = 2.0` (`3`-State Coined Walsh-wave) & `2`-State `BIN-QROM` Coined Grover wave:**
   - Exact `3`-dimensional invariant subspace `U_3(K)^2 = I_3` and Floquet velocity saturation attain exact finite-`D` `kappa(D) = 2(D - 2)/(D - 1) -> 2.0` and Legendre dual `E(rho) = 2(1 - rho^2)`, verified end-to-end from the empty database counting all preparation queries (`kappa_E2E_ALL = 1.51377` at `D = 64, T_tot = 4520`), proving beating `0.20` at SHA-384 parameters requires joint collision-Walsh coupling.
3. **Sharp Regime-II `XOR-QROM`, Idealized 48-Byte SHA-384 Parameters, Merkle Binding, and Zero-`D_w` Sub-`1/3` Bounds:**
   - Regime-II `XOR-QROM`: **`7775 / 32768 = 0.237274`** (`66,565` leaves, `1.3881x` above `20/117`).
   - Idealized `XOR-QROM` at 48-byte SHA-384 parameters ($M = 2^{384}, T = 2^{128}$) and level-tagged $d$-ary Merkle binding ($d \ge 2$): **`116453 / 524288 = 0.222116470337`** (`74,781` leaves) plus audited 80-digit remainder `3.279451e-11 < 3.28e-11` certifies **`P_coll^XOR <= 0.222116470370`** (`1.2994x` above `20/117`, `33.37%` below `1/3`).
   - Zero-`D_w` Single-Mask + $Q_{\mathrm{sym}}$: **`349103 / 1048576 = 0.332931 < 1/3`** (`2,909` leaves), alongside the `16/27` `BIN-QROM` polynomial barrier and Regime-I parity cancellation (`40/117`).
4. **Unrestricted QROM Trichotomy, Sharp `sqrt(2)` `CStO` Ceiling, and Sub-BHT `17/120` `CLEAN/ERASURE-QROM` Separation (Section 11):**
   - Exact single-slot uncomputation-norm trichotomy for all `M >= 2`: `Z_M/XOR = 1`, `SWAP = 1 - 1/M^2` (degeneracy `3/4 = 3/4` at `M = 2`), `CLEAN/ERASURE = 1/M`.
   - Physical contraction `M_u^{(0)} = M_u P_phys` (`||M_u^{(0)}||_op = 1`) tightens single-slot `CStO` recording to **`sqrt(2) sqrt(r/M)`** across both `F_2^n` Walsh and `Z_M` complex cyclic characters (alongside `c_bot = +1` `(3/2) sqrt(r/M)` attained at `6 | M`), cross-checked on `9,724` direct `(M + 1) x (M + 1)` matrices with explicit full-fiber norm scope.
   - Computational-basis pinching collapse and all-`T` discrete SOS polynomials prove asymptotic **`C_coll^CLEAN <= 17/120 < 4/27 < 20/117`** via Zhandry's readout bridge, paired with the sharper exact analytic diagonal DRO floor **`1/8 = 0.125`** (Sturm-Liouville `0.128074`) and `13` exact sound-ceiling finite-`M` PSD certificates through `(24, 10^6)`.
5. **Memory-Bounded `S`-Qubit Quantum Collision & Multi-Collision Lower Bounds (Section 11, No Free Classical Memory):**
   - Falsifies naive Schmidt-rank progress measures on `Pi_coll^D` via Rank-1 Phase-Dumping (`S_ent = 0`) and single-step amplification.
   - Proves an explicit-constant Matrix-Chernoff `S`-qubit quantum-advice random-table collision bound yielding **`T^2 S >= Omega(N log(N S))`** (matching `S`-qubit BHT through `S = N^{1/3}` and beyond, alongside Chung-Guo-Liu-Qian FOCS 2020) and tight `S = 0` two-stage claw bound `<= 4 min((T_1 + 1)^2, (T_2 + 1)^2) / N`.
   - Proves via an untouched physical-state inhomogeneous Pascal recurrence and exponential-generating readout (`< (3/10)^m`, squaring to `< 11^{-m}`) that outputting or streaming `K` disjoint `k`-collisions obeys **`T^{2^k - 1} S_eff^{2^{k-1} - 1} >= Omega_k(K^{2^k - 1} N^{2^{k-1} - 1})`** for all `k >= 2` (recovering Hamoudi-Magniez 2021/2023 at `k = 2` and synthesizing Liu-Zhandry EUROCRYPT 2019 + Hamoudi-Magniez for `k >= 3`).

## Verification Layers (54 Core Verification Files + Pure-Black-Ink PDF & Audit Reports)

- **12 standalone zero-import Lean 4.37.1 leaves (`anc/lean/*.lean`):** `5,923` total / `4,593` active lines, **`107` exported theorems**, `0` imports, `0` `sorry`, `0` warnings, `0` custom axioms, `0` `native_decide`, **`100%` strictly empty axiom footprint `[]`**, `12/12` external `leanchecker` PASS.
- **10 zero-dependency Python stdlib exact-rational verifiers (`anc/verify_wave*.py` + `17` JSON certs):** Globally certify all `17` finite-mesh polynomial/LMI certificates (`144,639` flagship leaves), 80-digit remainders, exact `20/117` / `kappa = 2.0` / `T = 4, 6, 8, 20` identities, `9,724` direct `(M + 1) x (M + 1)` `CStO` matrices, `13` finite-`M` `CLEAN-QROM` PSD certs, and all Section 11 checks under `python3 -W error`.
- **4 Python finite-Hilbert and hostile auditors (`anc/audit_wave147_hilbert.py`, `anc/hostile_audit_wave147.py`, `anc/audit_wave160_hilbert.py`, `anc/hostile_audit_wave160.py`).**
- **10 standalone C99 auditors (`anc/*.c`, `10/10` compiling with `0` warnings under `clang -O3 -Wall -Wextra -Werror -std=c99`).**

## Independent Verification

```bash
# 1. Verify exact SHA-256 digests of all files
shasum -a 256 -c SHA256SUMS.txt

# 2. Compile and kernel-check all 12 standalone zero-import Lean 4.37.1 leaves
for f in anc/lean/*.lean; do
  lean "$f"
done

# 3. Run all 10 zero-dependency exact-rational Python verifiers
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
- Manuscript (`paper/main.tex`, `paper/main.pdf`) and audit reports (`HOSTILE_AUDIT_V6.md`, `HOSTILE_AUDIT_V5.md`, `HOSTILE_AUDIT_WAVE160.md`): Creative Commons Attribution 4.0 International (CC BY 4.0).
