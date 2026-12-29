# Disproving BHT 4/27 Quantum Collision Optimality via Wave-BHT, Breaking 8/45 via Output-Symmetric Potentials, and Sharp QROM Bounds at SHA-384 Parameters (`v4.0.0`)

**Author:** Jonas Hertner (Independent Researcher, Zurich, Switzerland; ORCID [0009-0009-4575-8521](https://orcid.org/0009-0009-4575-8521))  
**Date:** December 2026  
**MSC 2020:** `68Q12`, `94A60`, `68Q17`, `81P68`, `90C22`  

## Summary

For twenty-nine years, quantum collision finding has revolved around one conjectured constant: the Brassard-Hoyer-Tapp (BHT, 1997) collision rate $(4/27)\,T^3 / M \approx 0.148148\,T^3 / M$ after $T$ queries to a random function of range size $M$. This hostile-audited `v4.0.0` monograph (50 pages A4, 3 figures, 16 tables, 21 references) disproves BHT `4/27` optimality across every quantum random oracle model (`SWAP-QROM`, Regime-II `XOR-QROM`, `MOD-QROM`, and `BIN-QROM`) and disproves `8/27` optimality in Regime I of `XOR-QROM`, while proving the sharpest certified upper bounds across all four oracles and at 48-byte SHA-384 parameters strictly in the idealized `XOR-QROM` (not as a standard-model proof for concrete SHA-384).

## Archive Split (HexagonMath 39-File Zip vs. Full 46-File Companion Release `v4.0.0`)

HexagonMath's `anc/` allowlist accepts `.lean`, `.py`, and `.json` files, and rejects `.c` files (`HTTP 422`). Rather than renaming any file, we publish two transparently aligned archives:

- **HexagonMath Source Archive (`39` clean files):** `main.tex` plus `38` allowed files in `anc/` (`10` `.lean` leaves, `8` pure-`Fraction` `.py` verifiers, `16` `.json` certificates, and `4` `.py` finite-Hilbert/hostile auditors; zero `.c` files).
- **This GitHub Companion Release (`v4.0.0`, full `46`-file verification archive + PDF + audit report):** Includes the identical `paper/main.tex` and all `38` `anc/` files from the HexagonMath zip, **plus all `7` standalone C99 finite-Hilbert auditors (`anc/*.c`)**, the compiled linearized blank-metadata `paper/main.pdf`, the zero-shared-code audit report `HOSTILE_AUDIT_WAVE160.md`, and cryptographic `SHA256SUMS.txt`.

### Headline Results (`v4.0.0`)

1. **Disproof of BHT `4/27` Optimality via `Wave-BHT` (All QROM Models):**
   - Exact symbolic proof in $\mathbb{Q}[\sqrt{2}]$: $C_{\mathrm{Wave\text{-}BHT}} \ge 0.154238 > 4/27 = 0.148148$ (`+4.11%`).
   - Strictly $T$-query verified colliding pair output (`CI`-only, zero extra readout query): **`0.157316`** at $T = 2000$ (`+6.19%`; numerical continuum estimate `~0.1585`).
2. **Disproof of Regime-I `8/27` Optimality via `Wave-AH` (`XOR-QROM`, $T = O(\log_2 M)$):**
   - Exact proof $C_{\mathrm{Wave\text{-}AH}} \ge 0.308476 > 8/27 = 0.296296$ (finite-$T$ verified pair `0.314162`; numerical discrete estimate `~0.3162`).
3. **`SWAP-QROM` + `Q_sym` Record & Full $S_N \times S_M$-Commutant Wall (`v4.0.0`):**
   - Exact Beltrami optimum **`20/117 = 0.170940 < 8/45`**, backed by the **Full Support-Local $S_N \times S_M$-Commutant Wall** locking every 1-step support-local potential to $\ge 20/117 > 1/6$ (pure-rational 3-segment witness `390171646134169/2304000000000000 = 0.169345 > 1/6`).
   - Pure-integer certification proves **`C_coll^SWAP <= 89859 / 524288 = 0.171392`** (`384` leaves, within `+0.265%` of `20/117`).
4. **Regime-II `XOR-QROM` Record & Exact $\mathrm{GL}(d, 2)$ Static Single-Slot Wall (`v4.0.0`):**
   - Fusing the $\ell_2$-Sphere Walsh-Bias Energy Theorem ($a_0 = 1/128, K_{\max} = 32795$) with `Q_sym` certifies **`7775 / 32768 = 0.237274`** (`66,565` leaves, **`1.497x`** above `Wave-BHT`), paired with the exact universal $\mathrm{GL}(d, 2)$ static single-slot $\kappa \to 2.0$ tightness wall.
5. **Idealized `XOR-QROM` at 48-Byte SHA-384 Parameters ($M = 2^{384}, T = 2^{128}$) & Level-Tagged $d$-Ary Merkle Binding ($d \ge 2$):**
   - Exact certificate objective **`116453 / 524288 = 0.222116470337`** (`74,781` leaves) plus hardened factor-8 `DN` 80-digit remainder **`3.279451e-11 < 3.28e-11`** certifies **`P_coll^XOR(2^{128}, 2^{384}) <= 0.222116470370`** (`33.37%` below `1/3`), strictly in the idealized QROM rather than concrete SHA-384 cryptanalysis.
6. **First Strictly Sub-`1/3` Single-Mask + `Q_sym` Bound (Zero `D_w`) & Regime-I 2-Step Obstruction (`v4.0.0`):**
   - Regime-I 2-step $O_H U O_H$ analysis proves exact single-slot probability `4(1 - r/M)^2(r/M)` for `r <= M/4` with `Z_w = +-r` parity cancellation back to `40/117`.
   - Regime-II Single-Mask + `Q_sym` certifies **`349103 / 1048576 = 0.332931 < 1/3`** (`2,909` leaves, zero Walsh-bias damping `D_w`).

## Verification Layers (Full 46-File Archive)

- **10 standalone zero-import Lean 4.37.1 leaves (`anc/lean/*.lean`):** `4,057` total / `3,089` active lines, **`91` exported theorems**, `0` imports, `0` `sorry`, `0` warnings, `0` custom axioms, `0` `native_decide`, **`100%` strictly empty axiom footprint `[]`**, `10/10` external `leanchecker` PASS (checking core algebraic, SOS, combinatorial, Chernoff, and 25-point hierarchy identities; infinite-dimensional Hilbert-space reductions are proved in `paper/main.tex`).
- **8 zero-dependency Python stdlib pure-`Fraction` verifiers (`anc/verify_wave*.py` + `16` JSON certs):** Globally certify all `17` finite-mesh certificates (`144,639` Wave 160 leaves) and 80-digit remainders under `python3 -W error`.
- **4 Python finite-Hilbert and hostile auditors (`anc/audit_wave147_hilbert.py`, `anc/hostile_audit_wave147.py`, `anc/audit_wave160_hilbert.py`, `anc/hostile_audit_wave160.py`):** Independent full-Hilbert, commutant-pinching (`r = 3, 4, 5`), `GL(d, 2)` SDP, 2-step BSS, and zero-shared-code Bezier audits.
- **7 standalone C99 auditors (`anc/*.c`, archived in this GitHub release):**
  - `anc/audit_affine_hull_attack.c`
  - `anc/audit_wave122_full_hilbert.c`
  - `anc/audit_arena1_c99.c`
  - `anc/audit_wave128_c99.c`
  - `anc/audit_wave130_full_hilbert.c`
  - `anc/audit_wave135_c99.c`
  - `anc/hostile_referee_wave139.c`

## Independent Verification

```bash
# 1. Verify exact SHA-256 digests of all files
shasum -a 256 -c SHA256SUMS.txt

# 2. Compile and kernel-check all 10 standalone zero-import Lean 4.37.1 leaves
for f in anc/lean/*.lean; do
  lean "$f"
done

# 3. Run all 8 zero-dependency pure-Fraction Python verifiers
for f in anc/verify_wave*.py; do
  python3 -W error "$f"
done

# 4. Compile all 7 standalone C99 auditors with zero warnings
for f in anc/*.c; do
  clang -O3 -Wall -Wextra -Werror -std=c99 "$f" -lm -o "/tmp/$(basename "$f" .c)"
done
```

## License

- Code, Lean 4 formalizations, Python verifiers, JSON certificates, and C99/Python auditors (`anc/`): Apache License 2.0 (see `LICENSE`).
- Manuscript (`paper/main.tex`, `paper/main.pdf`) and audit report (`HOSTILE_AUDIT_WAVE160.md`): Creative Commons Attribution 4.0 International (CC BY 4.0).
