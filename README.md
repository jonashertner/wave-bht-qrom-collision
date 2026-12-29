# Disproving BHT 4/27 Quantum Collision Optimality via Wave-BHT, Strict Regime Separation Below 8/27, and Sharp SHA-384 Bounds (`v2.0.0`)

**Author:** Jonas Hertner (Independent Researcher, Zurich, Switzerland; ORCID [0009-0009-4575-8521](https://orcid.org/0009-0009-4575-8521))  
**Date:** December 2026  
**MSC 2020:** `68Q12`, `94A60`, `68Q17`, `81P68`, `90C22`  

## Summary

For twenty-nine years, quantum collision finding has revolved around one conjectured universal constant: the Brassard-Hoyer-Tapp (BHT, 1997) collision rate of $(4/27)\,T^3/M \approx 0.148148\,T^3/M$ after $T$ queries to a random function with range size $M$. This independently hostile-audited `v2.0.0` monograph (38 pages A4, 3 figures, 15 tables, 8 standalone zero-import Lean 4.37.1 leaves totaling **75 exported theorems with 100% strictly empty axiom footprint `[]`**, 6 pure-`Fraction` verifiers, and zero-shared-code C99/Python auditors) disproves BHT `4/27` optimality across every quantum random oracle model, disproves Regime-I `8/27` optimality, smashes proven Regime-II `XOR-QROM` and concrete 48-byte `SHA-384` soundness bounds to `0.241165` and `0.226501`, resolves $d$-ary `SHA-384` Merkle binding completely, and proves exact structural obstructions at `8/45` (`SWAP-QROM` 3-irrep Johnson collapse) and `167281/500000 > 1/3` (universal single-query `XOR-DRO`).

### Headline Results (`v2.0.0`)

1. **Disproof of BHT `4/27` Optimality via `Wave-BHT` (All QROM Models):**
   - Exact symbolic proof in $\mathbb{Q}[\sqrt{2}]$: $C_{\mathrm{Wave\text{-}BHT}} \ge \frac{2512\sqrt{2}}{160875} + \frac{2033036168}{15383671875} = 0.154238 > \frac{4}{27} = 0.148148$ (`+4.11%`).
   - Predetermined $H$-independent unitary gates with zero-extra-query verified pair output (`CI`-only, strictly $T$ queries): **`0.157316`** at $T = 2000$ (`+6.19%` above `4/27`; optimal discrete `~0.1585`), hitting `10/M` vs. `9/M` at $T = 4$ and strict 6-query verified `32.71/M` vs. `30/M` at $T = 6$ in full-statevector C99 simulation.
2. **Disproof of Regime-I `8/27` Optimality via `Wave-AH` (`XOR-QROM`, $T = O(\log_2 M)$):**
   - Proves $C_{\mathrm{Wave\text{-}AH}} \ge 2 C_{\mathrm{Wave\text{-}BHT}} = 0.308476 > \frac{8}{27} = 0.296296$ (`+4.11%` in $\mathbb{Q}[\sqrt{2}]$; verified pair `0.314162` with 1-query shell-filtration readout, optimal discrete `0.3162`, squeezing Regime I into the `1.054x` window `[0.3162, 1/3]`).
3. **NEW in `v2.0.0`: Regime-II `XOR-QROM` Soundness Smashed to `15805 / 65536 = 0.241165`:**
   - Via the new **$\ell_2$-Sphere Walsh-Bias Energy Theorem**, Belovs-optimal linear zero-sqrt ramp, exact Paired-Energy Weighted-Average Lemma, and Sound Capped-Gram LP Spectral Bound, certifies unconditionally **`C_coll^{XOR, II} <= 15805 / 65536 = 0.241165`** (`-13.07%` below v1 `0.277420`, `-18.61%` below `8/27`, `-27.65%` below `1/3`, `3,844` pure-integer leaves).
4. **NEW in `v2.0.0`: Concrete 48-Byte NIST `SHA-384` Soundness Smashed to `0.226501464860` & Full Merkle Resolution:**
   - Globally certifies **`P_coll^{XOR}(2^{128}, 2^{384}) <= 3711 / 16384 + 1.638e-11 < 0.226501464860`** (`-12.22%` below v1 `0.258026`, `-15.54%` below `W_fixed(8/27) = 0.268164`, `-32.05%` below `1/3`, `+0.557` concrete security bits, `3,072` pure-integer leaves, `1.035e+16x` volumetric $\varepsilon$-net Chernoff margin).
   - **Plain level-tagged $d$-ary `SHA-384` Merkle binding (all $d \ge 2$, SPHINCS+/XMSS/LMS):** Proves `<= 0.226501464860` unconditionally via lowest-divergence-node + Zhandry's readout lemma (zero extra adversarial queries). For online-extractable zkVMs/FRI, documents the exact honest dichotomy (`0.268164` binary, `0.484405` ternary, `0.654823` 4-ary) and proves that pre-hashing child pointers via `H(0x02 || y)` restores full Regime-II damping.
5. **NEW in `v2.0.0`: Two Exact Structural Obstructions (`8/45` & `1/3`) + Complete Oracle Hierarchy:**
   - **`SWAP-QROM` ($S_M$-symmetric):** Exact `8/45` continuum limit (`187047 / 1048576 = 0.178382`, squeezing `SWAP-QROM` into `[0.1585, 0.1784]`, `1.125x`), plus a complete algebraic **3-Irrep Johnson-Scheme Averaging Collapse Theorem** proving for ALL $T \ge 1, r \ge 2$ that full 3-irrep $(G_0, G_1, G_2)$ SDPs collapse identically to 1-irrep `SWAP-DRO` (`8/45`), machine-checked over `Nat` in Lean 4 (`swap_3irrep_johnson_collapse_nat`, `[]` axioms).
   - **Universal `XOR-DRO` Obstruction Strictly Above `1/3`:** Explicit pure-rational 2-segment Pythagorean witness proving $C_{\mathrm{univ}}^{\mathrm{XOR\text{-}DRO}} \ge 167281 / 500000 = 0.334562 > 1/3$ (`3 * 167281 = 501843 > 500000`), showing any universal improvement below `1/3` requires multi-step / 2-query commutator control beyond single-query diagonal DRO potentials.

## Verification Layers

- **Eight standalone zero-import Lean 4.37.1 leaves (`anc/lean/*.lean`):** `2,497` total / `1,899` active lines, **`75` exported theorems**, `0` imports, `0` `sorry`, `0` warnings, `0` `native_decide`, **`100%` strictly empty axiom footprint `[]`**, all `8/8` verified by `lean` and external `leanchecker`.
- **Six zero-dependency Python stdlib pure-`Fraction` verifiers (`anc/verify_wave*.py`):** All `6/6` run cleanly under `python3 -W error` with zero floats and zero violations, globally certifying all 9 de Casteljau / polynomial certificates.
- **Zero-shared-code C99 & Python hostile referee auditors (`anc/hostile_referee_wave139.c`, `anc/hostile_audit_wave141b.py`):** Independently verify `Wave-BHT`, `Wave-AH`, `Wave 141B` spectral/MGF/Capped-Gram bounds, and 3-irrep Johnson collapse.

## Independent Verification

```bash
# 1. Verify exact SHA-256 digests
shasum -a 256 -c SHA256SUMS.txt

# 2. Compile and kernel-check all 8 standalone zero-import Lean 4.37.1 leaves
for f in anc/lean/*.lean; do
  lean "$f"
done

# 3. Run all 6 zero-dependency pure-Fraction Python verifiers
for f in anc/verify_wave*.py; do
  python3 -W error "$f"
done

# 4. Run the standalone C99 full-statevector hostile referee auditor
clang -O3 -Wall -Wextra -Werror -std=c99 anc/hostile_referee_wave139.c -lm -o /tmp/hostile_referee_wave139
/tmp/hostile_referee_wave139
```

## License

- Code, Lean 4 formalizations, Python verifiers, and C99/Python auditors (`anc/`): Apache License 2.0 (see `LICENSE`).
- Manuscript (`paper/main.tex`, `paper/main.pdf`): Creative Commons Attribution 4.0 International (CC BY 4.0).
