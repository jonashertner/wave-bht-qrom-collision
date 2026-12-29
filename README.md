# Disproving BHT 4/27 Quantum Collision Optimality via Wave-BHT, Strict Regime Separation Below 8/27, Output-Coupled Q_sym Bounds Below 8/45, and Sharp SHA-384 Bounds (`v3.0.0`)

**Author:** Jonas Hertner (Independent Researcher, Zurich, Switzerland; ORCID [0009-0009-4575-8521](https://orcid.org/0009-0009-4575-8521))  
**Date:** December 2026  
**MSC 2020:** `68Q12`, `94A60`, `68Q17`, `81P68`, `90C22`  

## Summary

For twenty-nine years, quantum collision finding has revolved around one conjectured universal constant: the Brassard-Hoyer-Tapp (BHT, 1997) collision rate of $(4/27)\,T^3/M \approx 0.148148\,T^3/M$ after $T$ queries to a random function with range size $M$. This independently hostile-audited `v3.0.0` monograph (44 pages A4, 3 figures, 16 tables, **9 standalone zero-import Lean 4.37.1 leaves totaling 82 exported theorems with 100% strictly empty axiom footprint `[]`**, 7 zero-dependency pure-`Fraction` verifiers, and zero-shared-code C99/Python hostile auditors) disproves BHT `4/27` optimality across every quantum random oracle model, disproves Regime-I `8/27` optimality, **shatters the `8/45` `SWAP-QROM` barrier down to exact `20/117 = 0.170940` (`22547/131072 = 0.172020` globally certified)** via the new Output-Symmetric Collision Potential `Q_sym(S)`, determines Kadlec's exact universal `XOR-DRO` Bellman constant **`40/117 = 0.341880 > 1/3`**, and smashes proven Regime-II `XOR-QROM` and concrete 48-byte NIST `SHA-384` soundness bounds to **`0.239471`** and **`< 0.223549962061`**.

### Headline Results (`v3.0.0`)

1. **Disproof of BHT `4/27` Optimality via `Wave-BHT` (All QROM Models):**
   - Exact symbolic proof in $\mathbb{Q}[\sqrt{2}]$: $C_{\mathrm{Wave\text{-}BHT}} \ge \frac{2512\sqrt{2}}{160875} + \frac{2033036168}{15383671875} = 0.154238 > \frac{4}{27} = 0.148148$ (`+4.11%`).
   - Predetermined $H$-independent unitary gates with zero-extra-query verified pair output (`CI`-only, strictly $T$ queries): **`0.157316`** at $T = 2000$ (`+6.19%` above `4/27`; optimal discrete `~0.1585`), hitting `10/M` vs. `9/M` at $T = 4$ and strict 6-query verified `32.71/M` vs. `30/M` at $T = 6$ in full-statevector C99 simulation.
2. **Disproof of Regime-I `8/27` Optimality via `Wave-AH` (`XOR-QROM`, $T = O(\log_2 M)$):**
   - Proves $C_{\mathrm{Wave\text{-}AH}} \ge 2 C_{\mathrm{Wave\text{-}BHT}} = 0.308476 > \frac{8}{27} = 0.296296$ (verified pair `0.314162` with 1-query shell-filtration readout, optimal discrete `0.3162`, squeezing Regime I into the `1.054x` window `[0.3162, 1/3]`).
3. **NEW in `v3.0.0`: Output-Symmetric Potential `Q_sym(S)` Shatters the `8/45` `SWAP-QROM` Barrier to Exact `20/117 = 0.170940` (`0.172020` Certified):**
   - While output-diagonal 3-irrep Johnson potentials collapse identically to `8/45 = 0.177778` (`swap_3irrep_johnson_collapse_nat`, `[]` axioms), coupling the colliding pair to the output register `Y` via `Q_sym(S) = sum_{z in S} Q_z(S)` (`0 <= Q_sym <= 2 I`) solves the exact Weierstrass Beltrami limit **`C_SWAP^(Q_sym) = 20/117 = 0.170940... < 8/45`** (`-3.85%`), proves Kadlec's exact universal `XOR-DRO` Bellman constant equals **`40/117 = 0.341880... > 1/3`**, and globally certifies **`C_coll^SWAP <= 22547 / 131072 = 0.172020`** (`248` pure-int leaves, squeezing `SWAP-QROM` into the **`1.085x`** window `[0.1585, 0.1720]`).
4. **NEW in `v3.0.0`: Regime-II `XOR-QROM` Smashed to `7847 / 32768 = 0.239471` and Concrete 48-Byte NIST `SHA-384` Smashed to `< 0.223549962061`:**
   - Fusing `Q_sym(S)` with the $\ell_2$-Sphere Walsh-Bias Energy Theorem via a zero-singularity `4x4` Schur factorization (`P >= 2^{-20} > 0` certified globally) yields:
     - **Regime-II `XOR-QROM`:** **`C_coll^{XOR, II} <= 7847 / 32768 = 0.239471`** (`-19.18%` below `8/27`, `-28.16%` below `1/3`, `81,601` pure-int leaves).
     - **Concrete 48-byte NIST `SHA-384` (`T = 2^{128}, M = 2^{384}`):** **`P_coll^{XOR}(2^{128}, 2^{384}) <= 1875273 / 8388608 + 1.642e-11 < 0.223549962061`** (`-32.94%` below Zhandry `1/3`, `-16.64%` below `W_fixed(8/27)`, `+0.5764` concrete security bits, `88,944` pure-int leaves, full combined `D_w + Q_sym` remainder budget verified).
     - **Plain level-tagged $d$-ary `SHA-384` Merkle binding (all $d \ge 2$):** Unconditionally inherits `< 0.223549962061` with zero extra adversarial queries; for online-extractable zkVMs/FRI, pre-hashing child pointers via `H(0x02 || y)` restores full Regime-II damping.
5. **Exact Regime-I vs. Regime-II Single-Mask Boundary:**
   - Proves exact `s^2 = 0` Regime-I collapse (`40/117 > 1/3` even with `Q_sym`), while Regime-II Single-Mask + `Q_sym` (zero `D_w`) breaks `1/3` in continuum (`0.33245 < 1/3`) and globally certifies **`11208715 / 33554432 = 0.334046`** (beating the universal `XOR-DRO` `167281/500000` wall).

## Verification Layers

- **Nine standalone zero-import Lean 4.37.1 leaves (`anc/lean/*.lean`):** `3,260` total / `2,493` active lines, **`82` exported theorems**, `0` imports, `0` `sorry`, `0` warnings, `0` `native_decide`, **`100%` strictly empty axiom footprint `[]`**, all `9/9` verified by `lean` and external `leanchecker`.
- **Seven zero-dependency Python stdlib pure-`Fraction` verifiers (`anc/verify_wave*.py`):** All `7/7` run cleanly under `python3 -W error` with zero floats and zero violations.
- **Zero-shared-code C99 & Python hostile referee auditors (`anc/hostile_referee_wave139.c`, `anc/hostile_audit_wave141b.py`, `anc/hostile_audit_wave147.py`):** Independently verify `Wave-BHT`, `Wave-AH`, `Wave 141B`, and `Wave 147` `Q_sym`.

## Independent Verification

```bash
# 1. Verify exact SHA-256 digests
shasum -a 256 -c SHA256SUMS.txt

# 2. Compile and kernel-check all 9 standalone zero-import Lean 4.37.1 leaves
for f in anc/lean/*.lean; do
  lean "$f"
done

# 3. Run all 7 zero-dependency pure-Fraction Python verifiers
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
