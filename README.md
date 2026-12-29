# Disproving BHT 4/27 Quantum Collision Optimality via Wave-BHT, Strict Regime Separation Below 8/27, and Sharp SHA-384 Bounds

**Author:** Jonas Hertner (Independent Researcher, Zurich, Switzerland; ORCID [0009-0009-4575-8521](https://orcid.org/0009-0009-4575-8521))  
**Date:** December 2026  
**MSC 2020:** `68Q12`, `94A60`, `68Q17`, `81P68`, `90C22`  

## Summary

For twenty-nine years, quantum collision finding has revolved around one conjectured universal constant: the Brassard-Hoyer-Tapp (BHT, 1997) collision rate of $(4/27)\,T^3/M \approx 0.148148\,T^3/M$ after $T$ queries to a random function with range size $M$. This work disproves BHT `4/27` optimality across every quantum random oracle model (`SWAP-QROM`, Regime-II `XOR-QROM`, `MOD-QROM`, and `BIN-QROM`), disproves the optimality of `8/27` in Regime I of `XOR-QROM`, and establishes the sharpest machine-checked upper bounds across all four oracle rungs and non-asymptotic 48-byte `SHA-384`.

### Core Results

1. **Disproof of BHT `4/27` Optimality via `Wave-BHT` (All QROM Models):**
   - `Wave-BHT` replaces BHT's hard classical/Grover phase split with a coherent superposition of recorded table prefix lengths driven directly by the oracle, letting bipartite Grover ping-pong accumulate collision amplitude coherently across all arrival times.
   - **Exact symbolic proof in $\mathbb{Q}[\sqrt{2}]$:** $C_{\mathrm{Wave\text{-}BHT}} \ge \frac{2512\sqrt{2}}{160875} + \frac{2033036168}{15383671875} = 0.154238 > \frac{4}{27} = 0.148148$ (`+4.11%`).
   - **Zero-extra-query verified pair output (`CI`-only, strictly $T$ queries):** Using predetermined $H$-independent unitary gates and last-step idle preservation on recorded collisions, `Wave-BHT` outputs an explicit verified colliding pair $(x_a, x_b)$ ($x_a \ne x_b, H(x_a) = H(x_b)$) at rate **`0.157316`** (`T = 2000`, `+6.19%` above `4/27`; optimal discrete `~0.1585`), hitting `10/M` vs. `9/M` at $T = 4$ and strict 6-query verified `32.71/M` vs. `30/M` at $T = 6$ in full-statevector simulation.
2. **Disproof of Regime-I `8/27` Optimality via `Wave-AH` (`XOR-QROM`, $T = O(\log_2 M)$):**
   - Pairing the coherent prefix wave with a 50/50 parity start, nested coset states, and an explicit 1-query shell-filtration readout proves $C_{\mathrm{Wave\text{-}AH}} \ge 2 C_{\mathrm{Wave\text{-}BHT}} = 0.308476 > \frac{8}{27} = 0.296296$ (`+4.11%` in $\mathbb{Q}[\sqrt{2}]$; fixed-gate verified pair `0.314162` at $T = 2001$, optimal discrete `0.3162`, squeezing Regime I into the `1.054x` window `[0.3162, 1/3]`, and reproducing the exact golden-ratio $T = 4$ optimum $(7 + 3\sqrt{5})/M$).
3. **Sharp Machine-Checked Upper Bounds Across All Four Oracle Rungs and `SHA-384`:**
   - **`SWAP-QROM` ($S_M$-symmetric):** Exact single-slot DRO continuum limit $8/45 - f(s_1) = \frac{2}{1215}(3 - 5 s_1)^2(12 - 5 s_1) \ge 0$ (`8/45 = 0.177778`), certified globally at **`187047 / 1048576 = 0.178382`** (`264` pure-integer leaves, squeezing `SWAP-QROM` into `[0.1585, 0.1784]`, `1.125x`).
   - **Regime-II `XOR-QROM` ($T \gg \log_2 M$):** Certified strict separation **`18181 / 65536 = 0.277420`** (`-6.37%` below `8/27`, continuum `0.2578`, `2,043` pure-integer leaves).
   - **Non-asymptotic 48-byte `SHA-384`:** Certified **`P_coll^{XOR}(2^{128}, 2^{384}) <= 0.258026123049`** (`8455 / 32768 + 2.42e-12`, beating even the $W_{\mathrm{fixed}}(8/27)$ cap `0.268164` by `-3.78%`, `2,126` leaves).
   - **`BIN-QROM` Polynomial-Method Barrier:** Unconditional `16/27` barrier (Zhandry $\mathrm{SR}_r$ sharp constant `16/9`), all-codimension Regime-II stability ($S(d) R_d^* \le 6 - 3\sqrt{3} < 1$), and universal cusp records `11005/32768` and `10253/32768`.

## Verification Layers

- **Seven standalone zero-import Lean 4.37.1 leaves (`anc/lean/*.lean`):** `1,930` total / `1,447` active lines, **`68` exported theorems**, `0` imports, `0` `sorry`, `0` warnings, `0` `native_decide`, **`100%` strictly empty axiom footprint `[]`**, verified by `lean` and external `leanchecker`.
- **Five zero-dependency Python stdlib pure-`Fraction` verifiers (`anc/verify_wave*.py`):** Run cleanly under `python3 -W error` with zero external packages and zero violations.
- **Zero-shared-code C99 full-statevector hostile referee auditor (`anc/hostile_referee_wave139.c`):** Compiles cleanly under `clang -O3 -Wall -Wextra -Werror -std=c99` and validates `Wave-BHT` and `Wave-AH` with literal random hash functions $H : [N] \to [M]$, strict query accounting (`assert(queries_used <= T)`), and verified colliding pair output.

## Independent Verification

```bash
# 1. Verify exact SHA-256 digests
shasum -a 256 -c SHA256SUMS.txt

# 2. Compile and kernel-check all 7 standalone zero-import Lean 4.37.1 leaves
for f in anc/lean/*.lean; do
  lean "$f"
done

# 3. Run all 5 pure-Fraction Python verifiers
for f in anc/verify_wave*.py; do
  python3 -W error "$f"
done

# 4. Run the standalone C99 full-statevector hostile referee auditor
clang -O3 -Wall -Wextra -Werror -std=c99 anc/hostile_referee_wave139.c -lm -o /tmp/hostile_referee_wave139
/tmp/hostile_referee_wave139
```

## License

- Code, Lean 4 formalizations, Python verifiers, and C99 auditor (`anc/`): Apache License 2.0 (see `LICENSE`).
- Manuscript (`paper/main.tex`, `paper/main.pdf`): Creative Commons Attribution 4.0 International (CC BY 4.0).
