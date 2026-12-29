#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

/*
 * Wave 122 Prong 1: Exact Dense Statevector Verification of the
 * Affine-Hull W_fixed Collision Attack in the XOR-QROM!
 *
 * Protocol for any k >= 1 with L = 2^(k-1) < M and T = k + m queries:
 *   Phase 1 (k classical queries):
 *     Query x_1, ..., x_k classically -> obtain y_1, ..., y_k in F_2^n.
 *     If any pair collides in Phase 1, win immediately!
 *     Otherwise (if affinely independent, w.p. 1 - O(2^k / M)), the affine hull
 *       V = y_1 + span(y_2 ^ y_1, ..., y_k ^ y_1)
 *     is an EXACT (k - 1)-dimensional affine coset of size L = 2^(k - 1) in F_2^n!
 *     Let A be an explicit (n - k + 1) x n full-rank parity-check matrix over F_2
 *     for the linear subspace V_0 = span(y_2 ^ y_1, ..., y_k ^ y_1), and let
 *     s = A * y_1 in F_2^{n - k + 1}. Then:
 *       y in V  <==>  A * y == s  <==>  A * (y ^ y_1) == 0!
 *   Phase 2 (m = T - k XOR-QROM queries on fresh domain X_fresh of size N):
 *     Run the 1-query Subspace XOR-Walk W_fixed on the quotient F_2^n / V_0
 *     (dimension d_q = n - k + 1, size K = M / L = 2^{d_q}), shifted by syndrome s!
 *     Explicitly, the adversary uses ONLY output register states supported on the
 *     annihilator masks u in V_0^perp (size K = M / L), with phases (-1)^{u . y_1}:
 *       |hat{0}_s> = (1/sqrt(K)) sum_{u in V_0^perp} (-1)^{u . y_1} |hat{u}>   ?
 *     Wait: in the quotient basis q = A * y in {0..K-1}:
 *       O_H |x>|q_reg> -> |x>|q_reg ^ (A * H(x))> (implemented with 1 XOR-QROM query
 *       by preparing the dual basis of V_0^perp on the n-bit Y register and applying
 *       O_H once, since O_H |x>|hat{u}> = (-1)^{u . H(x)} |x>|hat{u}> = (-1)^{w . (A * H(x))} |x>|hat{u}>
 *       where u = A^T w!!).
 *     Notice: this 1-query unitary is 100% blind to the coordinates INSIDE V!
 *     We simulate it on the FULL N * M Hilbert space (not just the quotient!) to
 *     verify with ZERO shortcuts that:
 *       (a) It uses ONLY standard XOR-QROM queries O_H |x>|y> = |x>|y ^ H(x)>,
 *       (b) Norm is preserved to 1e-13,
 *       (c) Exact collision probability Pr[H(x) in {y_1..y_k}] == (k/L) * Pr[H(x) in V],
 *       (d) Leading constant beats 4/27 = 0.148148 and approaches 8/27 = 0.296296!
 */

static uint64_t rng_state = 0x5eed122c011cafe1ULL;
static uint32_t xrand(void) {
    uint64_t z = (rng_state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return (uint32_t)(z ^ (z >> 31));
}

static int parity(uint32_t x) {
    return __builtin_popcount(x) & 1;
}

/* Compute an explicit basis for the annihilator V_0^perp of d_v = k-1 vectors v[0..d_v-1] in F_2^n.
 * Returns dimension d_q = n - rank(v), storing d_q basis masks in basis_perp[0..d_q-1]. */
static int compute_annihilator_basis(int n, const uint32_t *vecs, int n_vecs, uint32_t *basis_perp) {
    /* Row-reduce vecs (n_vecs x n) into RREF */
    uint32_t mat[32];
    int pivot_col[32];
    int rank = 0;
    for (int i = 0; i < n_vecs; i++) mat[i] = vecs[i];
    for (int col = 0; col < n && rank < n_vecs; col++) {
        int piv = -1;
        for (int r = rank; r < n_vecs; r++) {
            if ((mat[r] >> col) & 1u) { piv = r; break; }
        }
        if (piv < 0) continue;
        uint32_t tmp = mat[rank]; mat[rank] = mat[piv]; mat[piv] = tmp;
        for (int r = 0; r < n_vecs; r++) {
            if (r != rank && ((mat[r] >> col) & 1u)) mat[r] ^= mat[rank];
        }
        pivot_col[rank++] = col;
    }
    int is_piv[32] = {0};
    for (int r = 0; r < rank; r++) is_piv[pivot_col[r]] = 1;

    int dq = 0;
    for (int col = 0; col < n; col++) {
        if (is_piv[col]) continue;
        uint32_t u = (1u << col);
        for (int r = 0; r < rank; r++) {
            if ((mat[r] >> col) & 1u) u |= (1u << pivot_col[r]);
        }
        /* Sanity check: u . vecs[i] == 0 for all i */
        for (int i = 0; i < n_vecs; i++) {
            if (parity(u & vecs[i]) != 0) {
                fprintf(stderr, "Annihilator bug!\n");
                exit(1);
            }
        }
        basis_perp[dq++] = u;
    }
    return dq;
}

/* FULL N*M Hilbert space simulation of Affine-Hull W_fixed using ONLY raw O_H |x>|y> = |x>|y^H(x)>!
 * Let V = y1 + V_0, with basis_perp[0..dq-1] spanning V_0^perp (size K = 2^dq).
 * In the standard basis of Y (size M = 2^n), the two quotient walk states are:
 *   |hat0_s> = |hat{0}> = (1/sqrt(M)) sum_y |y>
 *     (Wait: in Walsh basis, |hat{0}> is the trivial mask u=0, which is FIXED by O_H!
 *      And for u in V_0^perp \ {0}, (-1)^{u . y1} |hat{u}> gets phase (-1)^{u . (H(x) ^ y1)},
 *      which is +1 for ALL u in V_0^perp iff H(x) in V, and averages to -1/(K-1) if H(x) not in V!!)
 *   |unz_s> = (1/sqrt(K - 1)) sum_{u in V_0^perp \ {0}} (-1)^{u . y1} |hat{u}>!
 * Look how clean that is in the STANDARD basis of Y:
 *   <y | hat0_s> = 1 / sqrt(M)
 *   <y | unz_s>  = (1 / sqrt(M * (K - 1))) * ( (K - 1) if y in V else -1 )!!
 *   (Check: sum_{u in V_0^perp} (-1)^{u . (y ^ y1)} = K if y in V else 0! Subtracting u=0 gives K-1 if y in V else -1!)
 * Notice: BOTH |hat0_s> and |unz_s> depend ONLY on (V_0, y1) known after Phase 1, are orthonormal,
 * and O_H |x>|y> = |x>|y ^ H(x)> is the LITERAL RAW XOR-QROM ORACLE!!
 */
static void sim_full_hilbert_affine_hull(int n, int N, int k, int m_walk, int n_trials) {
    int M = 1 << n;
    double *hat0 = (double *)malloc((size_t)M * sizeof(double));
    double *unz  = (double *)malloc((size_t)M * sizeof(double));
    double *psi  = (double *)malloc((size_t)(N * M) * sizeof(double));
    double *tmp  = (double *)malloc((size_t)(N * M) * sizeof(double));
    double *avg  = (double *)malloc((size_t)M * sizeof(double));
    uint32_t *H  = (uint32_t *)malloc((size_t)N * sizeof(uint32_t));

    double sum_p_V = 0.0, sum_p_coll = 0.0, max_norm_err = 0.0;
    int used_trials = 0;

    for (int tr = 0; tr < n_trials; tr++) {
        /* Phase 1: sample k random outputs y[0..k-1] in F_2^n (check affine independence) */
        uint32_t y1[32], diff[32], basis_perp[32];
        int p1_coll = 0;
        for (int i = 0; i < k; i++) {
            y1[i] = xrand() & (uint32_t)(M - 1);
            for (int j = 0; j < i; j++) if (y1[i] == y1[j]) p1_coll = 1;
        }
        if (p1_coll) {
            sum_p_coll += 1.0;
            sum_p_V += 1.0;
            used_trials++;
            continue;
        }
        for (int i = 1; i < k; i++) diff[i - 1] = y1[i] ^ y1[0];
        int dq = compute_annihilator_basis(n, diff, k - 1, basis_perp);
        int K = 1 << dq;
        if (K < 2) continue;

        /* Build exact standard-basis vectors |hat0> and |unz_0> for the LINEAR subspace V_0!
         * Note: Applying the free adversary unitary X_{y1[0]} on register Y immediately after
         * each O_H query (i.e. |x>|y> -> |x>|y ^ H(x) ^ y1[0]>) shifts the affine coset
         * V = y1[0] + V_0 onto the linear subspace V_0 with ZERO extra queries!
         * Check: H(x) in V  <==>  (H(x) ^ y1[0]) in V_0! */
        double inv_sqM = 1.0 / sqrt((double)M);
        double inv_sqMK1 = 1.0 / sqrt((double)M * (double)(K - 1));
        int inV0_cnt = 0;
        uint8_t *inS = (uint8_t *)calloc((size_t)M, 1);
        for (int i = 0; i < k; i++) inS[y1[i]] = 1;
        for (int y = 0; y < M; y++) {
            int ok = 1;
            for (int b = 0; b < dq; b++) {
                if (parity(basis_perp[b] & (uint32_t)y) != 0) { ok = 0; break; }
            }
            hat0[y] = inv_sqM;
            unz[y]  = ok ? ((double)(K - 1) * inv_sqMK1) : (-inv_sqMK1);
            if (ok) inV0_cnt++;
        }
        int L = M / K;
        if (inV0_cnt != L) { fprintf(stderr, "Coset size mismatch %d vs %d\n", inV0_cnt, L); exit(1); }

        /* Sample fresh random oracle H[0..N-1] */
        for (int x = 0; x < N; x++) H[x] = xrand() & (uint32_t)(M - 1);

        /* Initial state: |s_X> \otimes (|hat0> - |unz>) / sqrt(2) */
        double inv_sqN = 1.0 / sqrt((double)N);
        double inv_sq2 = 1.0 / sqrt(2.0);
        for (int x = 0; x < N; x++) {
            for (int y = 0; y < M; y++) {
                psi[x * M + y] = inv_sqN * inv_sq2 * (hat0[y] - unz[y]);
            }
        }

        /* Run m_walk RAW XOR-QROM queries O_H followed by free local shift X_{y1[0]} on Y! */
        for (int step = 1; step <= m_walk; step++) {
            for (int x = 0; x < N; x++) {
                uint32_t eff_hx = H[x] ^ y1[0];
                for (int y = 0; y < M; y++) tmp[x * M + (y ^ (int)eff_hx)] = psi[x * M + y];
            }
            if (step == 1) {
                /* Local SWAP(|hat0> <-> |unz>) on Y */
                for (int x = 0; x < N; x++) {
                    double c0 = 0.0, cnz = 0.0;
                    for (int y = 0; y < M; y++) {
                        c0  += hat0[y] * tmp[x * M + y];
                        cnz += unz[y]  * tmp[x * M + y];
                    }
                    for (int y = 0; y < M; y++) {
                        psi[x * M + y] = tmp[x * M + y] + (cnz - c0) * hat0[y] + (c0 - cnz) * unz[y];
                    }
                }
            } else {
                /* Global W_fixed reflection on (X, Y) */
                for (int y = 0; y < M; y++) avg[y] = 0.0;
                for (int x = 0; x < N; x++) {
                    for (int y = 0; y < M; y++) avg[y] += tmp[x * M + y];
                }
                for (int y = 0; y < M; y++) avg[y] /= (double)N;
                double c0_par = 0.0;
                for (int y = 0; y < M; y++) c0_par += hat0[y] * avg[y];
                for (int x = 0; x < N; x++) {
                    double c0_p = 0.0, cnz_p = 0.0;
                    for (int y = 0; y < M; y++) {
                        double vp = tmp[x * M + y] - avg[y];
                        c0_p  += hat0[y] * vp;
                        cnz_p += unz[y]  * vp;
                    }
                    for (int y = 0; y < M; y++) {
                        double vp = tmp[x * M + y] - avg[y];
                        double r_par  = 2.0 * c0_par * hat0[y] - avg[y];
                        double r_perp = 2.0 * c0_p * hat0[y] + 2.0 * cnz_p * unz[y] - vp;
                        psi[x * M + y] = r_par + r_perp;
                    }
                }
            }
        }

        /* Measure X and check whether H[x] in V and whether H[x] in {y_1..y_k} (TRUE COLLISION!) */
        double pV = 0.0, pC = 0.0, nrm = 0.0;
        for (int x = 0; x < N; x++) {
            double px = 0.0;
            for (int y = 0; y < M; y++) px += psi[x * M + y] * psi[x * M + y];
            nrm += px;
            int ok = 1;
            for (int b = 0; b < dq; b++) {
                if (parity(basis_perp[b] & (H[x] ^ y1[0])) != 0) { ok = 0; break; }
            }
            if (ok) pV += px;
            if (inS[H[x]]) pC += px;
        }
        double err = fabs(nrm - 1.0);
        if (err > max_norm_err) max_norm_err = err;
        sum_p_V += pV;
        sum_p_coll += pC;
        used_trials++;
        free(inS);
    }

    int T = k + m_walk;
    double avg_pV = sum_p_V / (double)used_trials;
    double avg_pC = sum_p_coll / (double)used_trials;
    double C_emp  = avg_pC * (double)M / ((double)T * (double)T * (double)T);
    double C_pred = ((double)(k * (k - 1)) / 2.0 + (double)k * (double)(m_walk * m_walk + (m_walk - 1) * (m_walk - 1)))
                    / ((double)T * (double)T * (double)T);
    printf("  M=%4d (n=%2d), N=%4d, k=%d, m=%2d (T=%2d, L=2^%d=%2d): emp P_V=%.5f, emp P_coll=%.5f | "
           "M*P/T^3=%.5f (exact lead=%.5f) | norm_err=%.2e\n",
           M, n, N, k, m_walk, T, k - 1, 1 << (k - 1), avg_pV, avg_pC, C_emp, C_pred, max_norm_err);

    free(hat0); free(unz); free(psi); free(tmp); free(avg); free(H);
}

int main(void) {
    printf("=== PRONG 1: FULL N*M HILBERT-SPACE VERIFICATION OF AFFINE-HULL W_fixed COLLISION ATTACK ===\n");
    printf("(Uses ONLY literal raw XOR-QROM queries O_H |x>|y> = |x>|y ^ H(x)>!)\n\n");
    sim_full_hilbert_affine_hull(10, 512, 2, 5, 400);   /* T=7, k=2: wave 118 peak 83/343 = 0.24198 */
    sim_full_hilbert_affine_hull(10, 512, 3, 7, 400);   /* T=10, k=3: 258/1000 = 0.25800! */
    sim_full_hilbert_affine_hull(11, 512, 4, 9, 300);   /* T=13, k=4: 586/2197 = 0.26673! */
    sim_full_hilbert_affine_hull(12, 512, 5, 10, 200);  /* T=15, k=5: 915/3375 = 0.27111! */

    printf("\n=== EXACT ASYMPTOTIC TABLE (FIXED T, M -> INF: k = floor(T/3)) ===\n");
    int Ts[] = {3, 6, 7, 10, 13, 15, 20, 30, 60, 120, 300, 1000};
    for (int i = 0; i < 12; i++) {
        int T = Ts[i];
        double best_C = 0.0;
        int best_k = 1;
        for (int k = 1; k < T; k++) {
            int m = T - k;
            double num = 0.5 * (double)k * (double)(k - 1) + (double)k * (double)(m * m + (m - 1) * (m - 1));
            double C = num / ((double)T * (double)T * (double)T);
            if (C > best_C) { best_C = C; best_k = k; }
        }
        printf("  T=%4d (opt k=%3d, needs M >> 2^%d): lim_{M->inf} M*P_coll/T^3 >= %.6f (vs 4/27=%.6f, 8/27=%.6f)\n",
               T, best_k, best_k - 1 + (int)ceil(2.0 * log2((double)T)), best_C, 4.0 / 27.0, 8.0 / 27.0);
    }

    printf("\n=== CROSSOVER AT SHA-384 (M = 2^384) FOR FINITE T ===\n");
    /* At fixed M = 2^384: for any k <= 383, L = 2^(k-1), eps = L/M = 2^(k-385), m = T - k,
     * exact P_coll(T) = (k/L) * sin^2(m * sqrt(2*L/M)) + k(k-1)/(2M) (for valid k with m*sqrt(2L/M) <= pi/2). */
    double pi = acos(-1.0);
    int logT_list[] = {5, 8, 9, 10, 12, 16, 32, 64, 128};
    for (int i = 0; i < 9; i++) {
        double T = ldexp(1.0, logT_list[i]);
        double best_P = 0.0;
        int best_k = 1;
        for (int k = 1; k <= 383 && (double)k < T; k++) {
            double m = T - (double)k;
            /* log2(m * sqrt(2 * 2^(k-1) / 2^384)) = log2(m) + (k - 384)/2 */
            double log2_ang = log2(m) + 0.5 * (double)(k - 384);
            if (log2_ang > 1.0) continue;
            double ang = pow(2.0, log2_ang);
            if (ang > pi / 2.0) ang = pi / 2.0;
            /* P = (k / 2^(k-1)) * sin^2(ang) */
            double P = ((double)k * pow(2.0, -(double)(k - 1))) * sin(ang) * sin(ang);
            if (P > best_P) { best_P = P; best_k = k; }
        }
        /* Compare against BHT: sin^2(sqrt(4/27) * T^(3/2) / 2^192) */
        double bht_ang = sqrt(4.0 / 27.0) * pow(T, 1.5) * pow(2.0, -192.0);
        double P_bht = (bht_ang > pi / 2.0) ? 1.0 : sin(bht_ang) * sin(bht_ang);
        double ratio = (P_bht > 0.0) ? (best_P / P_bht) : 0.0;
        printf("  T=2^%-3d: Affine-Hull opt k=%3d => P=%.3e | BHT(4/27) P=%.3e | ratio AH/BHT = %.4f\n",
               logT_list[i], best_k, best_P, P_bht, ratio);
    }
    return 0;
}
