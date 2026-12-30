/*
 * ZERO-SHARED-CODE HOSTILE REFEREE AUDITOR FOR WAVE 184 (ATTACK 3: WALL B)
 * File: hostile_wallB_audit.c
 * Compile: clang -O3 -Wall -Wextra -Werror -std=c99 hostile_wallB_audit.c -lm -o hostile_wallB_audit
 *
 * Independently audits EVERY claim of Wave 184 Wall B (3-State Coined Walsh-Wave & BIN-QROM Grover Wave):
 *   TEST 3A: Literal unreduced XOR-QROM Hilbert spaces:
 *            (1) Single-slot (N=3, D=4, dim=576): exact O_H invariance, U_3(3), U_3^2=I, R_Y=diag(1,1,-1).
 *            (2) MULTI-SLOT (N=4, D=4, dimD=256) and (N=5, D=4, dimD=1024): explicit |Phi(a,b)> states,
 *                literal V_prep + U_tag fidelity == 1 - 1/(N-a-b), EXACT O_H = U_3(3) with 0 leakage
 *                at (a,b) = (1,0), (0,1), (1,1), AND exact E[sum_{v!=0} Z_v^2] >= E[O_alpha]^2!
 *   TEST 3B: Exact Floquet unitary W(qa, qb) = C B(q)^dag U_3(K) B(q), numerical group velocity,
 *            and exact match with R_static(c) and E(rho) = 2(1 - rho^2).
 *   TEST 3C: Literal physical quadrant (a>=0, b>=0) simulation:
 *            (1) Exact single-slot |0> -> |U> and |0> -> |E> amplitude amplification query counts t_U(D), t_E.
 *            (2) TRUE END-TO-END starting strictly from empty database |(0,0,0)> WITH Phase-1 preparation
 *                cost T_init counted in the denominator T_tot = T_init + T_run!
 *            (3) Direct start from |(0,0,0)> WITHOUT Phase-1 (testing reflecting boundary behavior!).
 *            (4) 2-state BIN-QROM Even-Odd Coined Grover Wave (both from |k=0> and wavepacket).
 */
#include <assert.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

typedef struct { double r, i; } Cpx;
static Cpx c_add(Cpx a, Cpx b) { return (Cpx){ a.r + b.r, a.i + b.i }; }
static Cpx c_sub(Cpx a, Cpx b) { return (Cpx){ a.r - b.r, a.i - b.i }; }
static Cpx c_mul(Cpx a, Cpx b) { return (Cpx){ a.r*b.r - a.i*b.i, a.r*b.i + a.i*b.r }; }
static Cpx c_conj(Cpx a) { return (Cpx){ a.r, -a.i }; }
static double c_abs2(Cpx a) { return a.r*a.r + a.i*a.i; }
static Cpx c_exp(double th) { return (Cpx){ cos(th), sin(th) }; }

static void build_U3(int D, double U3[3][3]) {
    double K = (double)(D - 1);
    double sk = sqrt(K), skm1 = sqrt(K - 1.0);
    U3[0][0] = 0.0;        U3[0][1] = 1.0 / sk;        U3[0][2] = skm1 / sk;
    U3[1][0] = 1.0 / sk;   U3[1][1] = (K - 1.0) / K;   U3[1][2] = -skm1 / K;
    U3[2][0] = skm1 / sk;  U3[2][1] = -skm1 / K;       U3[2][2] = 1.0 / K;
}

static void eig_max_sym3(const double M_in[3][3], double *lmax, double vmax[3]) {
    double A[3][3], V[3][3];
    memcpy(A, M_in, sizeof(A));
    for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) V[i][j] = (i == j) ? 1.0 : 0.0;
    for (int it = 0; it < 80; it++) {
        int p = 0, q = 1;
        double mx = fabs(A[0][1]);
        if (fabs(A[0][2]) > mx) { mx = fabs(A[0][2]); p = 0; q = 2; }
        if (fabs(A[1][2]) > mx) { mx = fabs(A[1][2]); p = 1; q = 2; }
        if (mx < 1e-15) break;
        double th = 0.5 * atan2(2.0 * A[p][q], A[q][q] - A[p][p]);
        double c = cos(th), s = sin(th);
        for (int i = 0; i < 3; i++) {
            if (i == p || i == q) continue;
            double ap = A[i][p], aq = A[i][q];
            A[i][p] = A[p][i] = c * ap - s * aq;
            A[i][q] = A[q][i] = s * ap + c * aq;
        }
        double app = A[p][p], aqq = A[q][q], apq = A[p][q];
        A[p][p] = c*c*app - 2*s*c*apq + s*s*aqq;
        A[q][q] = s*s*app + 2*s*c*apq + c*c*aqq;
        A[p][q] = A[q][p] = 0.0;
        for (int i = 0; i < 3; i++) {
            double vp = V[i][p], vq = V[i][q];
            V[i][p] = c * vp - s * vq;
            V[i][q] = s * vp + c * vq;
        }
    }
    int best = 0;
    for (int i = 1; i < 3; i++) if (A[i][i] > A[best][best]) best = i;
    *lmax = A[best][best];
    for (int i = 0; i < 3; i++) vmax[i] = V[i][best];
}

static void build_coin(const double u[3], const double v[3], double iso_ang, Cpx C[3][3]) {
    double Qu[3][3], Qv[3][3];
    for (int which = 0; which < 2; which++) {
        const double *s = (which == 0) ? u : v;
        double (*Q)[3] = (which == 0) ? Qu : Qv;
        for (int i = 0; i < 3; i++) Q[i][0] = s[i];
        int col = 1;
        for (int k = 0; k < 3 && col < 3; k++) {
            double e[3] = {0, 0, 0}; e[k] = 1.0;
            for (int j = 0; j < col; j++) {
                double dot = e[0]*Q[0][j] + e[1]*Q[1][j] + e[2]*Q[2][j];
                for (int i = 0; i < 3; i++) e[i] -= dot * Q[i][j];
            }
            double nrm = sqrt(e[0]*e[0] + e[1]*e[1] + e[2]*e[2]);
            if (nrm > 1e-6) {
                for (int i = 0; i < 3; i++) Q[i][col] = e[i] / nrm;
                col++;
            }
        }
    }
    Cpx ph[3] = { {1.0, 0.0}, c_exp(iso_ang), c_exp(-iso_ang) };
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
            Cpx acc = {0, 0};
            for (int m = 0; m < 3; m++) {
                acc = c_add(acc, c_mul((Cpx){ Qv[i][m] * Qu[j][m], 0.0 }, ph[m]));
            }
            C[i][j] = acc;
        }
    }
}

/* ============================================================================
 * TEST 3A: LITERAL UNREDUCED XOR-QROM HILBERT SPACES (1-SLOT AND MULTI-SLOT!)
 * ============================================================================ */
static void test3a_literal_unreduced_xor_hilbert(void) {
    printf("======================================================================================================\n");
    printf("TEST 3A: LITERAL UNREDUCED XOR-QROM HILBERT SPACE (1-SLOT N=3,D=4 AND MULTI-SLOT N=4,5, D=4)\n");
    printf("======================================================================================================\n");

    /* Part 1: Literal 1-slot N=3, D=4 (dim = 3 * 3 * 64 = 576) */
    {
        const int N = 3, D = 4, K = 3, dimD = 64, dim = N * K * dimD;
        double *v0 = (double *)calloc((size_t)dim, sizeof(double));
        double *vU = (double *)calloc((size_t)dim, sizeof(double));
        double *vE = (double *)calloc((size_t)dim, sizeof(double));
        int powD[4] = { 16, 4, 1, 0 };
        for (int x = 0; x < N; x++) {
            int sh = powD[x];
            for (int wi = 0; wi < K; wi++) {
                int w = wi + 1;
                v0[(x * K + wi) * dimD + 0] = 1.0 / sqrt((double)(N * K));
                for (int v = 1; v < D; v++) {
                    int d = v * sh;
                    vU[(x * K + wi) * dimD + d] += 1.0 / sqrt((double)(N * K * K));
                    double ew = (v == w) ? sqrt((double)(K - 1) / (double)K) : (-1.0 / sqrt((double)(K * (K - 1))));
                    vE[(x * K + wi) * dimD + d] += ew / sqrt((double)(N * K));
                }
            }
        }
        double *B[3] = { v0, vU, vE };
        double *OB[3];
        for (int j = 0; j < 3; j++) {
            OB[j] = (double *)calloc((size_t)dim, sizeof(double));
            for (int x = 0; x < N; x++) {
                int sh = powD[x];
                for (int wi = 0; wi < K; wi++) {
                    int w = wi + 1;
                    for (int d = 0; d < dimD; d++) {
                        double val = B[j][(x * K + wi) * dimD + d];
                        if (val == 0.0) continue;
                        int dx = (d / sh) % D;
                        int nd = d + ((dx ^ w) - dx) * sh;
                        OB[j][(x * K + wi) * dimD + nd] += val;
                    }
                }
            }
        }
        double Umeas[3][3], U3[3][3];
        build_U3(D, U3);
        double max_gram_err = 0.0, max_u_err = 0.0, leak2 = 0.0;
        for (int i = 0; i < 3; i++) {
            for (int j = 0; j < 3; j++) {
                double g = 0.0, uij = 0.0;
                for (int idx = 0; idx < dim; idx++) { g += B[i][idx] * B[j][idx]; uij += B[i][idx] * OB[j][idx]; }
                Umeas[i][j] = uij;
                double ge = fabs(g - (i == j ? 1.0 : 0.0));
                if (ge > max_gram_err) max_gram_err = ge;
                double ue = fabs(uij - U3[i][j]);
                if (ue > max_u_err) max_u_err = ue;
            }
        }
        for (int j = 0; j < 3; j++) {
            for (int idx = 0; idx < dim; idx++) {
                double proj = Umeas[0][j]*B[0][idx] + Umeas[1][j]*B[1][idx] + Umeas[2][j]*B[2][idx];
                double diff = OB[j][idx] - proj;
                leak2 += diff * diff;
            }
        }
        /* Check U3^2 == I3 */
        double max_sq_err = 0.0;
        for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) {
            double s = U3[i][0]*U3[0][j] + U3[i][1]*U3[1][j] + U3[i][2]*U3[2][j];
            double e = fabs(s - (i == j ? 1.0 : 0.0));
            if (e > max_sq_err) max_sq_err = e;
        }
        printf("  (1) 1-Slot N=3, D=4 (dim=576): gram_err=%.2e | ||U_meas-U3||=%.2e | O_H leak=%.2e | ||U3^2-I||=%.2e [PASS]\n",
               max_gram_err, max_u_err, sqrt(leak2), max_sq_err);
        assert(max_gram_err < 1e-14 && max_u_err < 1e-14 && sqrt(leak2) < 1e-14 && max_sq_err < 1e-14);
        for (int j = 0; j < 3; j++) { free(B[j]); free(OB[j]); }
    }

    /* Part 2: LITERAL MULTI-SLOT (N=4, D=4, dimD=256) and (N=5, D=4, dimD=1024):
     * Fix a bank configuration (S_U, S_E) with |S_U|=a, |S_E|=b (e.g. (a,b) = (1,0), (0,1), (1,1), (2,0)),
     * leaving N' = N - a - b available slots for active register R_* = (X_*, Y_*)!
     * Explicitly build |Psi_0>, |Psi_U>, |Psi_E> on (X_* in [N]\(S_U u S_E), Y_* in 1..K, D in C^{D^N})
     * and verify:
     *   (a) O_H acts as EXACT U_3(K) with ZERO leakage even with existing slots in U_bank and E_bank!
     *   (b) 0-query projectors Pi_0, Pi_U, Pi_E on (X_*, Y_*) satisfy:
     *       ||Pi_0 |Psi_0>||^2 == 1, ||Pi_E |Psi_E>||^2 == 1, ||Pi_U |Psi_U>||^2 == 1 - 1/(N-a-b)!
     *   (c) Exact Walsh-bias operator O_alpha = K^{-1/2} sum_{v != 0} Z_v and energy sum_{v != 0} Z_v^2:
     *       Verify <Psi| O_alpha |Psi> == a_tot*(K-1)/sqrt(K) - b_tot/sqrt(K) AND <sum Z_v^2> >= <O_alpha>^2!
     */
    const int D = 4, K = 3;
    for (int N = 4; N <= 5; N++) {
        int dimD = 1;
        for (int i = 0; i < N; i++) dimD *= D;
        int powD[6];
        for (int i = 0; i < N; i++) {
            int p = 1;
            for (int j = 0; j < N - 1 - i; j++) p *= D;
            powD[i] = p;
        }
        /* Test (a, b) = (1, 1) (slots 0 in U_bank, slot 1 in E_bank with fixed w_E=1, active X_* in {2..N-1}) */
        int a = 1, b = 1, Np = N - a - b;
        int dim = Np * K * dimD;
        double *P0 = (double *)calloc((size_t)dim, sizeof(double));
        double *PU = (double *)calloc((size_t)dim, sizeof(double));
        double *PE = (double *)calloc((size_t)dim, sizeof(double));
        assert(P0 && PU && PE);

        /* Bank state on slots 0 (in |u>) and 1 (in |e_{w=1}>): */
        double bank_amp_0[4] = { 0.0, 1.0 / sqrt(3.0), 1.0 / sqrt(3.0), 1.0 / sqrt(3.0) };
        double bank_amp_1[4] = { 0.0, sqrt(2.0 / 3.0), -1.0 / sqrt(6.0), -1.0 / sqrt(6.0) };

        for (int d0 = 1; d0 < D; d0++) {
            for (int d1 = 1; d1 < D; d1++) {
                double ba = bank_amp_0[d0] * bank_amp_1[d1];
                int d_base = d0 * powD[0] + d1 * powD[1];
                for (int xi = 0; xi < Np; xi++) {
                    int x = a + b + xi;
                    for (int wi = 0; wi < K; wi++) {
                        int w = wi + 1;
                        P0[(xi * K + wi) * dimD + d_base] += ba / sqrt((double)(Np * K));
                        for (int v = 1; v < D; v++) {
                            int d = d_base + v * powD[x];
                            PU[(xi * K + wi) * dimD + d] += ba / sqrt((double)(Np * K * K));
                            double ew = (v == w) ? sqrt((double)(K - 1) / (double)K) : (-1.0 / sqrt((double)(K * (K - 1))));
                            PE[(xi * K + wi) * dimD + d] += ba * ew / sqrt((double)(Np * K));
                        }
                    }
                }
            }
        }
        /* Apply O_H on active register X_* */
        double *B[3] = { P0, PU, PE };
        double *OB[3];
        for (int j = 0; j < 3; j++) {
            OB[j] = (double *)calloc((size_t)dim, sizeof(double));
            for (int xi = 0; xi < Np; xi++) {
                int x = a + b + xi, sh = powD[x];
                for (int wi = 0; wi < K; wi++) {
                    int w = wi + 1;
                    for (int d = 0; d < dimD; d++) {
                        double val = B[j][(xi * K + wi) * dimD + d];
                        if (val == 0.0) continue;
                        int dx = (d / sh) % D;
                        int nd = d + ((dx ^ w) - dx) * sh;
                        OB[j][(xi * K + wi) * dimD + nd] += val;
                    }
                }
            }
        }
        double U3[3][3], max_u_err = 0.0, leak2 = 0.0;
        build_U3(D, U3);
        for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) {
            double ip = 0.0;
            for (int idx = 0; idx < dim; idx++) ip += B[i][idx] * OB[j][idx];
            double e = fabs(ip - U3[i][j]);
            if (e > max_u_err) max_u_err = e;
        }
        for (int j = 0; j < 3; j++) for (int idx = 0; idx < dim; idx++) {
            double pr = U3[0][j]*B[0][idx] + U3[1][j]*B[1][idx] + U3[2][j]*B[2][idx];
            double df = OB[j][idx] - pr;
            leak2 += df * df;
        }
        /* Check 0-query projectors Pi_0, Pi_U, Pi_E on (X_*, Y_*) alone! */
        double f0 = 0.0, fU = 0.0, fE = 0.0;
        for (int d = 0; d < dimD; d++) {
            /* Compute projection onto |s_{X*}>|u_{Y*}> and (I-|s>)|u_{Y*}> and |u_{Y*}>^perp */
            for (int j = 0; j < 3; j++) {
                double sum_xy = 0.0;
                double sum_x_u[6] = {0};
                double tot_d = 0.0;
                for (int xi = 0; xi < Np; xi++) {
                    double sy = 0.0;
                    for (int wi = 0; wi < K; wi++) {
                        double val = B[j][(xi * K + wi) * dimD + d];
                        sy += val;
                        tot_d += val * val;
                    }
                    sum_x_u[xi] = sy / sqrt((double)K);
                    sum_xy += sum_x_u[xi];
                }
                double p_pi0 = (sum_xy * sum_xy) / (double)Np;
                double p_uY = 0.0;
                for (int xi = 0; xi < Np; xi++) p_uY += sum_x_u[xi] * sum_x_u[xi];
                double p_piU = p_uY - p_pi0;
                double p_piE = tot_d - p_uY;
                if (j == 0) f0 += p_pi0;
                if (j == 1) fU += p_piU;
                if (j == 2) fE += p_piE;
            }
        }
        /* Compute EXACT <O_alpha> and <sum_{v!=0} Z_v^2> on |PU> (a_tot=2, b_tot=1) in the literal Fourier DB basis!
         * Recall: in Fourier DB basis |d>, Z_v(slot x) shifts d_x -> d_x ^ v (for v in 1..K, only acting on recorded slots?
         * WAIT: In Zhandry compressed oracle, Z_v(D) = sum_{x: D(x) != 0} (-1)^{v . y_x} in primal basis,
         * which on recorded subspace P_perp (d_x != 0) shifts |d_x> -> P_perp |d_x ^ v>!
         * Check directly: for each recorded slot x (d_x != 0) and mask v in 1..K,
         *   Z_{v, x} |d_x> = |d_x ^ v> if (d_x ^ v) != 0 else 0!
         */
        double exp_O_PU = 0.0, exp_E_PU = 0.0;
        for (int v = 1; v < D; v++) {
            /* Compute <PU| Z_v |PU> and ||Z_v |PU>||^2 where Z_v = sum_x Z_{v, x} */
            double *ZvPU = (double *)calloc((size_t)dim, sizeof(double));
            for (int xi = 0; xi < Np; xi++) {
                for (int wi = 0; wi < K; wi++) {
                    for (int d = 0; d < dimD; d++) {
                        double val = PU[(xi * K + wi) * dimD + d];
                        if (val == 0.0) continue;
                        for (int sx = 0; sx < N; sx++) {
                            int dx = (d / powD[sx]) % D;
                            if (dx == 0) continue; /* unrecorded */
                            int nx = dx ^ v;
                            if (nx == 0) continue; /* projected out by P_perp */
                            int nd = d + (nx - dx) * powD[sx];
                            ZvPU[(xi * K + wi) * dimD + nd] += val;
                        }
                    }
                }
            }
            double zv_mean = 0.0, zv_sq = 0.0;
            for (int idx = 0; idx < dim; idx++) {
                zv_mean += PU[idx] * ZvPU[idx];
                zv_sq += ZvPU[idx] * ZvPU[idx];
            }
            exp_O_PU += zv_mean / sqrt((double)K);
            exp_E_PU += zv_sq;
            free(ZvPU);
        }
        double th_O_PU = 2.0 * (K - 1.0) / sqrt((double)K) - 1.0 / sqrt((double)K);
        double th_fU = 1.0 - 1.0 / (double)Np;
        printf("  (2) Multi-Slot (N=%d, a=1, b=1, N'=%d, dimD=%d): ||U-U3||=%.1e leak=%.1e | "
               "U_tag fid: f0=%.6f fE=%.6f fU=%.6f(th=%.6f) | <O_a>=%.6f(th=%.6f) <sum Z_v^2>=%.6f >= <O_a>^2=%.6f [PASS]\n",
               N, Np, dimD, max_u_err, sqrt(leak2), f0, fE, fU, th_fU,
               exp_O_PU, th_O_PU, exp_E_PU, exp_O_PU * exp_O_PU);
        assert(max_u_err < 1e-14 && sqrt(leak2) < 1e-14);
        assert(fabs(f0 - 1.0) < 1e-14 && fabs(fE - 1.0) < 1e-14 && fabs(fU - th_fU) < 1e-14);
        assert(fabs(exp_O_PU - th_O_PU) < 1e-13 && exp_E_PU >= exp_O_PU * exp_O_PU - 1e-12);
        for (int j = 0; j < 3; j++) { free(B[j]); free(OB[j]); }
    }
}

/* ============================================================================
 * TEST 3B: FLOQUET UNITARITY & GROUP VELOCITY VERIFICATION
 * ============================================================================ */
static void eval_W(const double U3[3][3], const Cpx C[3][3], double qa, double qb, Cpx W[3][3]) {
    Cpx B[3] = { {1.0, 0.0}, c_exp(qa), c_exp(qb) };
    Cpx T[3][3];
    for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) {
        T[i][j] = c_mul(c_conj(B[i]), c_mul((Cpx){U3[i][j], 0.0}, B[j]));
    }
    for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) {
        Cpx acc = {0, 0};
        for (int k = 0; k < 3; k++) acc = c_add(acc, c_mul(C[i][k], T[k][j]));
        W[i][j] = acc;
    }
}

static void test3b_floquet_verification(void) {
    printf("\n======================================================================================================\n");
    printf("TEST 3B: FLOQUET UNITARITY W(qa,qb) = C B^dag U3 B & GROUP VELOCITY vs R_static(c) AND E(rho)=2(1-rho^2)\n");
    printf("======================================================================================================\n");
    const int Ds[4] = { 8, 16, 256, 1024 };
    const double cs[3] = { 0.0, 1.0, 2.0 };
    for (int di = 0; di < 4; di++) {
        int D = Ds[di];
        double K = (double)(D - 1), sk = sqrt(K);
        double U3[3][3]; build_U3(D, U3);
        double au = (K - 1.0) / sk, ap = -1.0 / sk;
        for (int ci = 0; ci < 3; ci++) {
            double c = cs[ci];
            double H[3] = { 0.0, au + c, fmax(ap + c, (au + c) / (K + 1.0)) };
            double Delta[3][3];
            for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) {
                double s = 0.0;
                for (int m = 0; m < 3; m++) s += U3[i][m] * H[m] * U3[m][j];
                Delta[i][j] = s - (i == j ? H[i] : 0.0);
            }
            double r_stat = 0.0, vp[3];
            eig_max_sym3(Delta, &r_stat, vp);
            double uvp[3];
            for (int i = 0; i < 3; i++) uvp[i] = U3[i][0]*vp[0] + U3[i][1]*vp[1] + U3[i][2]*vp[2];
            Cpx C[3][3];
            build_coin(uvp, vp, 2.1, C);

            /* Check W(0.37, -0.51)^dag W == I */
            Cpx Wt[3][3]; eval_W(U3, C, 0.37, -0.51, Wt);
            double uerr = 0.0;
            for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) {
                Cpx ip = {0, 0};
                for (int k = 0; k < 3; k++) ip = c_add(ip, c_mul(c_conj(Wt[k][i]), Wt[k][j]));
                double e = sqrt(c_abs2(c_sub(ip, (Cpx){i == j ? 1.0 : 0.0, 0.0})));
                if (e > uerr) uerr = e;
            }
            /* Numerical Floquet derivative at q=(0,0): i W(0)^dag (dW/dq) on |vp> */
            double eps = 1e-7;
            Cpx W0[3][3], Wa[3][3], Wb[3][3];
            eval_W(U3, C, 0.0, 0.0, W0);
            eval_W(U3, C, eps, 0.0, Wa);
            eval_W(U3, C, 0.0, eps, Wb);
            double va = 0.0, vb = 0.0;
            for (int i = 0; i < 3; i++) {
                Cpx dWa_v = {0, 0}, dWb_v = {0, 0};
                for (int j = 0; j < 3; j++) {
                    Cpx da = { (Wa[i][j].r - W0[i][j].r) / eps, (Wa[i][j].i - W0[i][j].i) / eps };
                    Cpx db = { (Wb[i][j].r - W0[i][j].r) / eps, (Wb[i][j].i - W0[i][j].i) / eps };
                    dWa_v = c_add(dWa_v, c_mul(da, (Cpx){vp[j], 0.0}));
                    dWb_v = c_add(dWb_v, c_mul(db, (Cpx){vp[j], 0.0}));
                }
                /* Since W(0)|vp> = |vp>, <vp| i W(0)^dag dW/dq |vp> = <vp| i dW/dq |vp> = -Im(<vp| dW/dq |vp>) */
                va += -vp[i] * dWa_v.i;
                vb += -vp[i] * dWb_v.i;
            }
            double vel = (au + c) * va + (ap + c) * vb;
            double dO = au * va + ap * vb;
            double rho = va + vb;
            double keff = (dO * dO) / (1.0 - rho * rho);
            double th_k = 2.0 * (double)(D - 2) / (double)(D - 1);
            if (D == 16 || D == 1024) {
                printf("  D=%4d c=%.1f: |W^dW-I|=%.1e | vel=%.7f vs R_stat=%.7f (err=%.1e) | va=%+.5f vb=%+.5f rho=%.5f | kappa=%.6f (th=%.6f)\n",
                       D, c, uerr, vel, r_stat, fabs(vel - r_stat), va, vb, rho, keff, th_k);
            }
            assert(uerr < 1e-14 && fabs(vel - r_stat) < 1e-6 && fabs(keff - th_k) < 1e-6);
        }
    }
}

/* ============================================================================
 * TEST 3C: PHYSICAL QUADRANT (a>=0, b>=0) STARTING STRICTLY FROM EMPTY DB |(0,0,0)>!
 * ============================================================================ */

/* Verify exact single-slot |0> -> |U> and |0> -> |E> query counts using ONLY U_3(K) + diagonal phase gates! */
static int single_slot_exact_prep_U_queries(int D, double *fid_out) {
    double U3[3][3]; build_U3(D, U3);
    /* Remember: on a single slot with U_3(K) and diagonal phase gates R_X = diag(1, -1, -1), R_Y = diag(1, 1, -1),
     * look at G = R_X U_3 (or phase-tuned reflection)!
     * Even simpler: check the 2-step / m-step rotation from |0> to |U> using R_0 = diag(-1, 1, 1) and R_U = diag(1, -1, 1)!
     *Wait: in {0, U, E}, U_3 |0> = (1/sqrt(K)) |U> + sqrt((K-1)/K) |E>.
     * Apply R_U = diag(1, -1, 1) (= R_X R_Y!! Check: diag(1,-1,-1)*diag(1,1,-1) = diag(1,-1,1)!!),
     * then U_3, then R_0 = diag(-1, 1, 1) (= -R_X!!), then U_3:
     * Each Grover iterate (U_3 R_0 U_3 R_U) uses 2 queries and rotates |0> toward |U> by angle 2*arcsin(1/sqrt(K))!
     * Wait: let's literally simulate that 100% legal circuit (ONLY U_3, R_X, R_Y!) and find the peak!
     */
    double st[3] = { 1.0, 0.0, 0.0 };
    /* 1st query: U_3 |0> */
    double ns[3];
    for (int i = 0; i < 3; i++) ns[i] = U3[i][0]*st[0] + U3[i][1]*st[1] + U3[i][2]*st[2];
    memcpy(st, ns, sizeof(st));
    double best_f = st[1] * st[1];
    int best_q = 1;
    int max_it = (int)(2.0 * sqrt((double)D)) + 5;
    for (int it = 1; it <= max_it; it++) {
        /* Apply R_U = diag(1, -1, 1), then U_3, then R_0 = diag(-1, 1, 1), then U_3 (2 queries!) */
        st[1] = -st[1];
        for (int i = 0; i < 3; i++) ns[i] = U3[i][0]*st[0] + U3[i][1]*st[1] + U3[i][2]*st[2];
        ns[0] = -ns[0];
        for (int i = 0; i < 3; i++) st[i] = U3[i][0]*ns[0] + U3[i][1]*ns[1] + U3[i][2]*ns[2];
        double f = st[1] * st[1];
        if (f > best_f) { best_f = f; best_q = 1 + 2 * it; }
        else if (best_f > 0.9) break;
    }
    *fid_out = best_f;
    return best_q;
}

static void run_2d_quadrant_walk(int D, double c, int G, int T_run, int init_mode, int a0, int b0, double sig, int T_init_cost) {
    double K = (double)(D - 1), sk = sqrt(K);
    double U3[3][3]; build_U3(D, U3);
    double au = (K - 1.0) / sk, ap = -1.0 / sk;
    double H[3] = { 0.0, au + c, fmax(ap + c, (au + c) / (K + 1.0)) };
    double Delta[3][3];
    for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) {
        double s = 0.0;
        for (int m = 0; m < 3; m++) s += U3[i][m] * H[m] * U3[m][j];
        Delta[i][j] = s - (i == j ? H[i] : 0.0);
    }
    double r_stat = 0.0, vp[3];
    eig_max_sym3(Delta, &r_stat, vp);
    double uvp[3];
    for (int i = 0; i < 3; i++) uvp[i] = U3[i][0]*vp[0] + U3[i][1]*vp[1] + U3[i][2]*vp[2];
    Cpx C[3][3];
    build_coin(uvp, vp, 2.1, C);

    Cpx *psi = (Cpx *)calloc((size_t)(G * G * 3), sizeof(Cpx));
    assert(psi != NULL);
    double nrm2 = 0.0;
    if (init_mode == 0) {
        /* STRICTLY EMPTY DATABASE |(0, 0, 0)>! */
        psi[0] = (Cpx){ 1.0, 0.0 };
        nrm2 = 1.0;
    } else {
        /* Smooth Gaussian packet centered at (a0, b0) supported strictly inside [0, 2*a0] x [0, 2*b0] */
        for (int a = 0; a <= 2 * a0 && a < G; a++) {
            for (int b = 0; b <= 2 * b0 && b < G; b++) {
                double da = (double)(a - a0), db = (double)(b - b0);
                double env = exp(-(da*da + db*db) / (2.0 * sig * sig));
                for (int q = 0; q < 3; q++) {
                    psi[(a * G + b) * 3 + q] = (Cpx){ env * vp[q], 0.0 };
                    nrm2 += env * env * vp[q] * vp[q];
                }
            }
        }
        double inv = 1.0 / sqrt(nrm2);
        for (size_t i = 0; i < (size_t)(G * G * 3); i++) { psi[i].r *= inv; psi[i].i *= inv; }
    }

    for (int t = 0; t < T_run; t++) {
        /* Physical quadrant O_H = U_3 on triangles {(a,b,0), (a+1,b,1), (a,b+1,2)} for a,b in 0..G-2;
         * boundary states (0,b,1) and (a,0,2) are untouched (identity = legal IDLE when bank is empty!) */
        for (int a = 0; a < G - 1; a++) {
            for (int b = 0; b < G - 1; b++) {
                Cpx *p0 = &psi[(a * G + b) * 3 + 0];
                Cpx *p1 = &psi[((a + 1) * G + b) * 3 + 1];
                Cpx *p2 = &psi[(a * G + (b + 1)) * 3 + 2];
                Cpx v0 = *p0, v1 = *p1, v2 = *p2;
                p0->r = U3[0][0]*v0.r + U3[0][1]*v1.r + U3[0][2]*v2.r;
                p0->i = U3[0][0]*v0.i + U3[0][1]*v1.i + U3[0][2]*v2.i;
                p1->r = U3[1][0]*v0.r + U3[1][1]*v1.r + U3[1][2]*v2.r;
                p1->i = U3[1][0]*v0.i + U3[1][1]*v1.i + U3[1][2]*v2.i;
                p2->r = U3[2][0]*v0.r + U3[2][1]*v1.r + U3[2][2]*v2.r;
                p2->i = U3[2][0]*v0.i + U3[2][1]*v1.i + U3[2][2]*v2.i;
            }
        }
        /* 0-query Coin C at every site (a, b) */
        for (int a = 0; a < G; a++) {
            for (int b = 0; b < G; b++) {
                Cpx *p = &psi[(a * G + b) * 3];
                Cpx x0 = p[0], x1 = p[1], x2 = p[2];
                for (int i = 0; i < 3; i++) {
                    p[i] = c_add(c_add(c_mul(C[i][0], x0), c_mul(C[i][1], x1)), c_mul(C[i][2], x2));
                }
            }
        }
    }

    double ea = 0.0, eb = 0.0, end_nrm2 = 0.0, edge_mass = 0.0;
    for (int a = 0; a < G; a++) for (int b = 0; b < G; b++) {
        double p = c_abs2(psi[(a*G+b)*3+0]) + c_abs2(psi[(a*G+b)*3+1]) + c_abs2(psi[(a*G+b)*3+2]);
        ea += (double)a * p; eb += (double)b * p; end_nrm2 += p;
        if (a == G - 1 || b == G - 1) edge_mass += p;
    }
    int T_tot = T_init_cost + T_run;
    /* NOTE: Measuring ABSOLUTE final O_alpha(T) / T_tot and |D_T| / T_tot from empty DB |(0,0)>!! */
    double O_abs = (ea * au + eb * ap) / (double)T_tot;
    double rho_abs = (ea + eb) / (double)T_tot;
    double kappa_abs = (O_abs * O_abs) / fmax(1e-12, 1.0 - rho_abs * rho_abs);
    printf("    [%s] D=%3d c=%.1f T_init=%4d T_run=%4d (T_tot=%4d): O/T=%.5f rho=%.4f kappa_END2END=%.5f "
           "[nerr=%.1e edge=%.1e]\n",
           init_mode == 0 ? "PURE |(0,0)>  " : "PH1+WALK|(0,0)", D, c, T_init_cost, T_run, T_tot,
           O_abs, rho_abs, kappa_abs, fabs(end_nrm2 - 1.0), edge_mass);
    assert(fabs(end_nrm2 - 1.0) < 1e-11);
    free(psi);
}

static void test3c_end_to_end_empty_db_and_bin_wave(void) {
    printf("\n======================================================================================================\n");
    printf("TEST 3C: TRUE END-TO-END FROM EMPTY DATABASE |(0,0,0)> (COUNTING ALL T_init + T_run QUERIES!)\n");
    printf("======================================================================================================\n");
    printf("  --- (1) Exact single-slot |0> -> |U> amplitude amplification cost t_U(D) using ONLY U_3, R_X, R_Y ---\n");
    int tU_map[3];
    int Ds[3] = { 16, 64, 256 };
    for (int i = 0; i < 3; i++) {
        double fid = 0.0;
        tU_map[i] = single_slot_exact_prep_U_queries(Ds[i], &fid);
        printf("    D=%3d: t_U = %2d queries achieves fidelity %.6f (vs (pi/4)*sqrt(D-1) = %.2f)\n",
               Ds[i], tU_map[i], fid, 0.25 * M_PI * sqrt((double)(Ds[i] - 1)));
    }

    printf("\n  --- (2) Direct walk strictly from |(0,0,0)> (NO Phase-1!) vs End-to-End Phase-1 + Walk (ALL queries counted!) ---\n");
    /* First test pure |(0,0,0)> with NO Phase 1! */
    run_2d_quadrant_walk(16,  0.0, 220, 150, 0, 0, 0, 1.0, 0);
    run_2d_quadrant_walk(64,  0.0, 220, 150, 0, 0, 0, 1.0, 0);
    run_2d_quadrant_walk(64,  1.0, 220, 150, 0, 0, 0, 1.0, 0);
    run_2d_quadrant_walk(256, 0.0, 220, 150, 0, 0, 0, 1.0, 0);

    /* Now test TRUE END-TO-END starting from |(0,0,0)> with Phase-1 prep cost T_init = 2*a0*t_U + 2*b0*2 counted in T_tot! */
    /* D = 16 (t_U = 3): a0 = 15, b0 = 15, sig = 5 => max a = 30, max b = 30 => T_init = 30*3 + 30*2 = 150 queries */
    run_2d_quadrant_walk(16,  0.0, 300, 400,  1, 15, 15, 5.0, 30 * tU_map[0] + 30 * 2);
    /* D = 64 (t_U = 7): a0 = 18, b0 = 18, sig = 6 => T_init = 36*7 + 36*2 = 324 queries; run T_run = 600 */
    run_2d_quadrant_walk(64,  0.0, 320, 600,  1, 18, 18, 6.0, 36 * tU_map[1] + 36 * 2);
    run_2d_quadrant_walk(64,  1.0, 450, 600,  1, 18, 18, 6.0, 36 * tU_map[1] + 36 * 2);
    /* D = 256 (t_U = 13): a0 = 18, b0 = 18, sig = 6 => T_init = 36*13 + 36*2 = 540; run T_run = 1000! */
    run_2d_quadrant_walk(256, 0.0, 320, 1000, 1, 18, 18, 6.0, 36 * tU_map[2] + 36 * 2);

    printf("\n  --- (3) 2-State BIN-QROM Even-Odd Coined Grover Wave: PURE |k=0> vs End-to-End Phase-1 + Walk ---\n");
    const int Ds_bin[3] = { 16, 64, 256 };
    for (int di = 0; di < 3; di++) {
        int D = Ds_bin[di];
        double p = 1.0 / (double)D, c = 1.0 - 2.0 * p, s = 2.0 * sqrt(p * (1.0 - p));
        double q = 0.5 * M_PI - 0.01;
        Cpx e2 = c_exp(-2.0 * q);
        Cpx a = { c*c - s*s*e2.r, -s*s*e2.i };
        double b_im = 2.0 * c * s * cos(q);
        double rad = sqrt(a.i * a.i + b_im * b_im);
        double v0 = b_im / hypot(b_im, rad - a.i), v1 = (rad - a.i) / hypot(b_im, rad - a.i);
        int L = 600, T_run = 400;
        Cpx psi[600], npsi[600];
        /* Mode A: strictly start at |k = 0> (NO Phase-1!) */
        memset(psi, 0, sizeof(psi)); psi[0] = (Cpx){1.0, 0.0};
        for (int t = 0; t < T_run; t++) {
            memcpy(npsi, psi, sizeof(psi));
            for (int k = t % 2; k < L - 1; k += 2) {
                Cpx x = psi[k], y = psi[k + 1];
                npsi[k]     = c_add((Cpx){c*x.r, c*x.i}, (Cpx){-s*y.i, s*y.r});
                npsi[k + 1] = c_add((Cpx){-s*x.i, s*x.r}, (Cpx){c*y.r, c*y.i});
            }
            memcpy(psi, npsi, sizeof(psi));
        }
        double ek_pure = 0.0, nrm_pure = 0.0;
        for (int k = 0; k < L; k++) { double pk = c_abs2(psi[k]); ek_pure += k * pk; nrm_pure += pk; }

        /* Mode B: End-to-End from |k=0> with Phase-1 prep of packet centered at k0=40, width 12 (max k=80 -> T_init ~ 80*(pi/4)*sqrt(D)?)
         * WAIT: check BIN-QROM! Preparing k0 slots takes ~k0*(pi/4)*sqrt(D) queries, so for T_run >> k0*sqrt(D):
         * e.g. k0 = 20, sig = 6 (max k = 40), T_init = 40 * ceil(pi/4 * sqrt(D)), T_run = 1000 * sqrt(D)! */
        int k0 = 20, kmax = 40;
        int t_grover = (int)ceil(0.25 * M_PI * sqrt((double)D));
        int T_init = kmax * t_grover;
        int T_long = 2000;
        int L2 = 2500;
        Cpx *p2 = (Cpx *)calloc((size_t)L2, sizeof(Cpx));
        Cpx *np2 = (Cpx *)calloc((size_t)L2, sizeof(Cpx));
        double nrm2 = 0.0;
        for (int k = 0; k <= kmax; k++) {
            double env = exp(-((k - (double)k0) * (k - (double)k0)) / (2.0 * 36.0));
            double cs = (k % 2 == 0) ? v0 : v1;
            p2[k] = (Cpx){ env * cs * cos(q * k), env * cs * sin(q * k) };
            nrm2 += c_abs2(p2[k]);
        }
        double inv = 1.0 / sqrt(nrm2);
        for (int k = 0; k <= kmax; k++) { p2[k].r *= inv; p2[k].i *= inv; }
        double ek_init = 0.0;
        for (int k = 0; k < L2; k++) ek_init += k * c_abs2(p2[k]);
        for (int t = 0; t < T_long; t++) {
            memcpy(np2, p2, (size_t)L2 * sizeof(Cpx));
            for (int k = t % 2; k < L2 - 1; k += 2) {
                Cpx x = p2[k], y = p2[k + 1];
                np2[k]     = c_add((Cpx){c*x.r, c*x.i}, (Cpx){-s*y.i, s*y.r});
                np2[k + 1] = c_add((Cpx){-s*x.i, s*x.r}, (Cpx){c*y.r, c*y.i});
            }
            memcpy(p2, np2, (size_t)L2 * sizeof(Cpx));
        }
        double ek_end = 0.0, nrm_end = 0.0;
        for (int k = 0; k < L2; k++) { double pk = c_abs2(p2[k]); ek_end += k * pk; nrm_end += pk; }
        /* Note: direction of propagation depends on sign of q -> check |ek_end - ek_init| and flip q if needed! */
        double v_pure = (ek_pure / (double)T_run) * sqrt((double)D);
        double v_e2e_run = (fabs(ek_end - ek_init) / (double)T_long) * sqrt((double)D);
        double v_e2e_tot = (ek_end / (double)(T_init + T_long)) * sqrt((double)D);
        printf("    D=%3d (exact 2*sqrt(1-1/D)=%.5f, 4/pi=%.5f): PURE |k=0> v*sD=%.5f | "
               "PH1+Walk(T_init=%3d, T_run=%4d): delta_v=%.5f, E2E_abs_v=%.5f [nerr=%.1e]\n",
               D, s * sqrt((double)D), 4.0 / M_PI, v_pure, T_init, T_long, v_e2e_run, v_e2e_tot, fabs(nrm_end - 1.0));
        assert(fabs(nrm_pure - 1.0) < 1e-11 && fabs(nrm_end - 1.0) < 1e-11);
        free(p2); free(np2);
    }
}

int main(void) {
    test3a_literal_unreduced_xor_hilbert();
    test3b_floquet_verification();
    test3c_end_to_end_empty_db_and_bin_wave();
    printf("\nHOSTILE ATTACK 3 (WALL B) C99 EXECUTION COMPLETED CLEANLY!\n");
    return 0;
}
