/*
 * End-to-End Wall B Scaling Test: Starting STRICTLY from empty DB |(0, 0, 0)>
 * Counting ALL queries T_tot = T_init + T_run (Phase-1 wavepacket prep + Phase-2 Coined Walsh-Wave)
 * Proves quantitatively whether kappa_END2END -> 2.0000 as T_run / T_init -> infinity
 * WITHOUT any boundary collision at a=0 or b=0!
 */
#include <assert.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

typedef struct { double r, i; } Cpx;
static Cpx c_add(Cpx a, Cpx b) { return (Cpx){ a.r + b.r, a.i + b.i }; }
static Cpx c_mul(Cpx a, Cpx b) { return (Cpx){ a.r*b.r - a.i*b.i, a.r*b.i + a.i*b.r }; }
static double c_abs2(Cpx a) { return a.r*a.r + a.i*a.i; }
static Cpx c_exp(double th) { return (Cpx){ cos(th), sin(th) }; }

static void build_U3(int D, double U3[3][3]) {
    double K = (double)(D - 1), sk = sqrt(K), skm1 = sqrt(K - 1.0);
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

static void build_coin(const double u[3], const double v[3], Cpx C[3][3]) {
    double Qu[3][3], Qv[3][3];
    for (int w = 0; w < 2; w++) {
        const double *s = (w == 0) ? u : v;
        double (*Q)[3] = (w == 0) ? Qu : Qv;
        for (int i = 0; i < 3; i++) Q[i][0] = s[i];
        int col = 1;
        for (int k = 0; k < 3 && col < 3; k++) {
            double e[3] = {0, 0, 0}; e[k] = 1.0;
            for (int j = 0; j < col; j++) {
                double dot = e[0]*Q[0][j] + e[1]*Q[1][j] + e[2]*Q[2][j];
                for (int i = 0; i < 3; i++) e[i] -= dot * Q[i][j];
            }
            double nrm = sqrt(e[0]*e[0] + e[1]*e[1] + e[2]*e[2]);
            if (nrm > 1e-6) { for (int i = 0; i < 3; i++) Q[i][col] = e[i] / nrm; col++; }
        }
    }
    Cpx ph[3] = { {1.0, 0.0}, c_exp(2.1), c_exp(-2.1) };
    for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) {
        Cpx acc = {0, 0};
        for (int m = 0; m < 3; m++) acc = c_add(acc, c_mul((Cpx){ Qv[i][m]*Qu[j][m], 0.0 }, ph[m]));
        C[i][j] = acc;
    }
}

/* Simulate exact 2D quadrant walk with NON-SQUARE grid Ga x Gb (fast for large T_run!) */
static void run_e2e_large(int D, double c, int Ga, int Gb, int a0, int b0, double sig_a, double sig_b, int tU, int T_run) {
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
    Cpx C[3][3]; build_coin(uvp, vp, C);

    Cpx *psi = (Cpx *)calloc((size_t)(Ga * Gb * 3), sizeof(Cpx));
    assert(psi != NULL);
    double nrm2 = 0.0;
    int amax = 2 * a0, bmax = 2 * b0;
    assert(amax < Ga && bmax < Gb);
    for (int a = 0; a <= amax; a++) {
        for (int b = 0; b <= bmax; b++) {
            double da = (double)(a - a0) / sig_a, db = (double)(b - b0) / sig_b;
            double env = exp(-0.5 * (da*da + db*db));
            for (int q = 0; q < 3; q++) {
                psi[(a * Gb + b) * 3 + q] = (Cpx){ env * vp[q], 0.0 };
                nrm2 += env * env * vp[q] * vp[q];
            }
        }
    }
    double inv = 1.0 / sqrt(nrm2);
    for (size_t i = 0; i < (size_t)(Ga * Gb * 3); i++) { psi[i].r *= inv; psi[i].i *= inv; }

    /* Phase-1 worst-case query cost to prepare support [0..amax] x [0..bmax] from |(0,0,0)> */
    int T_init = amax * tU + bmax * 2;

    for (int t = 0; t < T_run; t++) {
        for (int a = 0; a < Ga - 1; a++) {
            for (int b = 0; b < Gb - 1; b++) {
                Cpx *p0 = &psi[(a * Gb + b) * 3 + 0];
                Cpx *p1 = &psi[((a + 1) * Gb + b) * 3 + 1];
                Cpx *p2 = &psi[(a * Gb + (b + 1)) * 3 + 2];
                Cpx v0 = *p0, v1 = *p1, v2 = *p2;
                p0->r = U3[0][0]*v0.r + U3[0][1]*v1.r + U3[0][2]*v2.r;
                p0->i = U3[0][0]*v0.i + U3[0][1]*v1.i + U3[0][2]*v2.i;
                p1->r = U3[1][0]*v0.r + U3[1][1]*v1.r + U3[1][2]*v2.r;
                p1->i = U3[1][0]*v0.i + U3[1][1]*v1.i + U3[1][2]*v2.i;
                p2->r = U3[2][0]*v0.r + U3[2][1]*v1.r + U3[2][2]*v2.r;
                p2->i = U3[2][0]*v0.i + U3[2][1]*v1.i + U3[2][2]*v2.i;
            }
        }
        for (int a = 0; a < Ga; a++) {
            for (int b = 0; b < Gb; b++) {
                Cpx *p = &psi[(a * Gb + b) * 3];
                Cpx x0 = p[0], x1 = p[1], x2 = p[2];
                for (int i = 0; i < 3; i++) {
                    p[i] = c_add(c_add(c_mul(C[i][0], x0), c_mul(C[i][1], x1)), c_mul(C[i][2], x2));
                }
            }
        }
    }

    double ea = 0.0, eb = 0.0, end_nrm2 = 0.0, b0_mass = 0.0, edge_mass = 0.0;
    for (int a = 0; a < Ga; a++) for (int b = 0; b < Gb; b++) {
        double p = c_abs2(psi[(a*Gb+b)*3+0]) + c_abs2(psi[(a*Gb+b)*3+1]) + c_abs2(psi[(a*Gb+b)*3+2]);
        ea += (double)a * p; eb += (double)b * p; end_nrm2 += p;
        if (b == 0) b0_mass += p;
        if (a == Ga - 1 || b == Gb - 1) edge_mass += p;
    }
    int T_tot = T_init + T_run;
    double O_abs = (ea * au + eb * ap) / (double)T_tot;
    double rho_abs = (ea + eb) / (double)T_tot;
    double kappa_e2e = (O_abs * O_abs) / fmax(1e-12, 1.0 - rho_abs * rho_abs);
    double O_run = ((ea - (double)a0) * au + (eb - (double)b0) * ap) / (double)T_run;
    double rho_run = ((ea - (double)a0) + (eb - (double)b0)) / (double)T_run;
    double kappa_run = (O_run * O_run) / fmax(1e-12, 1.0 - rho_run * rho_run);
    printf("  D=%3d c=%.1f T_init=%4d T_run=%4d (T_tot=%5d): kappa_run=%.5f | kappa_E2E_ALL=%.5f "
           "(O/T=%.4f rho=%.4f, vs 8/pi^2=0.8106, th=%.4f) [nerr=%.1e b0=%.1e edge=%.1e]\n",
           D, c, T_init, T_run, T_tot, kappa_run, kappa_e2e, O_abs, rho_abs,
           2.0*(D-2.0)/(D-1.0), fabs(end_nrm2 - 1.0), b0_mass, edge_mass);
    assert(fabs(end_nrm2 - 1.0) < 1e-10);
    free(psi);
}

int main(void) {
    printf("=== END-TO-END FROM EMPTY DB |(0,0,0)> WITH ALL T_init + T_run QUERIES COUNTED ===\n");
    /* D=64 (tU=13, th_kappa = 1.9683): a0=10 (sig_a=3.5), b0=50 (sig_b=15) => T_init = 20*13 + 100*2 = 460 */
    run_e2e_large(64,  0.0, 500, 140, 10, 50, 3.5, 15.0, 13, 2000);
    run_e2e_large(64,  0.0, 820, 180, 10, 65, 3.5, 20.0, 13, 4000);
    /* D=256 (tU=25, th_kappa = 1.9922): a0=12 (sig_a=4), b0=70 (sig_b=22) => T_init = 24*25 + 140*2 = 880 */
    run_e2e_large(256, 0.0, 520, 200, 12, 70, 4.0, 22.0, 25, 4500);
    /* Also check c = 1.0 at D=64 (both va>0 AND vb>0!! So NEITHER a nor b ever approaches 0!) */
    run_e2e_large(64,  1.0, 460, 1100, 12, 16, 4.0, 5.0, 13, 2000);
    return 0;
}
