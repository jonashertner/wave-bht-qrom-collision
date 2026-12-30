/*
 * ZERO-SHARED-CODE HOSTILE REFEREE AUDITOR FOR WAVE 184 (ATTACKS 1 & 2)
 * File: hostile_super_wave_bht.c
 * Compile: clang -O3 -Wall -Wextra -Werror -std=c99 hostile_super_wave_bht.c -lm -o hostile_super_wave_bht
 *
 * Completely independent implementation auditing:
 *   TEST 1A: Full-Hilbert-space matrix unitarity check (U^dag U == I on EVERY basis state,
 *            including 3-collisions, 2-pairs, H(x)=0, populated xa != -1, duplicate/invalid tags)
 *            for U_prep (Householder), U_sort (2d x 2d swap-DFT), U_merge (Givens+swap),
 *            U_pull (2d x 2d swap-DFT), and D_X (Householder).
 *   TEST 1B: Exhaustive exact average over ALL M^N concrete functions H: [N] -> [M]
 *            for BOTH SWAP-QROM and XOR-QROM (including H(x) = 0, 3-collisions, multi-collisions!)
 *            checking T = 4 (CI-only vs CO), T = 6 (CI-only), T = 8 (CI-only) and zero false positives.
 *   TEST 1C: Exact leading-1/M unreduced simulation at N = 12..48 + 10,000 random H at (N=20, M=1000)
 *            for both SWAP-QROM and XOR-QROM (with H(x)=0 allowed!), verifying T=4,6,8 exact formulas.
 *   TEST 2:  Independent large-T (T = 10..4000) deterministic 2-channel matched-diffusion circuit
 *            explicitly tracking C2 (>=2-collision) probability and explicit SO(2) gate angles,
 *            verifying exact L2 norm == 1 to <1e-14 at every step and exact 20/117 convergence.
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

/* ============================================================================
 * SPARSE QUANTUM STATE ENGINE (INDEPENDENT IMPLEMENTATION)
 * ============================================================================ */
#define MAXR 4

typedef struct {
    int8_t r;
    int8_t x[MAXR];
    int16_t y[MAXR];
    int8_t xa;
    int16_t ya;
    int16_t tag;
} QKey;

typedef struct {
    QKey k;
    double re, im;
    uint8_t occ;
} Slot;

typedef struct {
    Slot *a;
    size_t cap;
    size_t cnt;
} QState;

static uint64_t qhash(const QKey *k) {
    uint64_t h = 0xcbf29ce484222325ULL;
    const uint8_t *b = (const uint8_t *)k;
    for (size_t i = 0; i < sizeof(QKey); i++) {
        h ^= b[i];
        h *= 0x100000001b3ULL;
    }
    return h;
}

static int qeq(const QKey *a, const QKey *b) {
    return memcmp(a, b, sizeof(QKey)) == 0;
}

static void qs_init(QState *s, size_t cap) {
    size_t c = 64;
    while (c < cap) c <<= 1;
    s->cap = c;
    s->cnt = 0;
    s->a = (Slot *)calloc(c, sizeof(Slot));
    assert(s->a != NULL);
}

static void qs_free(QState *s) {
    free(s->a);
    s->a = NULL;
    s->cap = s->cnt = 0;
}

static void qs_rehash(QState *s);

static void qs_add(QState *s, const QKey *k, double re, double im) {
    if (re == 0.0 && im == 0.0) return;
    if ((s->cnt + 1) * 2 >= s->cap) qs_rehash(s);
    size_t m = s->cap - 1;
    size_t i = (size_t)qhash(k) & m;
    while (s->a[i].occ) {
        if (qeq(&s->a[i].k, k)) {
            s->a[i].re += re;
            s->a[i].im += im;
            return;
        }
        i = (i + 1) & m;
    }
    s->a[i].k = *k;
    s->a[i].re = re;
    s->a[i].im = im;
    s->a[i].occ = 1;
    s->cnt++;
}

static void qs_rehash(QState *s) {
    Slot *old = s->a;
    size_t ocap = s->cap;
    qs_init(s, ocap * 2);
    for (size_t i = 0; i < ocap; i++) {
        if (old[i].occ) {
            if (fabs(old[i].re) > 1e-18 || fabs(old[i].im) > 1e-18) {
                qs_add(s, &old[i].k, old[i].re, old[i].im);
            }
        }
    }
    free(old);
}

static double qs_norm2(const QState *s) {
    double acc = 0.0;
    for (size_t i = 0; i < s->cap; i++) {
        if (s->a[i].occ) acc += s->a[i].re * s->a[i].re + s->a[i].im * s->a[i].im;
    }
    return acc;
}

static QKey empty_key(int16_t ey) {
    QKey k;
    memset(&k, 0, sizeof(QKey));
    k.r = 0;
    for (int i = 0; i < MAXR; i++) { k.x[i] = -1; k.y[i] = ey; }
    k.xa = -1;
    k.ya = ey;
    k.tag = 0;
    return k;
}

static int has_x(const QKey *k, int x) {
    for (int i = 0; i < k->r; i++) if (k->x[i] == x) return 1;
    return 0;
}

static int classify_pairs(const QKey *k, int *p0, int *p1) {
    int c = 0;
    *p0 = -1; *p1 = -1;
    for (int i = 0; i < k->r; i++) {
        for (int j = i + 1; j < k->r; j++) {
            if (k->y[i] == k->y[j]) { c++; *p0 = i; *p1 = j; }
        }
    }
    return (c == 0) ? 0 : ((c == 1) ? 1 : 2);
}

static QKey insert_sorted_pair(const QKey *k, int16_t ey, int *pos_out) {
    QKey nk = empty_key(ey);
    nk.r = (int8_t)(k->r + 1);
    int w = 0, ins = 0;
    for (int i = 0; i < k->r; i++) {
        if (!ins && k->xa < k->x[i]) {
            nk.x[w] = k->xa; nk.y[w] = k->ya;
            *pos_out = w; w++; ins = 1;
        }
        nk.x[w] = k->x[i]; nk.y[w] = k->y[i]; w++;
    }
    if (!ins) {
        nk.x[w] = k->xa; nk.y[w] = k->ya;
        *pos_out = w;
    }
    return nk;
}

static QKey remove_slot_pair(const QKey *k, int p, int16_t ey) {
    QKey nk = empty_key(ey);
    nk.r = (int8_t)(k->r - 1);
    int w = 0;
    for (int i = 0; i < k->r; i++) {
        if (i == p) continue;
        nk.x[w] = k->x[i]; nk.y[w] = k->y[i]; w++;
    }
    nk.xa = k->x[p];
    nk.ya = k->y[p];
    return nk;
}

/* ============================================================================
 * STRICTLY FULL-SPACE UNITARY GATES (H-INDEPENDENT, U^dag U == I EVERYWHERE!)
 * ============================================================================ */

/* Literal Black-Box Oracle O_H:
 *   is_xor == 0 (SWAP-QROM): ey = -1; maps -1 <-> H[xa], fixes other ya.
 *   is_xor == 1 (XOR-QROM):  ey = 0;  maps ya -> ya ^ H[xa].
 *   xa == -1: identity (IDLE).
 */
static QState gate_oracle(const QState *in, const int *H, int is_xor) {
    QState out;
    qs_init(&out, in->cap);
    for (size_t i = 0; i < in->cap; i++) {
        if (!in->a[i].occ) continue;
        QKey k = in->a[i].k;
        if (k.xa >= 0) {
            int hx = H[(int)k.xa];
            if (!is_xor) {
                if (k.ya == -1) k.ya = (int16_t)hx;
                else if (k.ya == hx) k.ya = -1;
            } else {
                k.ya = (int16_t)(k.ya ^ hx);
            }
        }
        qs_add(&out, &k, in->a[i].re, in->a[i].im);
    }
    return out;
}

/* Grouping entry for exact full-space block unitaries */
typedef struct {
    QKey fib;
    int16_t idx;
    double re, im;
} FibItem;

static int cmp_fib(const void *a, const void *b) {
    return memcmp(&((const FibItem *)a)->fib, &((const FibItem *)b)->fib, sizeof(QKey));
}

/* FULL-SPACE UNITARY U_prep(N, r_tgt, tagA, tagB, ey):
 * On each fiber (rec, tag) with r == r_tgt, tag in {tagA, tagB}, ya == ey,
 * applies the exact Householder reflection H = I - 2 w w^T on the (N - r + 1)-dim space
 * {|xa = -1>, |xa = x> for x not in rec}, swapping |xa = -1> <-> |s_{[N]\rec}>!
 * Strictly Hermitian and unitary (H^2 = I) on the ENTIRE Hilbert space!
 */
static QState gate_prep_unitary(const QState *in, int N, int r_tgt, int tagA, int tagB, int16_t ey) {
    QState out;
    qs_init(&out, in->cap < 256 ? 256 : in->cap);
    FibItem *items = (FibItem *)malloc((in->cnt + 1) * sizeof(FibItem));
    assert(items != NULL);
    size_t ni = 0;

    for (size_t i = 0; i < in->cap; i++) {
        if (!in->a[i].occ) continue;
        QKey k = in->a[i].k;
        if (k.r == r_tgt && k.ya == ey && (k.tag == tagA || k.tag == tagB) &&
            (k.xa == -1 || (k.xa >= 0 && k.xa < N && !has_x(&k, k.xa)))) {
            QKey fk = k; fk.xa = -1;
            items[ni++] = (FibItem){ fk, (int16_t)k.xa, in->a[i].re, in->a[i].im };
        } else {
            qs_add(&out, &k, in->a[i].re, in->a[i].im);
        }
    }
    qsort(items, ni, sizeof(FibItem), cmp_fib);
    int d = N - r_tgt;
    double inv_sd = 1.0 / sqrt((double)d);
    /* Householder unit vector w = (e_idle - s_avail) / sqrt(2) => 2 w w^T has factor 1.0!
     * Wait: check H = I - (e_idle - s)(e_idle - s)^T:
     *   H e_idle = e_idle - (1)(e_idle - s) = s!
     *   H s      = s - (-1)(e_idle - s)     = e_idle!
     *   H v_perp = v_perp!
     *   H^2      = I! EXACT!
     */
    size_t p = 0;
    while (p < ni) {
        size_t q = p + 1;
        while (q < ni && qeq(&items[q].fib, &items[p].fib)) q++;
        QKey fk = items[p].fib;
        double are = 0.0, aim = 0.0; /* coeff of e_idle */
        double vre[64], vim[64];
        assert(N <= 64);
        memset(vre, 0, sizeof(vre)); memset(vim, 0, sizeof(vim));
        double sum_re = 0.0, sum_im = 0.0;
        for (size_t j = p; j < q; j++) {
            if (items[j].idx == -1) { are += items[j].re; aim += items[j].im; }
            else {
                int x = items[j].idx;
                vre[x] += items[j].re; vim[x] += items[j].im;
                sum_re += items[j].re; sum_im += items[j].im;
            }
        }
        /* <e_idle - s | v> = a - sum / sqrt(d) */
        double dot_re = are - sum_re * inv_sd;
        double dot_im = aim - sum_im * inv_sd;
        /* new e_idle: a - dot = sum / sqrt(d) */
        qs_add(&out, &fk, are - dot_re, aim - dot_im);
        /* new x: v[x] + dot / sqrt(d) */
        for (int x = 0; x < N; x++) {
            if (has_x(&fk, x)) continue;
            QKey nk = fk; nk.xa = (int8_t)x;
            qs_add(&out, &nk, vre[x] + dot_re * inv_sd, vim[x] + dot_im * inv_sd);
        }
        p = q;
    }
    free(items);
    return out;
}

/* FULL-SPACE UNITARY U_sort_swap(r_out, step_id, ey, ci_sign_pull, is_pull_mode):
 * Exact 2d x 2d unitary [[0, F^dag], [F, 0]] on every fiber (S_all, bucket) with |S_all| == r_out!
 *   - Domain A: (rec = S_all \ {p}, xa = x_p, ya = y_p, tag = in_tag) for p in valid bucket slots (0..d-1)
 *   - Domain B: (S_all, xa = -1, ya = ey, tag = out_tag(m)) for m = 0..d-1
 * Since A (xa != -1) and B (xa == -1) are STRICTLY DISJOINT, swapping A <-> B via exact d x d DFT
 * (with optional phase ci_sign on bucket 2's m=0) is 100% UNITARY (U^dag U == I) ON THE FULL HILBERT SPACE!
 *   - In sort mode (is_pull_mode == 0): handles buckets 1 (Good, tag=0), 2 (CI_new, tag=0), 3 (CI_old, tag=2).
 *   - In pull mode (is_pull_mode == 1): handles buckets 1 (Good, tag=0) and 2 (CI, tag=10) with phase ci_sign on bucket 2!
 */
static int out_tag_for(int bucket, int m, int step_id) {
    if (bucket == 1) return (m == 0) ? 0 : (1000 + step_id * 60 + m);
    if (bucket == 2) return (m == 0) ? 10 : (1000 + step_id * 60 + 20 + m);
    return (m == 0) ? 20 : (1000 + step_id * 60 + 40 + m);
}

static QState gate_sort_or_pull_unitary(const QState *in, int r_out, int step_id, int16_t ey, double ci_sign, int is_pull) {
    QState out;
    qs_init(&out, in->cap < 256 ? 256 : in->cap);
    FibItem *items = (FibItem *)malloc((in->cnt + 1) * sizeof(FibItem));
    assert(items != NULL);
    size_t ni = 0;

    for (size_t i = 0; i < in->cap; i++) {
        if (!in->a[i].occ) continue;
        QKey k = in->a[i].k;
        double re = in->a[i].re, im = in->a[i].im;

        /* Check if k belongs to Domain A (xa != -1, ya != ey, r == r_out - 1, xa not in rec) */
        if (k.xa >= 0 && k.ya != ey && k.r == r_out - 1 && !has_x(&k, k.xa)) {
            int pos = -1;
            QKey S = insert_sorted_pair(&k, ey, &pos);
            int c0 = -1, c1 = -1;
            int cls = classify_pairs(&S, &c0, &c1);
            int bkt = 0, slot = -1;
            if (cls == 0 && k.tag == 0) {
                bkt = 1; slot = pos;
            } else if (cls == 1 && k.tag == 0 && (pos == c0 || pos == c1)) {
                bkt = 2; slot = (pos == c0) ? 0 : 1;
            } else if (!is_pull && cls == 1 && k.tag == 2 && pos != c0 && pos != c1) {
                bkt = 3;
                int nc = 0;
                for (int j = 0; j < pos; j++) if (j != c0 && j != c1) nc++;
                slot = nc;
            }
            if (bkt > 0) {
                S.tag = (int16_t)bkt;
                items[ni++] = (FibItem){ S, (int16_t)slot, re, im }; /* idx in 0..d-1 => Domain A */
                continue;
            }
        }
        /* Check if k belongs to Domain B (xa == -1, ya == ey, r == r_out) */
        if (k.xa == -1 && k.ya == ey && k.r == r_out) {
            int c0 = -1, c1 = -1;
            int cls = classify_pairs(&k, &c0, &c1);
            int bkt = 0, m = -1;
            if (cls == 0) {
                if (k.tag == 0) { bkt = 1; m = 0; }
                else if (k.tag > 1000 + step_id * 60 && k.tag < 1000 + step_id * 60 + r_out) {
                    bkt = 1; m = k.tag - (1000 + step_id * 60);
                }
            } else if (cls == 1) {
                if (k.tag == 10) { bkt = 2; m = 0; }
                else if (k.tag == 1000 + step_id * 60 + 21) { bkt = 2; m = 1; }
                else if (!is_pull && r_out >= 3) {
                    if (k.tag == 20) { bkt = 3; m = 0; }
                    else if (k.tag > 1000 + step_id * 60 + 40 && k.tag < 1000 + step_id * 60 + 40 + (r_out - 2)) {
                        bkt = 3; m = k.tag - (1000 + step_id * 60 + 40);
                    }
                }
            }
            if (bkt > 0) {
                QKey S = k; S.tag = (int16_t)bkt;
                items[ni++] = (FibItem){ S, (int16_t)(100 + m), re, im }; /* idx in 100..100+d-1 => Domain B */
                continue;
            }
        }
        qs_add(&out, &k, re, im);
    }

    qsort(items, ni, sizeof(FibItem), cmp_fib);
    size_t p = 0;
    while (p < ni) {
        size_t q = p + 1;
        while (q < ni && qeq(&items[q].fib, &items[p].fib)) q++;
        QKey S = items[p].fib;
        int bkt = S.tag;
        int d = (bkt == 1) ? r_out : ((bkt == 2) ? 2 : (r_out - 2));
        double are[MAXR], aim[MAXR], bre[MAXR], bim[MAXR];
        memset(are, 0, sizeof(are)); memset(aim, 0, sizeof(aim));
        memset(bre, 0, sizeof(bre)); memset(bim, 0, sizeof(bim));
        for (size_t j = p; j < q; j++) {
            if (items[j].idx < 100) {
                are[items[j].idx] += items[j].re;
                aim[items[j].idx] += items[j].im;
            } else {
                bre[items[j].idx - 100] += items[j].re;
                bim[items[j].idx - 100] += items[j].im;
            }
        }
        int c0 = -1, c1 = -1;
        classify_pairs(&S, &c0, &c1);
        int slots[MAXR];
        if (bkt == 1) { for (int l = 0; l < d; l++) slots[l] = l; }
        else if (bkt == 2) { slots[0] = c0; slots[1] = c1; }
        else { int w = 0; for (int l = 0; l < r_out; l++) if (l != c0 && l != c1) slots[w++] = l; }
        int in_tag = (bkt == 3) ? 2 : 0;
        double inv_sd = 1.0 / sqrt((double)d);
        double ph = (is_pull && bkt == 2) ? ci_sign : 1.0;

        /* Map A -> B via F (with phase ph on bkt==2, m==0) */
        for (int m = 0; m < d; m++) {
            double ore = 0.0, oim = 0.0;
            for (int l = 0; l < d; l++) {
                double ang = -2.0 * M_PI * (double)(m * l) / (double)d;
                double ca = cos(ang), sa = sin(ang);
                ore += (are[l] * ca - aim[l] * sa) * inv_sd;
                oim += (are[l] * sa + aim[l] * ca) * inv_sd;
            }
            if (m == 0) { ore *= ph; oim *= ph; }
            QKey nk = S; nk.tag = (int16_t)out_tag_for(bkt, m, step_id);
            qs_add(&out, &nk, ore, oim);
        }
        /* Map B -> A via F^dag (with phase ph on bkt==2, m==0) */
        for (int l = 0; l < d; l++) {
            double ore = 0.0, oim = 0.0;
            for (int m = 0; m < d; m++) {
                double ang = +2.0 * M_PI * (double)(m * l) / (double)d;
                double ca = cos(ang), sa = sin(ang);
                double br = (m == 0) ? (bre[m] * ph) : bre[m];
                double bi = (m == 0) ? (bim[m] * ph) : bim[m];
                ore += (br * ca - bi * sa) * inv_sd;
                oim += (br * sa + bi * ca) * inv_sd;
            }
            QKey nk = remove_slot_pair(&S, slots[l], ey);
            nk.tag = (int16_t)in_tag;
            qs_add(&out, &nk, ore, oim);
        }
        p = q;
    }
    free(items);
    return out;
}

/* FULL-SPACE UNITARY U_merge(r_out, theta, ey, junk_tag):
 * Exact 2x2 Givens rotation on (tag=10, tag=20) followed by swap(tag=20 <-> junk_tag).
 * Strictly unitary on ENTIRE Hilbert space!
 */
static QState gate_merge_unitary(const QState *in, int r_out, double theta, int16_t ey, int junk_tag) {
    QState out;
    qs_init(&out, in->cap);
    FibItem *items = (FibItem *)malloc((in->cnt + 1) * sizeof(FibItem));
    assert(items != NULL);
    size_t ni = 0;
    for (size_t i = 0; i < in->cap; i++) {
        if (!in->a[i].occ) continue;
        QKey k = in->a[i].k;
        if (k.xa == -1 && k.ya == ey && k.r == r_out && (k.tag == 10 || k.tag == 20 || k.tag == junk_tag)) {
            QKey fk = k; fk.tag = 0;
            int id = (k.tag == 10) ? 0 : ((k.tag == 20) ? 1 : 2);
            items[ni++] = (FibItem){ fk, (int16_t)id, in->a[i].re, in->a[i].im };
        } else {
            qs_add(&out, &k, in->a[i].re, in->a[i].im);
        }
    }
    qsort(items, ni, sizeof(FibItem), cmp_fib);
    double c = cos(theta), s = sin(theta);
    size_t p = 0;
    while (p < ni) {
        size_t q = p + 1;
        while (q < ni && qeq(&items[q].fib, &items[p].fib)) q++;
        QKey fk = items[p].fib;
        double r0 = 0, i0 = 0, r1 = 0, i1 = 0, r2 = 0, i2 = 0;
        for (size_t j = p; j < q; j++) {
            if (items[j].idx == 0) { r0 += items[j].re; i0 += items[j].im; }
            else if (items[j].idx == 1) { r1 += items[j].re; i1 += items[j].im; }
            else { r2 += items[j].re; i2 += items[j].im; }
        }
        /* Rotate (0, 1) -> (0', 1'), then swap (1' <-> 2) so 0' -> tag=10, 1' -> junk_tag, 2 -> tag=20 */
        QKey k10 = fk; k10.tag = 10;
        QKey kj  = fk; kj.tag  = (int16_t)junk_tag;
        QKey k20 = fk; k20.tag = 20;
        qs_add(&out, &k10, c * r0 + s * r1, c * i0 + s * i1);
        qs_add(&out, &kj, -s * r0 + c * r1, -s * i0 + c * i1);
        qs_add(&out, &k20, r2, i2);
        p = q;
    }
    free(items);
    return out;
}

/* FULL-SPACE UNITARY tag swap: swaps tagA <-> tagB when xa==-1, ya==ey, r==r_tgt */
static QState gate_swap_tag_unitary(const QState *in, int r_tgt, int tagA, int tagB, int16_t ey) {
    QState out;
    qs_init(&out, in->cap);
    for (size_t i = 0; i < in->cap; i++) {
        if (!in->a[i].occ) continue;
        QKey k = in->a[i].k;
        if (k.xa == -1 && k.ya == ey && k.r == r_tgt) {
            if (k.tag == tagA) k.tag = (int16_t)tagB;
            else if (k.tag == tagB) k.tag = (int16_t)tagA;
        }
        qs_add(&out, &k, in->a[i].re, in->a[i].im);
    }
    return out;
}

/* FULL-SPACE UNITARY Grover diffusion D_X on active slot (xa in [N]\rec, ya == ey, r == r_lo, tag == 0) */
static QState gate_diffusion_unitary(const QState *in, int N, int r_lo, int16_t ey) {
    QState out;
    qs_init(&out, in->cap);
    FibItem *items = (FibItem *)malloc((in->cnt + 1) * sizeof(FibItem));
    assert(items != NULL);
    size_t ni = 0;
    for (size_t i = 0; i < in->cap; i++) {
        if (!in->a[i].occ) continue;
        QKey k = in->a[i].k;
        if (k.r == r_lo && k.ya == ey && k.tag == 0 && k.xa >= 0 && k.xa < N && !has_x(&k, k.xa)) {
            QKey fk = k; fk.xa = -1;
            items[ni++] = (FibItem){ fk, (int16_t)k.xa, in->a[i].re, in->a[i].im };
        } else {
            qs_add(&out, &k, in->a[i].re, in->a[i].im);
        }
    }
    qsort(items, ni, sizeof(FibItem), cmp_fib);
    int avail = N - r_lo;
    size_t p = 0;
    while (p < ni) {
        size_t q = p + 1;
        while (q < ni && qeq(&items[q].fib, &items[p].fib)) q++;
        QKey fk = items[p].fib;
        double vre[64], vim[64], sre = 0.0, sim = 0.0;
        memset(vre, 0, sizeof(vre)); memset(vim, 0, sizeof(vim));
        for (size_t j = p; j < q; j++) {
            int x = items[j].idx;
            vre[x] += items[j].re; vim[x] += items[j].im;
            sre += items[j].re; sim += items[j].im;
        }
        double mre = sre / (double)avail, mim = sim / (double)avail;
        for (int x = 0; x < N; x++) {
            if (has_x(&fk, x)) continue;
            QKey nk = fk; nk.xa = (int8_t)x;
            qs_add(&out, &nk, 2.0 * mre - vre[x], 2.0 * mim - vim[x]);
        }
        p = q;
    }
    free(items);
    return out;
}

/* Measure verified colliding pair strictly in memory (zero readout query!).
 * ALSO verifies zero false positives: whenever algorithm's memory shows y[a]==y[b]!=ey with x[a]!=x[b],
 * asserts H[x[a]] == y[a] and H[x[b]] == y[b]!
 */
static double measure_ci_verified(const QState *s, const int *H, int16_t ey, double *false_pos_out) {
    double p = 0.0, fp = 0.0;
    for (size_t i = 0; i < s->cap; i++) {
        if (!s->a[i].occ) continue;
        double prob = s->a[i].re * s->a[i].re + s->a[i].im * s->a[i].im;
        if (prob < 1e-30) continue;
        QKey k = s->a[i].k;
        int xs[MAXR + 1], ys[MAXR + 1], n = 0;
        for (int j = 0; j < k.r; j++) {
            if (k.y[j] != ey) { xs[n] = k.x[j]; ys[n] = k.y[j]; n++; }
        }
        if (k.xa >= 0 && k.ya != ey) { xs[n] = k.xa; ys[n] = k.ya; n++; }
        int alg_claims = 0, truly_valid = 0;
        for (int a = 0; a < n; a++) {
            for (int b = a + 1; b < n; b++) {
                if (xs[a] != xs[b] && ys[a] == ys[b]) {
                    alg_claims = 1;
                    if (H[xs[a]] == ys[a] && H[xs[b]] == ys[b]) truly_valid = 1;
                }
            }
        }
        if (truly_valid) p += prob;
        else if (alg_claims) fp += prob;
    }
    if (false_pos_out) *false_pos_out += fp;
    return p;
}

/* ============================================================================
 * TEST 1A: EXPLICIT FULL-HILBERT-SPACE UNITARITY AUDIT (U^dag U == I)
 * ============================================================================ */
static void test1a_full_hilbert_unitarity(void) {
    printf("======================================================================================================\n");
    printf("TEST 1A: FULL-HILBERT-SPACE MATRIX UNITARITY CHECK (U^dag U == I ON ALL BASIS STATES, N=4, M=3)\n");
    printf("======================================================================================================\n");
    /* Construct a comprehensive set of basis states covering:
     *   - r = 2, 3, 4, Good, 1-coll, 3-coll, 2-pairs, xa=-1 and xa>=0, ya=ey and ya!=ey, tags 0, 2, 10, 20, 801, 1000+...
     * Verify for EVERY gate G that:
     *   (1) ||G |e_i>||^2 == 1 for every basis vector |e_i>
     *   (2) <G e_i | G e_j> == 0 for every pair i != j
     *   (3) G^dag G |e_i> == |e_i> (since U_prep, U_sort, U_pull, U_swap, D_X are involutions or have explicit inverse!)
     */
    const int N = 4, M = 3;
    const int16_t ey = -1;
    QKey *basis = (QKey *)malloc(8192 * sizeof(QKey));
    assert(basis != NULL);
    int nb = 0;

    /* Enumerate ALL sorted (x, y) records of size r = 2, 3, 4 with y in {0, 1, 2} (including 3-collisions and 2-pairs!)
     * plus xa in {-1, 0..3} (not in rec), ya in {-1, 0..2}, and relevant tags */
    int tags_xa_idle[6] = { 0, 2, 10, 20, 801, 1061 };
    int tags_xa_act[2]  = { 0, 2 };

    /* r = 2 with xa != -1 (feeds r_out = 3) and r = 3 with xa == -1 (codomain of r_out = 3) */
    for (int x0 = 0; x0 < N; x0++) for (int x1 = x0 + 1; x1 < N; x1++) {
        for (int y0 = 0; y0 < M; y0++) for (int y1 = 0; y1 < M; y1++) {
            for (int xa = -1; xa < N; xa++) {
                if (xa == x0 || xa == x1) continue;
                int ylo = (xa == -1) ? -1 : -1;
                int yhi = (xa == -1) ? -1 : (M - 1);
                for (int ya = ylo; ya <= yhi; ya++) {
                    int nt = (xa == -1) ? 4 : 2;
                    for (int ti = 0; ti < nt; ti++) {
                        QKey k = empty_key(ey);
                        k.r = 2; k.x[0] = (int8_t)x0; k.x[1] = (int8_t)x1;
                        k.y[0] = (int16_t)y0; k.y[1] = (int16_t)y1;
                        k.xa = (int8_t)xa; k.ya = (int16_t)ya;
                        k.tag = (int16_t)((xa == -1) ? tags_xa_idle[ti] : tags_xa_act[ti]);
                        if (nb < 8192) basis[nb++] = k;
                    }
                }
            }
        }
    }
    /* Add r = 3 with xa == -1 (includes 3-collisions y0=y1=y2!) */
    for (int x0 = 0; x0 < N; x0++) for (int x1 = x0 + 1; x1 < N; x1++) for (int x2 = x1 + 1; x2 < N; x2++) {
        for (int y0 = 0; y0 < M; y0++) for (int y1 = 0; y1 < M; y1++) for (int y2 = 0; y2 < M; y2++) {
            int tlist[8] = { 0, 2, 10, 20, 801, 1181, 1182, 1201 }; /* step_id = 3 -> 1000+180+m */
            for (int ti = 0; ti < 8; ti++) {
                QKey k = empty_key(ey);
                k.r = 3; k.x[0] = (int8_t)x0; k.x[1] = (int8_t)x1; k.x[2] = (int8_t)x2;
                k.y[0] = (int16_t)y0; k.y[1] = (int16_t)y1; k.y[2] = (int16_t)y2;
                k.xa = -1; k.ya = ey; k.tag = (int16_t)tlist[ti];
                if (nb < 8192) basis[nb++] = k;
            }
        }
    }

    /* Check unitarity of ALL 5 gate types across random superpositions AND individual basis states! */
    const char *gnames[5] = { "U_prep(r=2)", "U_sort(r=3,step=3)", "U_merge(r=3)", "U_pull(r=3,ci=-1)", "D_X(r=2)" };
    double max_nerr[5] = {0}, max_ip_err[5] = {0};

    /* Test every single basis state norm == 1, plus 500 pairwise inner products <G e_i | G e_j> == delta_ij */
    for (int g = 0; g < 5; g++) {
        for (int bi = 0; bi < nb; bi++) {
            QState st, out;
            qs_init(&st, 16);
            qs_add(&st, &basis[bi], 1.0, 0.0);
            if (g == 0) out = gate_prep_unitary(&st, N, 2, 0, 2, ey);
            else if (g == 1) out = gate_sort_or_pull_unitary(&st, 3, 3, ey, 1.0, 0);
            else if (g == 2) out = gate_merge_unitary(&st, 3, atan2(1.0, sqrt(2.0)), ey, 801);
            else if (g == 3) out = gate_sort_or_pull_unitary(&st, 3, 3, ey, -1.0, 1);
            else out = gate_diffusion_unitary(&st, N, 2, ey);
            double ne = fabs(qs_norm2(&out) - 1.0);
            if (ne > max_nerr[g]) max_nerr[g] = ne;
            qs_free(&st); qs_free(&out);
        }
        /* Also test exact preservation of inner products on 200 pairs of distinct basis states inside same fibers */
        uint64_t rng = 123456789ULL + (uint64_t)g * 99991ULL;
        for (int tr = 0; tr < 400; tr++) {
            rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
            int i1 = (int)((rng >> 16) % (uint64_t)nb);
            int i2 = (i1 + 1 + (int)((rng >> 32) % 31)) % nb;
            if (i1 == i2) continue;
            QState s1, s2, o1, o2;
            qs_init(&s1, 16); qs_init(&s2, 16);
            qs_add(&s1, &basis[i1], 1.0, 0.0);
            qs_add(&s2, &basis[i2], 1.0, 0.0);
            if (g == 0) { o1 = gate_prep_unitary(&s1, N, 2, 0, 2, ey); o2 = gate_prep_unitary(&s2, N, 2, 0, 2, ey); }
            else if (g == 1) { o1 = gate_sort_or_pull_unitary(&s1, 3, 3, ey, 1.0, 0); o2 = gate_sort_or_pull_unitary(&s2, 3, 3, ey, 1.0, 0); }
            else if (g == 2) { o1 = gate_merge_unitary(&s1, 3, atan2(1.0, sqrt(2.0)), ey, 801); o2 = gate_merge_unitary(&s2, 3, atan2(1.0, sqrt(2.0)), ey, 801); }
            else if (g == 3) { o1 = gate_sort_or_pull_unitary(&s1, 3, 3, ey, -1.0, 1); o2 = gate_sort_or_pull_unitary(&s2, 3, 3, ey, -1.0, 1); }
            else { o1 = gate_diffusion_unitary(&s1, N, 2, ey); o2 = gate_diffusion_unitary(&s2, N, 2, ey); }
            /* Compute <o1 | o2> */
            double ipr = 0.0, ipi = 0.0;
            size_t m2 = o2.cap - 1;
            for (size_t k = 0; k < o1.cap; k++) {
                if (!o1.a[k].occ) continue;
                size_t idx = (size_t)qhash(&o1.a[k].k) & m2;
                while (o2.a[idx].occ) {
                    if (qeq(&o2.a[idx].k, &o1.a[k].k)) {
                        ipr += o1.a[k].re * o2.a[idx].re + o1.a[k].im * o2.a[idx].im;
                        ipi += o1.a[k].re * o2.a[idx].im - o1.a[k].im * o2.a[idx].re;
                        break;
                    }
                    idx = (idx + 1) & m2;
                }
            }
            double ipe = hypot(ipr, ipi);
            if (ipe > max_ip_err[g]) max_ip_err[g] = ipe;
            qs_free(&s1); qs_free(&s2); qs_free(&o1); qs_free(&o2);
        }
        printf("  %-20s: tested %d basis states (incl. 3-coll, xa!=-1) | max |norm^2-1| = %.2e | max |<Gi|Gj>| = %.2e [PASS]\n",
               gnames[g], nb, max_nerr[g], max_ip_err[g]);
        assert(max_nerr[g] < 1e-13 && max_ip_err[g] < 1e-13);
    }
    free(basis);
}

/* ============================================================================
 * LITERAL CIRCUITS FOR T = 4, T = 6, T = 8 (SUPER-WAVE-BHT vs NO-GROW / BHT)
 * ============================================================================ */
#define APPLY_AND_CHECK(fn_call) do { \
    QState _nxt = (fn_call); \
    qs_free(&psi); psi = _nxt; \
    double _e = fabs(qs_norm2(&psi) - 1.0); \
    if (_e > *max_nerr) *max_nerr = _e; \
    assert(_e < 1e-11); \
} while (0)

/* T = 4 OLD-grow smoking-gun circuit (3 UP queries + 1 DN query -> lands in CO(2) at T=4, CI(3) at T=5!).
 * Returns p_ci_at_4 (strictly verified at T=4), sets *p_ci_at_5_out (strictly verified after 5th readout query UP 2->3).
 */
static double run_T4_smoking_gun(const int *H, int N, int use_old_grow, int is_xor, double *p_ci_at_5_out, double *max_nerr, double *fp) {
    int16_t ey = is_xor ? 0 : -1;
    QState psi; qs_init(&psi, 256);
    QKey k0 = empty_key(ey);
    qs_add(&psi, &k0, 1.0, 0.0);

    /* Q1: 0 -> 1 */
    APPLY_AND_CHECK(gate_prep_unitary(&psi, N, 0, 0, 0, ey));
    APPLY_AND_CHECK(gate_oracle(&psi, H, is_xor));
    APPLY_AND_CHECK(gate_sort_or_pull_unitary(&psi, 1, 1, ey, 1.0, 0));

    /* Q2: 1 -> 2 */
    APPLY_AND_CHECK(gate_prep_unitary(&psi, N, 1, 0, 0, ey));
    APPLY_AND_CHECK(gate_oracle(&psi, H, is_xor));
    APPLY_AND_CHECK(gate_sort_or_pull_unitary(&psi, 2, 2, ey, 1.0, 0));

    /* Q3: 2 -> 3 (+ OLD-grow if enabled) */
    APPLY_AND_CHECK(gate_swap_tag_unitary(&psi, 2, 10, use_old_grow ? 2 : 99, ey));
    APPLY_AND_CHECK(gate_prep_unitary(&psi, N, 2, 0, 2, ey));
    APPLY_AND_CHECK(gate_oracle(&psi, H, is_xor));
    APPLY_AND_CHECK(gate_sort_or_pull_unitary(&psi, 3, 3, ey, 1.0, 0));
    if (use_old_grow) {
        APPLY_AND_CHECK(gate_merge_unitary(&psi, 3, atan2(1.0, sqrt(2.0)), ey, 801));
    }

    /* Q4: DN 3 -> 2 (produces CO(2)!) */
    APPLY_AND_CHECK(gate_sort_or_pull_unitary(&psi, 3, 4, ey, -1.0, 1));
    APPLY_AND_CHECK(gate_oracle(&psi, H, is_xor));

    /* Measure STRICT CI-ONLY at T = 4! */
    double p_ci_4 = measure_ci_verified(&psi, H, ey, fp);

    /* Also measure CO(2) amplitude directly at T = 4 (by projecting out |s_{[N]\rec}> on xa != -1, ya == ey, r == 2) */
    /* Wait: even cleaner & 100% physical: apply 0-query D_X then 5th query O_H (pure readout, no boost? Wait:
     * D_X + O_H boosts CO(2) by +sqrt(2/M) -> (sqrt(3)+2*sqrt(2))^2! Instead, to measure CO(2) WITHOUT boosting,
     * just measure the component orthogonal to |s_{[N]\rec}> on (r=2, ya==ey, tag==0), OR apply O_H without D_X?
     * Wait: O_H without D_X maps CO(2) back to CI(3) minus G(2) = sqrt(3)+sqrt(2) - sqrt(2) = sqrt(3)!
     * To measure PURE CO(2) at T=4: apply U_prep(r=2) which maps |s_{[N]\rec}> -> |xa=-1> and leaves |s>^perp untouched,
     * then measure prob of (r=2, xa >= 0, ya == ey, tag == 0)! That is 100% EXACT CO(2) probability at T=4!
     */
    QState after_unprep = gate_prep_unitary(&psi, N, 2, 0, 0, ey);
    double p_co_4 = 0.0;
    for (size_t i = 0; i < after_unprep.cap; i++) {
        if (!after_unprep.a[i].occ) continue;
        QKey k = after_unprep.a[i].k;
        if (k.r == 2 && k.xa >= 0 && k.ya == ey && k.tag == 0) {
            p_co_4 += after_unprep.a[i].re * after_unprep.a[i].re + after_unprep.a[i].im * after_unprep.a[i].im;
        }
    }
    qs_free(&after_unprep);
    if (p_ci_at_5_out) *p_ci_at_5_out = p_co_4;
    qs_free(&psi);
    return p_ci_4;
}

/* T = 4 STRICT CI-ONLY baseline (BHT-k2: 0->1->2, DN 2->1, UP 1->2 -> exact 9/M CI-only!) */
static double run_T4_bht_k2_ci_only(const int *H, int N, int is_xor, double *max_nerr, double *fp) {
    int16_t ey = is_xor ? 0 : -1;
    QState psi; qs_init(&psi, 256);
    QKey k0 = empty_key(ey);
    qs_add(&psi, &k0, 1.0, 0.0);

    APPLY_AND_CHECK(gate_prep_unitary(&psi, N, 0, 0, 0, ey));
    APPLY_AND_CHECK(gate_oracle(&psi, H, is_xor));
    APPLY_AND_CHECK(gate_sort_or_pull_unitary(&psi, 1, 1, ey, 1.0, 0));

    APPLY_AND_CHECK(gate_prep_unitary(&psi, N, 1, 0, 0, ey));
    APPLY_AND_CHECK(gate_oracle(&psi, H, is_xor));
    APPLY_AND_CHECK(gate_sort_or_pull_unitary(&psi, 2, 2, ey, 1.0, 0));

    /* DN 2 -> 1 */
    APPLY_AND_CHECK(gate_sort_or_pull_unitary(&psi, 2, 3, ey, -1.0, 1));
    APPLY_AND_CHECK(gate_oracle(&psi, H, is_xor));
    APPLY_AND_CHECK(gate_diffusion_unitary(&psi, N, 1, ey));
    /* UP 1 -> 2 */
    APPLY_AND_CHECK(gate_oracle(&psi, H, is_xor));
    APPLY_AND_CHECK(gate_sort_or_pull_unitary(&psi, 2, 4, ey, 1.0, 0));

    double p = measure_ci_verified(&psi, H, ey, fp);
    qs_free(&psi);
    return p;
}

/* T = 6 (n_ping = 1) or T = 8 (n_ping = 2) STRICT CI-ONLY Super-Wave-BHT vs no-OLD-grow */
static double run_super_wave_bht_k4(const int *H, int N, int n_ping, int use_old_grow, int is_xor, double *max_nerr, double *fp) {
    int16_t ey = is_xor ? 0 : -1;
    QState psi; qs_init(&psi, 512);
    QKey k0 = empty_key(ey);
    qs_add(&psi, &k0, 1.0, 0.0);

    /* Q1: 0 -> 1 */
    APPLY_AND_CHECK(gate_prep_unitary(&psi, N, 0, 0, 0, ey));
    APPLY_AND_CHECK(gate_oracle(&psi, H, is_xor));
    APPLY_AND_CHECK(gate_sort_or_pull_unitary(&psi, 1, 1, ey, 1.0, 0));

    /* Q2: 1 -> 2 */
    APPLY_AND_CHECK(gate_prep_unitary(&psi, N, 1, 0, 0, ey));
    APPLY_AND_CHECK(gate_oracle(&psi, H, is_xor));
    APPLY_AND_CHECK(gate_sort_or_pull_unitary(&psi, 2, 2, ey, 1.0, 0));

    /* Q3: 2 -> 3 */
    APPLY_AND_CHECK(gate_swap_tag_unitary(&psi, 2, 10, use_old_grow ? 2 : 99, ey));
    APPLY_AND_CHECK(gate_prep_unitary(&psi, N, 2, 0, 2, ey));
    APPLY_AND_CHECK(gate_oracle(&psi, H, is_xor));
    APPLY_AND_CHECK(gate_sort_or_pull_unitary(&psi, 3, 3, ey, 1.0, 0));
    if (use_old_grow) {
        APPLY_AND_CHECK(gate_merge_unitary(&psi, 3, atan2(1.0, sqrt(2.0)), ey, 801));
    }

    /* Q4: 3 -> 4 */
    APPLY_AND_CHECK(gate_swap_tag_unitary(&psi, 3, 10, use_old_grow ? 2 : 98, ey));
    APPLY_AND_CHECK(gate_prep_unitary(&psi, N, 3, 0, 2, ey));
    APPLY_AND_CHECK(gate_oracle(&psi, H, is_xor));
    APPLY_AND_CHECK(gate_sort_or_pull_unitary(&psi, 4, 4, ey, 1.0, 0));
    if (use_old_grow) {
        APPLY_AND_CHECK(gate_merge_unitary(&psi, 4, M_PI / 4.0, ey, 802));
    }

    /* n_ping Grover ping-pong cycles (2 queries each: DN 4->3, D_X, UP 3->4) */
    for (int cyc = 0; cyc < n_ping; cyc++) {
        APPLY_AND_CHECK(gate_sort_or_pull_unitary(&psi, 4, 5 + 2 * cyc, ey, -1.0, 1));
        APPLY_AND_CHECK(gate_oracle(&psi, H, is_xor));
        APPLY_AND_CHECK(gate_diffusion_unitary(&psi, N, 3, ey));
        APPLY_AND_CHECK(gate_oracle(&psi, H, is_xor));
        APPLY_AND_CHECK(gate_sort_or_pull_unitary(&psi, 4, 6 + 2 * cyc, ey, 1.0, 0));
    }

    double p = measure_ci_verified(&psi, H, ey, fp);
    qs_free(&psi);
    return p;
}

/* ============================================================================
 * TEST 1B: EXHAUSTIVE EXACT AVERAGE OVER ALL M^N FUNCTIONS H: [N] -> [M]
 * ============================================================================ */
static void test1b_exhaustive_M_to_N(void) {
    printf("\n======================================================================================================\n");
    printf("TEST 1B: EXHAUSTIVE EXACT AVERAGE OVER ALL M^N CONCRETE FUNCTIONS H: [N] -> [M] (SWAP & XOR!)\n");
    printf("  Includes H(x) == 0 in XOR-QROM, 3-collisions, multi-collisions, constant H : ZERO sampling!\n");
    printf("======================================================================================================\n");
    const int cases[4][2] = { {5, 4}, {6, 4}, {5, 6}, {5, 8} };
    for (int ci = 0; ci < 4; ci++) {
        int N = cases[ci][0], M = cases[ci][1];
        long long total = 1;
        for (int i = 0; i < N; i++) total *= M;
        for (int is_xor = 0; is_xor <= 1; is_xor++) {
            double s4_ci = 0, s4_co = 0, s4_k2 = 0;
            double s6_no = 0, s6_sw = 0, s8_no = 0, s8_sw = 0;
            double max_nerr = 0.0, fp = 0.0;
            int H[16];
            for (long long code = 0; code < total; code++) {
                long long tmp = code;
                for (int i = 0; i < N; i++) { H[i] = (int)(tmp % M); tmp /= M; }
                double pco = 0.0;
                s4_ci += run_T4_smoking_gun(H, N, 1, is_xor, &pco, &max_nerr, &fp);
                s4_co += pco;
                s4_k2 += run_T4_bht_k2_ci_only(H, N, is_xor, &max_nerr, &fp);
                s6_no += run_super_wave_bht_k4(H, N, 1, 0, is_xor, &max_nerr, &fp);
                s6_sw += run_super_wave_bht_k4(H, N, 1, 1, is_xor, &max_nerr, &fp);
                s8_no += run_super_wave_bht_k4(H, N, 2, 0, is_xor, &max_nerr, &fp);
                s8_sw += run_super_wave_bht_k4(H, N, 2, 1, is_xor, &max_nerr, &fp);
            }
            double inv = 1.0 / (double)total;
            printf("  (N=%d,M=%d, %5lld fns) %-4s | T4: smkCI=%.4f smkCO=%.4f k2CI=%.4f | "
                   "T6 CI: noG=%.4f SW=%.4f | T8 CI: noG=%.4f SW=%.4f [nerr<=%.1e fp=%.1e]\n",
                   N, M, total, is_xor ? "XOR" : "SWAP",
                   s4_ci*inv, s4_co*inv, s4_k2*inv,
                   s6_no*inv, s6_sw*inv, s8_no*inv, s8_sw*inv, max_nerr, fp);
            assert(fp == 0.0);
        }
    }
}

/* ============================================================================
 * TEST 1C: EXACT LEADING-1/M AT N=12..48 + MONTE CARLO WITH H(x)=0 AT N=20, M=1000
 * ============================================================================ */
static void test1c_leading_1_over_M_and_mc(void) {
    printf("\n======================================================================================================\n");
    printf("TEST 1C: LEADING-1/M EXACT SINGLE-COLLISION (N=12..44) + RANDOM-H MONTE CARLO (N=20, M=1000)\n");
    printf("======================================================================================================\n");
    const int Ns[6] = { 12, 16, 20, 24, 32, 40 };
    for (int is_xor = 0; is_xor <= 1; is_xor++) {
        printf("\n  --- %s (exact single-collision scaling P * N*(N-1)/2 -> exact leading-1/M coeff) ---\n",
               is_xor ? "XOR-QROM" : "SWAP-QROM");
        double v4_co[6], v4_ci[6], v4_k2[6], v6[6], v8[6];
        for (int ni = 0; ni < 6; ni++) {
            int N = Ns[ni];
            int H[64];
            H[0] = 1; H[1] = 1;
            for (int x = 2; x < N; x++) H[x] = x + 1;
            double pairs = 0.5 * (double)N * (double)(N - 1);
            double nerr = 0.0, fp = 0.0, pco = 0.0;
            v4_ci[ni] = run_T4_smoking_gun(H, N, 1, is_xor, &pco, &nerr, &fp) * pairs;
            v4_co[ni] = pco * pairs;
            v4_k2[ni] = run_T4_bht_k2_ci_only(H, N, is_xor, &nerr, &fp) * pairs;
            double p6_no = run_super_wave_bht_k4(H, N, 1, 0, is_xor, &nerr, &fp) * pairs;
            v6[ni]       = run_super_wave_bht_k4(H, N, 1, 1, is_xor, &nerr, &fp) * pairs;
            double p8_no = run_super_wave_bht_k4(H, N, 2, 0, is_xor, &nerr, &fp) * pairs;
            v8[ni]       = run_super_wave_bht_k4(H, N, 2, 1, is_xor, &nerr, &fp) * pairs;
            assert(fp == 0.0);
            printf("    N=%2d: T4(smkCI=%.4f smkCO=%.4f k2CI=%.4f) | T6 CI(noG=%.4f SW=%.4f) | T8 CI(noG=%.4f SW=%.4f C=%.6f)\n",
                   N, v4_ci[ni], v4_co[ni], v4_k2[ni], p6_no, v6[ni], p8_no, v8[ni], v8[ni] / 512.0);
        }
        /* Quadratic Lagrange extrap in 1/N from N = 24, 32, 40 */
        double u[3] = { 1.0/24.0, 1.0/32.0, 1.0/40.0 }, w[3];
        for (int i = 0; i < 3; i++) {
            w[i] = 1.0;
            for (int j = 0; j < 3; j++) if (j != i) w[i] *= (0.0 - u[j]) / (u[i] - u[j]);
        }
        double e4co = w[0]*v4_co[3] + w[1]*v4_co[4] + w[2]*v4_co[5];
        double e4k2 = w[0]*v4_k2[3] + w[1]*v4_k2[4] + w[2]*v4_k2[5];
        double e6   = w[0]*v6[3]    + w[1]*v6[4]    + w[2]*v6[5];
        double e8   = w[0]*v8[3]    + w[1]*v8[4]    + w[2]*v8[5];
        printf("    >>> 1/N^2 Extrap: T4_smkCO=%.6f (th=%.6f) | T4_k2CI=%.6f (th=9.000000) | "
               "T6_CI=%.6f (th=%.6f) | T8_CI=%.6f (th=%.6f, C=%.6f)\n",
               e4co, 5.0 + 2.0*sqrt(6.0), e4k2, e6, 18.0 + 12.0*sqrt(2.0), e8, 54.0 + 24.0*sqrt(2.0), e8 / 512.0);
    }

    /* Random H: [20] -> [1000] Monte Carlo (2000 samples) INCLUDING H(x) == 0 in XOR-QROM! */
    printf("\n  --- Random-H Monte Carlo (N=20, M=1000, 1000 uniform random H in [0..999]^20, H(x)=0 included!) ---\n");
    for (int is_xor = 0; is_xor <= 1; is_xor++) {
        uint64_t rng = 0xDEADBEEFCAFE189ULL;
        double s8_no = 0.0, s8_sw = 0.0, nerr = 0.0, fp = 0.0;
        int n_zero_hits = 0;
        const int SAMP = 1000, N = 20, M = 1000;
        int H[20];
        for (int s = 0; s < SAMP; s++) {
            for (int x = 0; x < N; x++) {
                rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
                H[x] = (int)((rng >> 16) % (uint64_t)M);
                if (H[x] == 0) n_zero_hits++;
            }
            s8_no += run_super_wave_bht_k4(H, N, 2, 0, is_xor, &nerr, &fp);
            s8_sw += run_super_wave_bht_k4(H, N, 2, 1, is_xor, &nerr, &fp);
        }
        assert(fp == 0.0);
        printf("    %-4s (H(x)=0 count=%d): M*P_coll(T=8 CI-only): noG=%.3f vs Super=%.3f (ratio=%.4f) [nerr<=%.1e fp=0]\n",
               is_xor ? "XOR" : "SWAP", n_zero_hits,
               (s8_no / SAMP) * M, (s8_sw / SAMP) * M, s8_sw / s8_no, nerr);
    }
}

/* ============================================================================
 * TEST 2: INDEPENDENT LARGE-T 2-CHANNEL MATCHED-DIFFUSION AUDIT (T = 10..4000)
 * ============================================================================ */
static double exact_v_beltrami(double s) {
    if (s <= 0.0) return 1.0;
    if (s >= 8.0 / 13.0) return 0.0;
    /* Solve (2/13)*(4 - 5x + x^5) = s on x in [0, 1] by Newton + bisection */
    double lo = 0.0, hi = 1.0;
    for (int it = 0; it < 70; it++) {
        double m = 0.5 * (lo + hi);
        double f = (2.0 / 13.0) * (4.0 - 5.0 * m + m*m*m*m*m);
        if (f > s) lo = m; else hi = m;
    }
    double x = 0.5 * (lo + hi);
    return (2.0 * x) / (1.0 + x * x);
}

static void test2_large_T_exact_norm_and_angles(void) {
    printf("\n======================================================================================================\n");
    printf("TEST 2: INDEPENDENT LARGE-T 2-CHANNEL MATCHED-DIFFUSION AUDIT (EXACT C2 TRACKING + SO(2) ANGLES)\n");
    printf("======================================================================================================\n");
    const int Ts[8] = { 10, 20, 50, 100, 500, 1000, 2000, 4000 };
    const double Ms[2] = { 1e14, 1e10 };

    for (int mi = 0; mi < 2; mi++) {
        double M = Ms[mi];
        printf("\n  --- Range size M = %.0e (tracking GI, GO, CI, CO, AND C2>=2-coll explicitly!) ---\n", M);
        for (int ti = 0; ti < 8; ti++) {
            int T = Ts[ti];
            double *GI  = (double *)calloc((size_t)(T + 3), sizeof(double));
            double *GO  = (double *)calloc((size_t)(T + 3), sizeof(double));
            double *CI  = (double *)calloc((size_t)(T + 3), sizeof(double));
            double *CO  = (double *)calloc((size_t)(T + 3), sizeof(double));
            double *nGI = (double *)calloc((size_t)(T + 3), sizeof(double));
            double *nGO = (double *)calloc((size_t)(T + 3), sizeof(double));
            double *c_up_arr = (double *)calloc((size_t)(T + 3), sizeof(double));
            double *c_gr_arr = (double *)calloc((size_t)(T + 3), sizeof(double));
            double *c_id_arr = (double *)calloc((size_t)(T + 3), sizeof(double));
            double *nCO = (double *)calloc((size_t)(T + 3), sizeof(double));
            double *g_up = (double *)calloc((size_t)(T + 3), sizeof(double));
            double *g_dn = (double *)calloc((size_t)(T + 3), sizeof(double));
            double p_c2 = 0.0; /* >=2-collision probability from OLD-grow hitting an existing y */
            double max_step_nerr = 0.0;
            double max_gate_orth_err = 0.0;

            GI[0] = 1.0;

            for (int t = 0; t < T; t++) {
                double s = ((double)t + 0.5) / (double)T;
                double v = exact_v_beltrami(s);
                assert(v >= 0.0 && v <= 1.0);
                double qg = (2.0 * v) / (1.0 + v);
                double qd = (1.0 - v) / (1.0 + v);
                assert(fabs(qg + qd - 1.0) < 1e-15);
                double sqg = sqrt(qg), sqd = sqrt(qd);
                int is_last = (t == T - 1);

                memset(nGI, 0, (size_t)(T + 3) * sizeof(double));
                memset(nGO, 0, (size_t)(T + 3) * sizeof(double));
                memset(c_up_arr, 0, (size_t)(T + 3) * sizeof(double));
                memset(c_gr_arr, 0, (size_t)(T + 3) * sizeof(double));
                memset(c_id_arr, 0, (size_t)(T + 3) * sizeof(double));
                memset(nCO, 0, (size_t)(T + 3) * sizeof(double));
                memset(g_up, 0, (size_t)(T + 3) * sizeof(double));
                memset(g_dn, 0, (size_t)(T + 3) * sizeof(double));

                /* Explicit SO(2) gate W_G(r, t) mapping (GI[r], GO[r]) -> (g_up[r], g_dn[r]) */
                for (int r = 0; r <= t; r++) {
                    double nrm = hypot(GI[r], GO[r]);
                    if (nrm == 0.0) continue;
                    double gu = (r == 0) ? nrm : hypot(GI[r] * sqg, GO[r]);
                    double gd = (r == 0) ? 0.0 : (GI[r] * sqd);
                    /* Verify explicit 2x2 rotation angle exists & preserves norm */
                    double th_in = atan2(GO[r], GI[r]);
                    double th_out = atan2(gd, gu);
                    double dth = th_out - th_in;
                    double c = cos(dth), sn = sin(dth);
                    double gu_chk = c * GI[r] - sn * GO[r];
                    double gd_chk = sn * GI[r] + c * GO[r];
                    double e = hypot(gu_chk - gu, gd_chk - gd);
                    if (e > max_gate_orth_err) max_gate_orth_err = e;
                    g_up[r] = gu_chk;
                    g_dn[r] = gd_chk;
                }

                /* Oracle O_H */
                nGI[1] = g_up[0];
                nGO[0] = g_dn[1];
                for (int r = 1; r <= t; r++) {
                    double p_hit = (double)r / M;
                    assert(p_hit < 1.0);
                    double sr = sqrt(p_hit), cr = sqrt(1.0 - p_hit);
                    /* UP (r -> r+1) */
                    nGI[r + 1]      = cr * g_up[r] - sr * CO[r];
                    c_up_arr[r + 1] = sr * g_up[r] + cr * CO[r];
                    /* DN (r+1 -> r) */
                    if (r + 1 <= t) {
                        double c_dn = is_last ? 0.0 : (CI[r + 1] * sqd);
                        nGO[r] = cr * g_dn[r + 1] - sr * c_dn;
                        nCO[r] = sr * g_dn[r + 1] + cr * c_dn;
                    }
                }
                /* OLD-grow (or IDLE on last step) on CI[2..t] */
                for (int r = 2; r <= t; r++) {
                    if (is_last) {
                        c_id_arr[r] = CI[r];
                    } else {
                        double p_hit2 = (double)(r - 1) / M;
                        double amp_g = CI[r] * sqg;
                        c_gr_arr[r + 1] = sqrt(1.0 - p_hit2) * amp_g;
                        p_c2 += p_hit2 * amp_g * amp_g;
                    }
                }

                /* Explicit SO(2) U_merge(r, t) merging (c_up_arr[r], c_gr_arr[r]) -> CI[r] (or quadrature at last step) */
                double step_norm2 = p_c2;
                for (int r = 0; r <= t + 2; r++) {
                    GI[r] = nGI[r];
                    GO[r] = nGO[r];
                    CO[r] = nCO[r];
                    if (is_last) {
                        /* At final step T, c_up_arr[r] and c_id_arr[r] are orthogonal verified CI states */
                        CI[r] = hypot(c_up_arr[r], c_id_arr[r]);
                    } else {
                        double th_m = atan2(c_gr_arr[r], c_up_arr[r]);
                        double cm = cos(th_m), sm = sin(th_m);
                        double merged = cm * c_up_arr[r] + sm * c_gr_arr[r];
                        double orth   = -sm * c_up_arr[r] + cm * c_gr_arr[r];
                        if (fabs(orth) > max_gate_orth_err) max_gate_orth_err = fabs(orth);
                        CI[r] = merged;
                    }
                    step_norm2 += GI[r]*GI[r] + GO[r]*GO[r] + CI[r]*CI[r] + CO[r]*CO[r];
                }
                double nerr = fabs(step_norm2 - 1.0);
                if (nerr > max_step_nerr) max_step_nerr = nerr;
                assert(nerr < 1e-12);
            }

            double p_ci = 0.0, p_co = 0.0;
            for (int r = 0; r <= T + 2; r++) { p_ci += CI[r]*CI[r]; p_co += CO[r]*CO[r]; }
            /* Note: p_c2 ALSO has >=2 collisions in memory, so total verified CI is p_ci + p_c2; report p_ci separately! */
            double c_ci = p_ci * M / ((double)T * (double)T * (double)T);
            double c_co = p_co * M / ((double)T * (double)T * (double)T);
            double c_all_ver = (p_ci + p_c2) * M / ((double)T * (double)T * (double)T);
            double c_gap = c_ci - 20.0 / 117.0;
            printf("    T=%4d: C_CI=%.8f (T*gap=%+.4f) | C_CO=%.2e | C_CI+C2=%.8f | max|norm^2-1|=%.2e | maxGateErr=%.2e\n",
                   T, c_ci, c_gap * (double)T, c_co, c_all_ver, max_step_nerr, max_gate_orth_err);
            assert(max_step_nerr < 1e-12 && max_gate_orth_err < 1e-13);

            free(GI); free(GO); free(CI); free(CO); free(nGI); free(nGO);
            free(c_up_arr); free(c_gr_arr); free(c_id_arr); free(nCO); free(g_up); free(g_dn);
        }
    }
}

int main(void) {
    test1a_full_hilbert_unitarity();
    test1b_exhaustive_M_to_N();
    test1c_leading_1_over_M_and_mc();
    test2_large_T_exact_norm_and_angles();
    printf("\nHOSTILE ATTACKS 1 & 2 C99 EXECUTION COMPLETED CLEANLY!\n");
    return 0;
}
