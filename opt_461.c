/*
 * opt_461.c — High-speed multi-start incremental Simulated Annealing + Greedy
 * Coordinate Descent CRT residue optimizer for Erdos Problem #461.
 *
 * For a window length t, chooses for every prime p < t a residue r_p mod p^{e_p}
 * (where p^{e_p} > t and (r_p + j) % p^{e_p} != 0 for all 1 <= j <= t, or equivalently
 * M_p = p^{e_p+1} with n == r_p + p^{e_p} (mod p^{e_p+1}) whenever r_p + j == p^{e_p},
 * which uniquely fixes v_p(n + j) = v_p(r_p + j) < e_p + 1 for every 1 <= j <= t by CRT).
 *
 * Output certificate format (one line per prime p < t):
 *   p  E_p  R_p
 * where M_p = p^{E_p} satisfies:
 *   0 <= R_p < M_p  and  (R_p + j) % M_p != 0 for every 1 <= j <= t,
 * guaranteeing by Chinese Remainder Theorem that EVERY integer n == R_p (mod p^{E_p})
 * has exact t-smooth parts s_t(n + j) = prod_{p<t} p^{v_p(R_p + j)} identically!
 *
 * Exact reduction: all primes p > t/2 are locked onto the single trash-can index
 * j0 = t/2 + 1 (at most one multiple in [1, t], provably optimal!).
 *
 * Compile: gcc -O3 -march=native -std=gnu11 -Wall -Wextra -fopenmp opt_461.c -lm -o opt_461
 */

#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#ifdef _OPENMP
#include <omp.h>
#endif

typedef struct {
    uint64_t s;
} Rng;

static inline uint64_t xr64(Rng *g) {
    uint64_t x = g->s;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return g->s = x;
}

typedef struct {
    uint32_t p;
    uint32_t pe;   /* smallest p^e > t */
    uint32_t e;
    uint32_t r;    /* working residue in [0, pe) */
} PMod;

typedef struct {
    int t;
    int np;
    int np_opt;
    int ht_sz;
    int ht_mask;
    uint64_t *H1, *H2;
    uint64_t *ht_k1, *ht_k2;
    int *ht_cnt;
    uint8_t *ht_st;
    int cur_distinct;
    PMod *pm;
    uint32_t *best_r;
    int best_f;
} State;

static uint64_t *PH1, *PH2; /* [np * 24] */

static inline int vp_mod(uint32_t r, uint32_t j, uint32_t p, uint32_t pe, int e_max) {
    uint32_t x = r + j;
    if (x >= pe) x -= pe;
    if (x == 0) return e_max;
    int v = 0;
    while (x % p == 0) { x /= p; v++; }
    return v;
}

static void ht_clear(State *st) {
    memset(st->ht_st, 0, (size_t)st->ht_sz);
    st->cur_distinct = 0;
}

static inline void ht_add(State *st, uint64_t k1, uint64_t k2) {
    int mask = st->ht_mask;
    int idx = (int)((k1 ^ (k2 * 0x9e3779b97f4a7c15ULL)) & (uint64_t)mask);
    while (st->ht_st[idx]) {
        if (st->ht_k1[idx] == k1 && st->ht_k2[idx] == k2) {
            st->ht_cnt[idx]++;
            return;
        }
        idx = (idx + 1) & mask;
    }
    st->ht_st[idx] = 1;
    st->ht_k1[idx] = k1;
    st->ht_k2[idx] = k2;
    st->ht_cnt[idx] = 1;
    st->cur_distinct++;
}

static inline void ht_del(State *st, uint64_t k1, uint64_t k2) {
    int mask = st->ht_mask;
    int idx = (int)((k1 ^ (k2 * 0x9e3779b97f4a7c15ULL)) & (uint64_t)mask);
    while (st->ht_st[idx]) {
        if (st->ht_k1[idx] == k1 && st->ht_k2[idx] == k2) {
            if (--st->ht_cnt[idx] > 0) return;
            st->cur_distinct--;
            int hole = idx;
            int cur = (hole + 1) & mask;
            while (st->ht_st[cur]) {
                int home = (int)((st->ht_k1[cur] ^ (st->ht_k2[cur] * 0x9e3779b97f4a7c15ULL)) & (uint64_t)mask);
                if (((cur - home) & mask) >= ((cur - hole) & mask)) {
                    st->ht_k1[hole] = st->ht_k1[cur];
                    st->ht_k2[hole] = st->ht_k2[cur];
                    st->ht_cnt[hole] = st->ht_cnt[cur];
                    hole = cur;
                }
                cur = (cur + 1) & mask;
            }
            st->ht_st[hole] = 0;
            return;
        }
        idx = (idx + 1) & mask;
    }
}

static inline void toggle_prime(State *st, int i, uint32_t r) {
    uint32_t p = st->pm[i].p, pe = st->pm[i].pe;
    int e_max = (int)st->pm[i].e;
    uint32_t first = (p - (r % p)) % p;
    if (first == 0) first = p;
    const uint64_t *h1 = PH1 + (size_t)i * 24U;
    const uint64_t *h2 = PH2 + (size_t)i * 24U;
    for (uint32_t j = first; j <= (uint32_t)st->t; j += p) {
        int v = vp_mod(r, j, p, pe, e_max);
        ht_del(st, st->H1[j], st->H2[j]);
        st->H1[j] ^= h1[v];
        st->H2[j] ^= h2[v];
        ht_add(st, st->H1[j], st->H2[j]);
    }
}

static void state_rebuild(State *st) {
    ht_clear(st);
    for (int j = 1; j <= st->t; j++) ht_add(st, st->H1[j], st->H2[j]);
}

static void run_worker(int t, int np, int np_opt, const PMod *base_pm,
                       uint64_t seed, int sa_iters, int init_mode,
                       int *out_best_f, uint32_t *out_best_r) {
    State st;
    st.t = t; st.np = np; st.np_opt = np_opt;
    int sz = 1; while (sz < t * 8) sz <<= 1;
    st.ht_sz = sz; st.ht_mask = sz - 1;
    st.H1 = (uint64_t *)calloc((size_t)t + 2, 8);
    st.H2 = (uint64_t *)calloc((size_t)t + 2, 8);
    st.ht_k1 = (uint64_t *)calloc((size_t)sz, 8);
    st.ht_k2 = (uint64_t *)calloc((size_t)sz, 8);
    st.ht_cnt = (int *)calloc((size_t)sz, sizeof(int));
    st.ht_st = (uint8_t *)calloc((size_t)sz, 1);
    st.pm = (PMod *)malloc((size_t)np * sizeof(PMod));
    st.best_r = (uint32_t *)malloc((size_t)np * sizeof(uint32_t));
    memcpy(st.pm, base_pm, (size_t)np * sizeof(PMod));

    Rng g = { seed };
    uint32_t j0 = (uint32_t)(t / 2 + 1);
    for (int i = 0; i < np; i++) {
        uint32_t p = st.pm[i].p, pe = st.pm[i].pe;
        if (i >= np_opt) {
            /* Provably optimal lock for p > t/2: hit trash-can j0 with v_p = 1 */
            st.pm[i].r = (p >= j0) ? (p - j0) : (2U * p - j0);
        } else if (init_mode == 0) {
            /* Mirror init around j0 */
            st.pm[i].r = (pe - (j0 % pe)) % pe;
        } else if (init_mode == 1) {
            /* Random mod pe */
            st.pm[i].r = (uint32_t)(xr64(&g) % pe);
        } else {
            /* Multi-center: align p <= 19 to mirror j0, larger primes random */
            if (p <= 19) st.pm[i].r = (pe - (j0 % pe)) % pe;
            else st.pm[i].r = (uint32_t)(xr64(&g) % pe);
        }
    }

    ht_clear(&st);
    for (int j = 1; j <= t; j++) ht_add(&st, 0, 0);
    for (int i = 0; i < np; i++) toggle_prime(&st, i, st.pm[i].r);

    st.best_f = st.cur_distinct;
    for (int i = 0; i < np; i++) st.best_r[i] = st.pm[i].r;

    /* Simulated Annealing with structured prime-power moves */
    double T0 = 2.5, T1 = 0.015;
    double decay = pow(T1 / T0, 1024.0 / (double)sa_iters);
    double temp = T0;

    for (int it = 0; it < sa_iters; it++) {
        if ((it & 1023) == 0 && it > 0) temp *= decay;
        if ((it & 65535) == 0 && it > 0) state_rebuild(&st);

        int i = (int)(xr64(&g) % (uint64_t)np_opt);
        uint32_t p = st.pm[i].p, pe = st.pm[i].pe, old_r = st.pm[i].r, new_r;
        uint32_t mode = (uint32_t)(xr64(&g) & 7);
        if (mode <= 2) {
            /* Change r mod p (keep < p, avoiding unnecessary p^2 hits) */
            new_r = (uint32_t)(xr64(&g) % p);
        } else if (mode <= 4) {
            /* Keep r mod p, change higher power */
            new_r = (old_r % p) + (uint32_t)((xr64(&g) % (pe / p)) * p);
        } else if (mode <= 6) {
            /* Uniform mod pe */
            new_r = (uint32_t)(xr64(&g) % pe);
        } else {
            /* Align high power onto a random index j in [1, t] */
            uint32_t j = 1U + (uint32_t)(xr64(&g) % (uint64_t)t);
            new_r = (pe - (j % pe)) % pe;
        }
        if (new_r == old_r) continue;

        int prev_d = st.cur_distinct;
        toggle_prime(&st, i, old_r);
        toggle_prime(&st, i, new_r);
        int delta = st.cur_distinct - prev_d;
        if (delta <= 0 || ((double)(xr64(&g) & 0xFFFFFF) / 16777216.0) < exp(-(double)delta / temp)) {
            st.pm[i].r = new_r;
            if (st.cur_distinct < st.best_f) {
                st.best_f = st.cur_distinct;
                for (int q = 0; q < np; q++) st.best_r[q] = st.pm[q].r;
            }
        } else {
            toggle_prime(&st, i, new_r);
            toggle_prime(&st, i, old_r);
        }
    }

    /* Polish from best_r with exact greedy coordinate descent on r mod p */
    ht_clear(&st);
    for (int j = 1; j <= t; j++) { st.H1[j] = 0; st.H2[j] = 0; ht_add(&st, 0, 0); }
    for (int i = 0; i < np; i++) { st.pm[i].r = st.best_r[i]; toggle_prime(&st, i, st.pm[i].r); }

    for (int pass = 0; pass < 3; pass++) {
        int imp = 0;
        for (int i = 0; i < np_opt; i++) {
            uint32_t p = st.pm[i].p, pe = st.pm[i].pe, cur_r = st.pm[i].r;
            uint32_t br = cur_r;
            int bd = st.cur_distinct;
            toggle_prime(&st, i, cur_r);
            /* Try all shifts r mod p */
            uint32_t lim = (p <= 4000U) ? p : 0U;
            for (uint32_t c = 0; c < lim; c++) {
                toggle_prime(&st, i, c);
                if (st.cur_distinct < bd) { bd = st.cur_distinct; br = c; imp = 1; }
                toggle_prime(&st, i, c);
            }
            /* Also try p^2 alignments for best base residue */
            uint32_t base_r = br % p;
            uint32_t qmax = pe / p;
            if (qmax > 256U) qmax = 256U;
            for (uint32_t q = 0; q < qmax; q++) {
                uint32_t cand = base_r + q * p;
                toggle_prime(&st, i, cand);
                if (st.cur_distinct < bd) { bd = st.cur_distinct; br = cand; imp = 1; }
                toggle_prime(&st, i, cand);
            }
            st.pm[i].r = br;
            toggle_prime(&st, i, br);
            if (st.cur_distinct < st.best_f) {
                st.best_f = st.cur_distinct;
                for (int q = 0; q < np; q++) st.best_r[q] = st.pm[q].r;
            }
        }
        state_rebuild(&st);
        if (!imp) break;
    }

    *out_best_f = st.best_f;
    memcpy(out_best_r, st.best_r, (size_t)np * sizeof(uint32_t));
    free(st.H1); free(st.H2); free(st.ht_k1); free(st.ht_k2);
    free(st.ht_cnt); free(st.ht_st); free(st.pm); free(st.best_r);
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "Usage: %s <t> <sa_iters> <n_restarts> [out_cert.txt]\n", argv[0]);
        return 1;
    }
    int t = atoi(argv[1]);
    int sa_iters = atoi(argv[2]);
    int n_restarts = atoi(argv[3]);
    const char *out_path = (argc >= 5) ? argv[4] : NULL;

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    uint8_t *comp = (uint8_t *)calloc((size_t)t + 1, 1);
    for (int i = 2; i * i < t; i++) if (!comp[i]) for (int j = i * i; j < t; j += i) comp[j] = 1;
    int np = 0, np_opt = 0;
    for (int i = 2; i < t; i++) if (!comp[i]) { np++; if (i <= t / 2) np_opt++; }
    PMod *base_pm = (PMod *)malloc((size_t)np * sizeof(PMod));
    int k = 0;
    for (int i = 2; i < t; i++) {
        if (comp[i]) continue;
        uint32_t p = (uint32_t)i, pe = p, e = 1;
        while ((uint64_t)pe <= (uint64_t)t) { pe *= p; e++; }
        base_pm[k].p = p; base_pm[k].pe = pe; base_pm[k].e = e; base_pm[k].r = 0;
        k++;
    }
    free(comp);

    PH1 = (uint64_t *)malloc((size_t)np * 24U * sizeof(uint64_t));
    PH2 = (uint64_t *)malloc((size_t)np * 24U * sizeof(uint64_t));
    Rng g0 = { 0x517cc1b727220a95ULL };
    for (size_t i = 0; i < (size_t)np * 24U; i++) { PH1[i] = xr64(&g0); PH2[i] = xr64(&g0); }

    int *rf = (int *)malloc((size_t)n_restarts * sizeof(int));
    uint32_t **rr = (uint32_t **)malloc((size_t)n_restarts * sizeof(uint32_t *));
    for (int r = 0; r < n_restarts; r++) rr[r] = (uint32_t *)malloc((size_t)np * sizeof(uint32_t));

    #pragma omp parallel for schedule(dynamic, 1)
    for (int r = 0; r < n_restarts; r++) {
        uint64_t seed = 0x100000001b3ULL * (uint64_t)(r + 1) ^ ((uint64_t)t * 0x9e3779b97f4a7c15ULL);
        run_worker(t, np, np_opt, base_pm, seed, sa_iters, r % 3, &rf[r], rr[r]);
    }

    int best_idx = 0;
    for (int r = 0; r < n_restarts; r++) {
        fprintf(stderr, "  restart %d (mode=%d): f=%d (%.6f)\n", r, r % 3, rf[r], (double)rf[r] / (double)t);
        if (rf[r] < rf[best_idx]) best_idx = r;
    }
    int best_f = rf[best_idx];
    uint32_t *best_r = rr[best_idx];

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt = (t1.tv_sec - t0.tv_sec) + (t1.tv_nsec - t0.tv_nsec) * 1e-9;

    fprintf(stderr, "[461] t=%d (np=%d, opt=%d) best_f=%d ratio=%.6f elapsed=%.2fs\n",
            t, np, np_opt, best_f, (double)best_f / (double)t, dt);

    if (out_path) {
        FILE *fp = fopen(out_path, "w");
        if (!fp) { perror("fopen"); return 1; }
        fprintf(fp, "# Erdos #461 CRT residue certificate: t=%d f=%d ratio=%.8f\n",
                t, best_f, (double)best_f / (double)t);
        fprintf(fp, "# columns: p  E_p  R_p  (n == R_p mod p^{E_p}; guaranteed (R_p+j) mod p^{E_p} != 0 for all 1<=j<=t)\n");
        for (int i = 0; i < np; i++) {
            uint32_t p = base_pm[i].p, pe = base_pm[i].pe, e = base_pm[i].e, r = best_r[i];
            /* Check if any j in [1, t] hits r + j == pe (or 0 mod pe).
               If YES, lift modulus to p^{e+1} with R_p = r + pe so v_p(R_p + j) = e < e+1!
               If NO, E_p = e and R_p = r already satisfies (R_p + j) % p^{E_p} != 0 for all 1<=j<=t! */
            int hits_zero = 0;
            for (uint32_t j = 1; j <= (uint32_t)t; j++) {
                if ((r + j) % pe == 0U) { hits_zero = 1; break; }
            }
            uint32_t E_out = hits_zero ? (e + 1U) : e;
            uint64_t R_out = (uint64_t)r; /* since 0 <= r < pe and 1 <= j <= t < pe, r+j < 2*pe <= p*pe */
            fprintf(fp, "%u %u %llu\n", p, E_out, (unsigned long long)R_out);
        }
        fclose(fp);
    }

    for (int r = 0; r < n_restarts; r++) free(rr[r]);
    free(rr); free(rf); free(PH1); free(PH2); free(base_pm);
    return 0;
}
