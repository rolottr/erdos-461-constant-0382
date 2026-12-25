/*
 * verify_461_b.c — Independent Implementation B (ZERO hashing, exact canonical
 * prime-power factorization + lexicographic qsort) verifier for Erdos #461
 * CRT residue certificates.
 *
 * Reads a residue certificate file (lines: p E_p R_p) for a given t, verifies:
 *  1. Complete set of all primes p < t with no duplicates or missing primes.
 *  2. 0 <= R_p < p^{E_p} and (R_p + j) % p^{E_p} != 0 for every 1 <= j <= t
 *     (which guarantees by CRT that v_p(n+j) = v_p(R_p+j) for every CRT solution n).
 *  3. Computes exact prime-power factorization lists {(p, v_p)} for all 1 <= j <= t,
 *     sorts all t exact factorizations lexicographically, and counts distinct values f(n, t).
 *
 * Compile: gcc -O3 -std=gnu11 -Wall -Wextra verify_461_b.c -o verify_461_b
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef struct {
    uint32_t p;
    uint32_t e;
} PE;

typedef struct {
    PE *arr;
    int len;
    int cap;
} Fac;

static void fac_push(Fac *f, uint32_t p, uint32_t e) {
    if (f->len == f->cap) {
        f->cap = f->cap ? f->cap * 2 : 8;
        f->arr = (PE *)realloc(f->arr, (size_t)f->cap * sizeof(PE));
    }
    f->arr[f->len].p = p;
    f->arr[f->len].e = e;
    f->len++;
}

static int cmp_fac(const void *va, const void *vb) {
    const Fac *a = (const Fac *)va;
    const Fac *b = (const Fac *)vb;
    int m = (a->len < b->len) ? a->len : b->len;
    for (int i = 0; i < m; i++) {
        if (a->arr[i].p != b->arr[i].p) return (a->arr[i].p < b->arr[i].p) ? -1 : 1;
        if (a->arr[i].e != b->arr[i].e) return (a->arr[i].e < b->arr[i].e) ? -1 : 1;
    }
    if (a->len != b->len) return (a->len < b->len) ? -1 : 1;
    return 0;
}

static int is_prime_u32(uint32_t n) {
    if (n < 2) return 0;
    if (n % 2 == 0) return n == 2;
    for (uint32_t d = 3; (uint64_t)d * d <= n; d += 2) {
        if (n % d == 0) return 0;
    }
    return 1;
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: %s <t> <cert_file>\n", argv[0]);
        return 2;
    }
    int t = atoi(argv[1]);
    FILE *fp = fopen(argv[2], "r");
    if (!fp) { perror("fopen"); return 2; }

    /* Expected primes < t */
    uint8_t *seen = (uint8_t *)calloc((size_t)t + 1, 1);
    int exp_np = 0;
    for (int x = 2; x < t; x++) if (is_prime_u32((uint32_t)x)) exp_np++;

    Fac *facs = (Fac *)calloc((size_t)t + 1, sizeof(Fac));
    char line[512];
    int got_np = 0;
    uint32_t prev_p = 0;

    while (fgets(line, sizeof(line), fp)) {
        if (line[0] == '#' || line[0] == '\n' || line[0] == '\r') continue;
        unsigned long long pu, eu, ru;
        if (sscanf(line, "%llu %llu %llu", &pu, &eu, &ru) != 3) {
            fprintf(stderr, "FAIL: malformed line: %s", line);
            return 10;
        }
        uint32_t p = (uint32_t)pu, E = (uint32_t)eu;
        uint64_t R = (uint64_t)ru;
        if (p < 2 || (int)p >= t || !is_prime_u32(p) || p <= prev_p || seen[p]) {
            fprintf(stderr, "FAIL: invalid or unsorted prime %u\n", p);
            return 10;
        }
        seen[p] = 1; prev_p = p; got_np++;

        /* Compute M = p^E using 128-bit integer to avoid overflow */
        __uint128_t M = 1;
        for (uint32_t k = 0; k < E; k++) M *= p;
        if ((__uint128_t)R >= M) {
            fprintf(stderr, "FAIL: R >= p^E for p=%u\n", p);
            return 10;
        }

        /* Check (R + j) % M != 0 for all 1 <= j <= t, and record exact v_p(R + j) */
        for (int j = 1; j <= t; j++) {
            __uint128_t x = ((__uint128_t)R + (uint32_t)j) % M;
            if (x == 0) {
                fprintf(stderr, "FAIL: CRT leakage (R + %d) == 0 (mod %u^%u)\n", j, p, E);
                return 10;
            }
            if (x % p == 0) {
                uint32_t v = 0;
                while (x % p == 0) { x /= p; v++; }
                fac_push(&facs[j], p, v);
            }
        }
    }
    fclose(fp);

    if (got_np != exp_np) {
        fprintf(stderr, "FAIL: prime count mismatch got=%d expected=%d\n", got_np, exp_np);
        return 10;
    }

    qsort(facs + 1, (size_t)t, sizeof(Fac), cmp_fac);
    int distinct = (t >= 1) ? 1 : 0;
    for (int j = 2; j <= t; j++) {
        if (cmp_fac(&facs[j - 1], &facs[j]) != 0) distinct++;
    }

    printf("VERIFY_461_B OK t=%d np=%d f=%d ratio=%.8f\n", t, got_np, distinct, (double)distinct / (double)t);

    for (int j = 1; j <= t; j++) free(facs[j].arr);
    free(facs); free(seen);
    return 0;
}
