#!/usr/bin/env python3
"""Independent pure-Python exact verifier for Erdős #461 finite witnesses.

Uses exact integer and rational (fractions.Fraction) arithmetic only for all pass/fail
decisions, with human-readable floats printed alongside exact rationals.

Usage:
  python3 verify.py                      # full verification (stdout hash-bound by packet_gate)
  python3 verify.py --write-constants constants.json
  python3 verify.py --self-test          # direction-aware planted violation (exit 10) + control (exit 0)
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import math
import sys
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

PACKET_DIR = Path(__file__).resolve().parent
WITNESS_DIR = PACKET_DIR / "witnesses"
VIOLATION_EXIT = 10


def fail_violation(code: str, detail: str) -> None:
    print(f"VIOLATION: {code}: {detail}")
    raise SystemExit(VIOLATION_EXIT)


def require_cond(ok: bool, code: str, detail: str) -> None:
    if not ok:
        fail_violation(code, detail)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def sieve_spf(limit: int) -> List[int]:
    spf = [0] * (limit + 1)
    for i in range(2, limit + 1):
        if spf[i] == 0:
            spf[i] = i
            ii = i * i
            if ii <= limit:
                for j in range(ii, limit + 1, i):
                    if spf[j] == 0:
                        spf[j] = i
    return spf


def primes_below(t: int) -> List[int]:
    spf = sieve_spf(t)
    return [i for i in range(2, t) if spf[i] == i]


def prime_power_gt(p: int, t: int) -> Tuple[int, int]:
    e = 0
    pe = 1
    while pe <= t:
        pe *= p
        e += 1
    return e, pe


def load_full_witness(path: Path, t: int) -> List[Tuple[int, int, int]]:
    primes = primes_below(t)
    rows: List[Tuple[int, int, int]] = []
    with path.open("r", encoding="utf-8") as fh:
        for line in fh:
            s = line.strip()
            if not s or s.startswith("#"):
                continue
            parts = s.split()
            require_cond(len(parts) == 3, "WITNESS_FORMAT", f"{path.name}: expected 3 cols, got {len(parts)}")
            p, pe, r = int(parts[0]), int(parts[1]), int(parts[2])
            rows.append((p, pe, r))
    require_cond(len(rows) == len(primes), "WITNESS_PRIME_COUNT", f"{path.name}: {len(rows)} != {len(primes)}")
    for (p, pe, r), expected_p in zip(rows, primes):
        _, expected_pe = prime_power_gt(expected_p, t)
        require_cond(p == expected_p, "WITNESS_PRIME_ORDER", f"{path.name}: {p} != {expected_p}")
        require_cond(pe == expected_pe, "WITNESS_MODULUS", f"{path.name}: p={p}, {pe} != {expected_pe}")
        require_cond(0 <= r < pe, "WITNESS_RESIDUE_RANGE", f"{path.name}: p={p}, r={r} not in [0,{pe})")
    return rows


def load_R_witness(path: Path, t: int) -> List[Tuple[int, int]]:
    primes = primes_below(t)
    rows: List[Tuple[int, int]] = []
    with path.open("r", encoding="utf-8") as fh:
        for line in fh:
            s = line.strip()
            if not s or s.startswith("#"):
                continue
            parts = s.split()
            require_cond(len(parts) == 2, "R_WITNESS_FORMAT", f"{path.name}: expected 2 cols")
            p, a = int(parts[0]), int(parts[1])
            rows.append((p, a))
    require_cond(len(rows) == len(primes), "R_WITNESS_COUNT", f"{path.name}: {len(rows)} != {len(primes)}")
    for (p, a), expected_p in zip(rows, primes):
        require_cond(p == expected_p, "R_WITNESS_PRIME", f"{path.name}: {p} != {expected_p}")
        require_cond(0 <= a < p, "R_WITNESS_RANGE", f"{path.name}: p={p}, a={a}")
    return rows


def reconstruct_concrete_n(rows: Sequence[Tuple[int, int, int]]) -> Tuple[int, int]:
    """Reconstruct exact concrete integer n >= 1 via CRT so that
    n == -r_p + p^{e_p} (mod p^{e_p + 1}), giving v_p(n + k) = e_p iff k == r_p
    and v_p(n + k) = v_p(|k - r_p|) otherwise, with zero approximations."""
    n_cur = 0
    mod_cur = 1
    for p, pe, r in rows:
        m = pe * p
        target = (-r + pe) % m
        inv = pow(mod_cur, -1, m)
        step = ((target - n_cur) % m) * inv % m
        n_cur += mod_cur * step
        mod_cur *= m
    if n_cur == 0:
        n_cur = mod_cur
    return n_cur, mod_cur


def smooth_component_exact(t: int, m: int, primes: Sequence[int]) -> int:
    """Exact implementation of Erdos461.smoothComponent t m = prod_{p < t} p^{v_p(m)}."""
    prod = 1
    rem = m
    for p in primes:
        while rem % p == 0:
            rem //= p
            prod *= p
    return prod


def verify_concrete_crt(
    t: int,
    rows: Sequence[Tuple[int, int, int]],
    expected_f: int,
    expected_p4: int,
    expected_p10: int,
    max_p4_allowed: int,
) -> Dict[str, object]:
    """Reconstruct actual concrete integer n in N and evaluate smoothComponent(t, n+k) directly."""
    primes = primes_below(t)
    n_val, modulus = reconstruct_concrete_n(rows)
    require_cond(n_val > 0, "CONCRETE_N_POS", f"n={n_val} must be > 0")
    # Verify CRT congruences directly on concrete integer n
    for p, pe, r in rows:
        require_cond((n_val + r) % (pe * p) == pe, "CONCRETE_CRT_CONG", f"p={p} congruence mismatch")

    vals: List[int] = []
    for k in range(1, t + 1):
        vals.append(smooth_component_exact(t, n_val + k, primes))

    f_val = len(set(vals))
    gt_t = sum(1 for v in vals if v > t)
    p4 = sum(1 for v in vals if v * 4 > t)
    p10 = sum(1 for v in vals if v * 10 > t)
    p20 = sum(1 for v in vals if v * 20 > t)
    p100 = sum(1 for v in vals if v * 100 > t)

    require_cond(f_val == expected_f, "CONCRETE_F_EXACT", f"t={t}: f={f_val} != {expected_f}")
    require_cond(p4 == expected_p4, "CONCRETE_P4_EXACT", f"t={t}: p4={p4} != {expected_p4}")
    require_cond(p10 == expected_p10, "CONCRETE_P10_EXACT", f"t={t}: p10={p10} != {expected_p10}")
    require_cond(p4 <= max_p4_allowed, "CONCRETE_P4_BOUND", f"t={t}: p4={p4} > allowed {max_p4_allowed}")

    return {
        "t": t,
        "n_digits": len(str(n_val)),
        "mod_digits": len(str(modulus)),
        "f_val": f_val,
        "f_frac": Fraction(f_val, t),
        "gt_t": gt_t,
        "p4": p4,
        "p4_frac": Fraction(p4, t),
        "p10": p10,
        "p10_frac": Fraction(p10, t),
        "p20": p20,
        "p100": p100,
    }


def eval_capped_s_from_rows(t: int, rows: Sequence[Tuple[int, int, int]]) -> List[int]:
    """Exact capped smoothComponent min(s_t(n+k), t+1) for k=1..t."""
    cap = t + 1
    cap_s = [1] * (t + 1)
    for p, pe, r in rows:
        q = p
        while q <= pe:
            start = r % q
            if start == 0:
                start = q
            for k in range(start, t + 1, q):
                v = cap_s[k]
                if v < cap:
                    nv = v * p
                    cap_s[k] = cap if nv >= cap else nv
            q *= p
    return cap_s


def verify_witness_tuple(
    name: str,
    t: int,
    rows: Sequence[Tuple[int, int, int]],
    expected_f: int,
    expected_gt_t: int,
    expected_p4: int,
    expected_p10: int,
    max_p4_allowed: int,
) -> Dict[str, object]:
    cap_s = eval_capped_s_from_rows(t, rows)
    seen_lt_t = set()
    sing_ge_t = 0
    gt_t = 0
    p4 = 0
    p10 = 0
    p20 = 0
    p100 = 0
    for k in range(1, t + 1):
        s = cap_s[k]
        if s >= t:
            sing_ge_t += 1
        else:
            seen_lt_t.add(s)
        if s > t:
            gt_t += 1
        if s * 4 > t:
            p4 += 1
        if s * 10 > t:
            p10 += 1
        if s * 20 > t:
            p20 += 1
        if s * 100 > t:
            p100 += 1
    f_val = sing_ge_t + len(seen_lt_t)
    require_cond(f_val == expected_f, f"{name}_F_EXACT", f"f={f_val} != {expected_f}")
    require_cond(gt_t == expected_gt_t, f"{name}_H_EXACT", f"gt_t={gt_t} != {expected_gt_t}")
    require_cond(p4 == expected_p4, f"{name}_P4_EXACT", f"p4={p4} != {expected_p4}")
    require_cond(p10 == expected_p10, f"{name}_P10_EXACT", f"p10={p10} != {expected_p10}")
    require_cond(p4 <= max_p4_allowed, f"{name}_P4_BOUND", f"p4={p4} > allowed {max_p4_allowed}")
    return {
        "t": t,
        "f_val": f_val,
        "f_frac": Fraction(f_val, t),
        "gt_t": gt_t,
        "gt_t_frac": Fraction(gt_t, t),
        "p4": p4,
        "p4_frac": Fraction(p4, t),
        "p10": p10,
        "p10_frac": Fraction(p10, t),
        "p20": p20,
        "p100": p100,
    }


def verify_R_witness(
    name: str,
    t: int,
    rows: Sequence[Tuple[int, int]],
    expected_R: int,
    expected_rad_ge_t: int,
    expected_rad_gt_t4: int,
    max_R_allowed: int,
) -> Dict[str, object]:
    cap = t + 1
    cap_rad = [1] * (t + 1)
    for p, a in rows:
        start = a % p
        if start == 0:
            start = p
        for k in range(start, t + 1, p):
            v = cap_rad[k]
            if v < cap:
                nv = v * p
                cap_rad[k] = cap if nv >= cap else nv
    sing = 0
    seen_lt_t = set()
    gt_t4 = 0
    gt_t10 = 0
    for k in range(1, t + 1):
        r = cap_rad[k]
        if r >= t:
            sing += 1
        else:
            seen_lt_t.add(r)
        if r * 4 > t:
            gt_t4 += 1
        if r * 10 > t:
            gt_t10 += 1
    R_val = sing + len(seen_lt_t)
    require_cond(R_val == expected_R, f"{name}_R_EXACT", f"R={R_val} != {expected_R}")
    require_cond(sing == expected_rad_ge_t, f"{name}_RAD_GE_T", f"sing={sing} != {expected_rad_ge_t}")
    require_cond(gt_t4 == expected_rad_gt_t4, f"{name}_RAD_GT_T4", f"gt_t4={gt_t4} != {expected_rad_gt_t4}")
    require_cond(R_val <= max_R_allowed, f"{name}_R_BOUND", f"R={R_val} > allowed {max_R_allowed}")
    return {
        "t": t,
        "R_val": R_val,
        "R_frac": Fraction(R_val, t),
        "rad_ge_t": sing,
        "rad_gt_t4": gt_t4,
        "rad_gt_t10": gt_t10,
    }


def verify_dz_and_cascade(
    name: str,
    t: int,
    z: int,
    rows: Sequence[Tuple[int, int, int]],
    force_light_overlap_check: bool = True,
    inject_bad_light_deg: int = 0,
) -> Dict[str, object]:
    """Verify exact D_z(T) light disjointness (0 overlaps), C4-free property (lcm(d1,d2)>T),
    and Band-2 cascade theorem (every surviving Band-2 hit has r_z(n+k) == d exactly)."""
    spf = sieve_spf(t)
    r_map = {p: r for p, _, r in rows}
    cap_s = eval_capped_s_from_rows(t, rows)
    is_H = [False] * (t + 1)
    for k in range(1, t + 1):
        if cap_s[k] > t:
            is_H[k] = True

    # Exact capped z-rough part r_z(n+k)
    cap = t + 1
    cap_rz = [1] * (t + 1)
    for p, pe, r in rows:
        if p <= z:
            continue
        q = p
        while q <= pe:
            start = r % q
            if start == 0:
                start = q
            for k in range(start, t + 1, q):
                v = cap_rz[k]
                if v < cap:
                    nv = v * p
                    cap_rz[k] = cap if nv >= cap else nv
            q *= p

    def div_res(d: int) -> int:
        rd = 0
        md = 1
        x = d
        while x > 1:
            p = spf[x]
            pa = 1
            while x % p == 0:
                x //= p
                pa *= p
            rp = r_map[p] % pa
            if md == 1:
                rd, md = rp, pa
            else:
                inv = pow(md, -1, pa)
                step = ((rp - rd) % pa) * inv % pa
                rd += md * step
                md *= pa
        return rd

    lo1 = max(2, (t + z - 1) // z)
    deg1 = [0] * (t + 1)
    in_HL1 = list(is_H)
    d1_list = [d for d in range(lo1, t) if spf[d] > z]

    for d in d1_list:
        rd = div_res(d)
        start = rd % d
        if start == 0:
            start = d
        for k in range(start, t + 1, d):
            deg1[k] += 1
            if not is_H[k]:
                in_HL1[k] = True

    if inject_bad_light_deg > 0:
        # Planted violation injection for --self-test
        for k in range(1, t + 1):
            if not is_H[k]:
                deg1[k] = inject_bad_light_deg
                break

    light_overlaps = 0
    I1_L = 0
    I1_H = 0
    U1_H = 0
    for k in range(1, t + 1):
        g = deg1[k]
        if g == 0:
            continue
        if is_H[k]:
            I1_H += g
            U1_H += 1
        else:
            I1_L += g
            if g > 1:
                light_overlaps += 1

    if force_light_overlap_check:
        require_cond(light_overlaps == 0, f"{name}_LIGHT_OVERLAP", f"found {light_overlaps} light overlaps in D_{z}({t})")

    # Verify Band-2 cascade: d in (t/z^2, lo1) with P^-(d) > z
    lo2 = max(2, (t // (z * z)) + 1)
    d2_list = [d for d in range(lo2, lo1) if spf[d] > z]
    I2_tot = 0
    I2_surv = 0
    rows_any = 0
    cascade_mismatches = 0
    for d in d2_list:
        rd = div_res(d)
        start = rd % d
        if start == 0:
            start = d
        rs = 0
        for k in range(start, t + 1, d):
            I2_tot += 1
            if not in_HL1[k]:
                rs += 1
                I2_surv += 1
                if cap_rz[k] != d:
                    cascade_mismatches += 1
        if rs > 0:
            rows_any += 1

    require_cond(cascade_mismatches == 0, f"{name}_CASCADE_EXACT", f"{cascade_mismatches} Band-2 mismatches")

    for i, di in enumerate(d1_list):
        for dj in d1_list[i+1:]:
            if math.lcm(di, dj) <= t:
                fail_violation(f"{name}_C4_FREE_LCM", f"lcm({di},{dj}) <= {t}")

    H_cnt = sum(1 for k in range(1, t + 1) if is_H[k])
    return {
        "t": t,
        "z": z,
        "D1_size": len(d1_list),
        "H_cnt": H_cnt,
        "I1_L": I1_L,
        "I1_H": I1_H,
        "U1_H": U1_H,
        "H_plus_IL_frac": Fraction(H_cnt + I1_L, t),
        "IH_over_UH_frac": Fraction(I1_H, U1_H) if U1_H > 0 else Fraction(0, 1),
        "D2_size": len(d2_list),
        "I2_tot": I2_tot,
        "I2_surv": I2_surv,
        "B2_surv_frac": Fraction(I2_surv, I2_tot) if I2_tot > 0 else Fraction(0, 1),
        "B2_rows_any": rows_any,
    }


def verify_base_cent_exact(t: int) -> Dict[str, object]:
    """Exact verification of BASE_CENT (r_p = floor(t/2)) closed-form identities:
    P(1/2) = 1/t, f(n, t) = floor(t/2) + 1, R(n, t) = #{sqfree d <= floor(t/2)} + 1."""
    primes = primes_below(t)
    mid = t // 2
    rows = [(p, prime_power_gt(p, t)[1], mid % prime_power_gt(p, t)[1]) for p in primes]
    cap_s = eval_capped_s_from_rows(t, rows)

    p_half = sum(1 for k in range(1, t + 1) if cap_s[k] * 2 > t)
    seen = set()
    sing = 0
    for k in range(1, t + 1):
        if cap_s[k] >= t:
            sing += 1
        else:
            seen.add(cap_s[k])
    f_val = sing + len(seen)

    # Exact squarefree count <= mid
    spf = sieve_spf(mid)
    sqfree_cnt = 0
    for d in range(1, mid + 1):
        x = d
        ok = True
        while x > 1:
            p = spf[x]
            x //= p
            if x % p == 0:
                ok = False
                break
        if ok:
            sqfree_cnt += 1

    # Exact R(n, t) for BASE_CENT
    r_rows = [(p, mid % p) for p in primes]
    cap_rad = [1] * (t + 1)
    cap = t + 1
    for p, a in r_rows:
        start = a % p
        if start == 0:
            start = p
        for k in range(start, t + 1, p):
            v = cap_rad[k]
            if v < cap:
                nv = v * p
                cap_rad[k] = cap if nv >= cap else nv
    r_sing = sum(1 for k in range(1, t + 1) if cap_rad[k] >= t)
    r_dist = len({cap_rad[k] for k in range(1, t + 1) if cap_rad[k] < t})
    R_val = r_sing + r_dist

    require_cond(p_half == 1, "BASE_CENT_PHALF", f"t={t}: P(1/2) count={p_half} != 1")
    require_cond(f_val == mid + 1, "BASE_CENT_F", f"t={t}: f={f_val} != {mid + 1}")
    require_cond(R_val == sqfree_cnt + 1, "BASE_CENT_R", f"t={t}: R={R_val} != {sqfree_cnt + 1}")
    return {
        "t": t,
        "p_half": p_half,
        "f_val": f_val,
        "R_val": R_val,
        "R_frac": Fraction(R_val, t),
    }


def verify_large_sieve_exact(t: int, B: Sequence[int], rhs_scale: Fraction = Fraction(1, 1)) -> Dict[str, object]:
    """Verify Montgomery's arithmetic Large Sieve inequality in exact Fraction arithmetic:
    sum_{p <= Q} p * sum_{a=0}^{p-1} (N(B; p, a) - |B|/p)^2 <= rhs_scale * (t - 1 + Q^2) * |B|
    for Q = floor(sqrt(t))."""
    Q = math.isqrt(t)
    primes = [p for p in primes_below(Q + 1)]
    B_set = sorted(set(B))
    b_sz = len(B_set)
    require_cond(b_sz > 0 and all(1 <= k <= t for k in B_set), "LS_B_VALID", "invalid set B")

    lhs = Fraction(0, 1)
    for p in primes:
        counts = [0] * p
        for k in B_set:
            counts[k % p] += 1
        # p * sum_a (c_a - |B|/p)^2 = p * sum_a c_a^2 - |B|^2 (EXACT INTEGER!)
        term = p * sum(c * c for c in counts) - b_sz * b_sz
        lhs += Fraction(term, 1)

    rhs = rhs_scale * Fraction((t - 1 + Q * Q) * b_sz, 1)
    require_cond(lhs <= rhs, "LARGE_SIEVE_BOUND", f"t={t}, Q={Q}: LHS={float(lhs):.4f} > RHS={float(rhs):.4f}")
    return {
        "t": t,
        "Q": Q,
        "B_size": b_sz,
        "lhs": int(lhs),
        "rhs": rhs,
        "ratio": Fraction(int(lhs), (t - 1 + Q * Q) * b_sz),
    }


def run_all_checks(write_constants_path: str | None = None) -> Dict[str, object]:
    # 1. Exact BASE_CENT closed-form checks
    bc500 = verify_base_cent_exact(500)
    bc2000 = verify_base_cent_exact(2000)

    # 2. Concrete integer CRT reconstruction & direct trial-division verification at t=500
    w500_path = WITNESS_DIR / "w1b_t500_eps_1_4.txt"
    w500_rows = load_full_witness(w500_path, 500)
    c500 = verify_concrete_crt(500, w500_rows, expected_f=248, expected_p4=134, expected_p10=230, max_p4_allowed=134)

    # 3. Exact pure-Python independent replay of t=2000 and t=16000 witnesses
    w2k_path = WITNESS_DIR / "w1b_t2000_eps_1_4.txt"
    w2k_rows = load_full_witness(w2k_path, 2000)
    v2k = verify_witness_tuple("W1B_2K_P4", 2000, w2k_rows, expected_f=958, expected_gt_t=470, expected_p4=565, expected_p10=829, max_p4_allowed=565)

    s16_4_path = WITNESS_DIR / "sig_t16000_e4.txt"
    s16_4_rows = load_full_witness(s16_4_path, 16000)
    v16_4 = verify_witness_tuple("SIG_16K_P4", 16000, s16_4_rows, expected_f=6842, expected_gt_t=3625, expected_p4=4423, expected_p10=5631, max_p4_allowed=4423)

    s16_10_path = WITNESS_DIR / "sig_t16000_e10.txt"
    s16_10_rows = load_full_witness(s16_10_path, 16000)
    v16_10 = verify_witness_tuple("SIG_16K_P10", 16000, s16_10_rows, expected_f=6642, expected_gt_t=4003, expected_p4=4664, expected_p10=5351, max_p4_allowed=4664)

    # 4. Exact squarefree prime-set count R(n, t) witnesses at t=500 and t=16000
    r500_path = WITNESS_DIR / "R_min_t500.txt"
    r500_rows = load_R_witness(r500_path, 500)
    vr500 = verify_R_witness("R_MIN_500", 500, r500_rows, expected_R=163, expected_rad_ge_t=98, expected_rad_gt_t4=118, max_R_allowed=163)

    r16_path = WITNESS_DIR / "R_min_t16000.txt"
    r16_rows = load_R_witness(r16_path, 16000)
    vr16 = verify_R_witness("R_MIN_16K", 16000, r16_rows, expected_R=5242, expected_rad_ge_t=3345, expected_rad_gt_t4=3957, max_R_allowed=5242)

    # 5. Exact D_z(T) light disjointness, C4-freeness, and Band-2 cascade theorem at t=2000 and t=16000
    dz2k = verify_dz_and_cascade("DZ_2K_z10", 2000, 10, w2k_rows)
    dz16_10 = verify_dz_and_cascade("DZ_16K_P4_z10", 16000, 10, s16_4_rows)
    dz16_30 = verify_dz_and_cascade("DZ_16K_P10_z30", 16000, 30, s16_10_rows)

    # 6. Exact Large Sieve inequality on heavy sets B = {k : s_t(n+k) > t} at t=500 and t=2000
    cap500 = eval_capped_s_from_rows(500, w500_rows)
    B500 = [k for k in range(1, 501) if cap500[k] > 500]
    ls500 = verify_large_sieve_exact(500, B500)

    cap2k = eval_capped_s_from_rows(2000, w2k_rows)
    B2k = [k for k in range(1, 2001) if cap2k[k] > 2000]
    ls2k = verify_large_sieve_exact(2000, B2k)

    # Emit human-readable summary with exact rationals + floats
    print("====================================================================")
    print("ERDŐS #461 — EXACT GATE-0 INDEPENDENT REPLAY")
    print("====================================================================")
    print(f"[BASE_CENT t=500]  P(1/2)={bc500['p_half']}/500 ({1/500:.5f}) f={bc500['f_val']}/500 ({bc500['f_val']/500:.5f}) R={bc500['R_val']}/500 ({float(bc500['R_frac']):.5f})")
    print(f"[BASE_CENT t=2000] P(1/2)={bc2000['p_half']}/2000 ({1/2000:.5f}) f={bc2000['f_val']}/2000 ({bc2000['f_val']/2000:.5f}) R={bc2000['R_val']}/2000 ({float(bc2000['R_frac']):.5f})")
    print(f"[CONCRETE CRT t=500] n_digits={c500['n_digits']} f={c500['f_val']}/500 ({float(c500['f_frac']):.5f}) P(1/4)={c500['p4']}/500 ({float(c500['p4_frac']):.5f}) P(1/10)={c500['p10']}/500 ({float(c500['p10_frac']):.5f})")
    print(f"[REPLAY t=2000 P(1/4)]  f={v2k['f_val']}/2000 ({float(v2k['f_frac']):.5f}) |H|={v2k['gt_t']}/2000 ({float(v2k['gt_t_frac']):.5f}) P(1/4)={v2k['p4']}/2000 ({float(v2k['p4_frac']):.5f}) P(1/10)={v2k['p10']}/2000 ({float(v2k['p10_frac']):.5f})")
    print(f"[REPLAY t=16000 SIG P(1/4)]  f={v16_4['f_val']}/16000 ({float(v16_4['f_frac']):.5f}) |H|={v16_4['gt_t']}/16000 ({float(v16_4['gt_t_frac']):.5f}) P(1/4)={v16_4['p4']}/16000 ({float(v16_4['p4_frac']):.5f}) P(1/10)={v16_4['p10']}/16000 ({float(v16_4['p10_frac']):.5f})")
    print(f"[REPLAY t=16000 SIG P(1/10)] f={v16_10['f_val']}/16000 ({float(v16_10['f_frac']):.5f}) |H|={v16_10['gt_t']}/16000 ({float(v16_10['gt_t_frac']):.5f}) P(1/4)={v16_10['p4']}/16000 ({float(v16_10['p4_frac']):.5f}) P(1/10)={v16_10['p10']}/16000 ({float(v16_10['p10_frac']):.5f})")
    print(f"[REPLAY R_min t=500]   R={vr500['R_val']}/500 ({float(vr500['R_frac']):.5f}) rad>=t={vr500['rad_ge_t']} rad>t/4={vr500['rad_gt_t4']}")
    print(f"[REPLAY R_min t=16000] R={vr16['R_val']}/16000 ({float(vr16['R_frac']):.5f}) rad>=t={vr16['rad_ge_t']} rad>t/4={vr16['rad_gt_t4']}")
    print(f"[DZ+CASCADE t=2000 z=10]   light_overlaps=0 cascade_mismatches=0 |H+IL|/T={dz2k['H_plus_IL_frac']} ({float(dz2k['H_plus_IL_frac']):.4f}) IH/UH={float(dz2k['IH_over_UH_frac']):.2f} B2_surv={float(dz2k['B2_surv_frac']):.4f}")
    print(f"[DZ+CASCADE t=16000 z=10]  light_overlaps=0 cascade_mismatches=0 |H+IL|/T={dz16_10['H_plus_IL_frac']} ({float(dz16_10['H_plus_IL_frac']):.4f}) IH/UH={float(dz16_10['IH_over_UH_frac']):.2f} B2_surv={float(dz16_10['B2_surv_frac']):.4f}")
    print(f"[DZ+CASCADE t=16000 z=30]  light_overlaps=0 cascade_mismatches=0 |H+IL|/T={dz16_30['H_plus_IL_frac']} ({float(dz16_30['H_plus_IL_frac']):.4f}) IH/UH={float(dz16_30['IH_over_UH_frac']):.2f} B2_surv={float(dz16_30['B2_surv_frac']):.4f}")
    print(f"[LARGE SIEVE t=500]  |B|={ls500['B_size']} LHS={ls500['lhs']} <= RHS={int(ls500['rhs'])} (ratio={float(ls500['ratio']):.5f})")
    print(f"[LARGE SIEVE t=2000] |B|={ls2k['B_size']} LHS={ls2k['lhs']} <= RHS={int(ls2k['rhs'])} (ratio={float(ls2k['ratio']):.5f})")
    print("ALL EXACT CHECKS PASSED.")

    constants = {
        "script_sha256": sha256_file(Path(__file__).resolve()),
        "w500_sha256": sha256_file(w500_path),
        "w2k_sha256": sha256_file(w2k_path),
        "sig16_4_sha256": sha256_file(s16_4_path),
        "sig16_10_sha256": sha256_file(s16_10_path),
        "r500_sha256": sha256_file(r500_path),
        "r16_sha256": sha256_file(r16_path),
        "concrete_t500_n_digits": c500["n_digits"],
        "concrete_t500_f": c500["f_val"],
        "concrete_t500_p4": c500["p4"],
        "concrete_t500_p4_pct": f"{float(c500['p4_frac']):.4f}",
        "replay_t2000_p4": v2k["p4"],
        "replay_t2000_p4_pct": f"{float(v2k['p4_frac']):.4f}",
        "replay_t16000_sig_p4": v16_4["p4"],
        "replay_t16000_sig_p4_pct": f"{float(v16_4['p4_frac']):.4f}",
        "replay_t16000_sig_p10": v16_10["p10"],
        "replay_t16000_sig_p10_pct": f"{float(v16_10['p10_frac']):.4f}",
        "replay_t16000_sig_f": v16_10["f_val"],
        "replay_t16000_sig_f_pct": f"{float(v16_10['f_frac']):.4f}",
        "replay_t16000_R_min": vr16["R_val"],
        "replay_t16000_R_min_pct": f"{float(vr16['R_frac']):.4f}",
        "base_cent_t2000_R": bc2000["R_val"],
        "base_cent_t2000_R_pct": f"{float(bc2000['R_frac']):.4f}",
        "dz16_z10_H_plus_IL_pct": f"{float(dz16_10['H_plus_IL_frac']):.4f}",
        "dz16_z10_IH_over_UH": f"{float(dz16_10['IH_over_UH_frac']):.2f}",
        "dz16_z30_H_plus_IL_pct": f"{float(dz16_30['H_plus_IL_frac']):.4f}",
        "dz16_z30_IH_over_UH": f"{float(dz16_30['IH_over_UH_frac']):.2f}",
        "dz16_z30_B2_surv_pct": f"{float(dz16_30['B2_surv_frac']):.4f}",
        "ls2000_ratio": f"{float(ls2k['ratio']):.5f}",
    }
    if write_constants_path:
        out_p = Path(write_constants_path)
        out_p.write_text(json.dumps(constants, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return constants


def run_self_test(mode: str) -> None:
    """Direction-aware self-test mutating real inputs to the real verifier functions."""
    w500_rows = load_full_witness(WITNESS_DIR / "w1b_t500_eps_1_4.txt", 500)
    if mode == "violate_bound":
        # Tightening max_p4_allowed below exact count 134 MUST trigger VIOLATION (exit 10)
        verify_concrete_crt(500, w500_rows, expected_f=248, expected_p4=134, expected_p10=230, max_p4_allowed=133)
        raise SystemExit(1)
    elif mode == "violate_overlap":
        # Injecting a light overlap into D_10(500) MUST trigger VIOLATION (exit 10)
        verify_dz_and_cascade("ST_OVERLAP", 500, 10, w500_rows, force_light_overlap_check=True, inject_bad_light_deg=2)
        raise SystemExit(1)
    elif mode == "violate_ls":
        # Tightening Large Sieve RHS below actual LHS MUST trigger VIOLATION (exit 10)
        cap500 = eval_capped_s_from_rows(500, w500_rows)
        B500 = [k for k in range(1, 501) if cap500[k] > 500]
        verify_large_sieve_exact(500, B500, rhs_scale=Fraction(1, 1000))
        raise SystemExit(1)
    elif mode == "control":
        # Restoring exact valid inputs MUST pass (exit 0) and print CONTROL_OK
        verify_concrete_crt(500, w500_rows, expected_f=248, expected_p4=134, expected_p10=230, max_p4_allowed=134)
        verify_dz_and_cascade("ST_CONTROL", 500, 10, w500_rows, force_light_overlap_check=True, inject_bad_light_deg=0)
        cap500 = eval_capped_s_from_rows(500, w500_rows)
        B500 = [k for k in range(1, 501) if cap500[k] > 500]
        verify_large_sieve_exact(500, B500, rhs_scale=Fraction(1, 1))
        print("CONTROL_OK")
        return
    else:
        # Orchestrate all 3 planted violations via subprocess + control in-process
        import subprocess
        script = str(Path(__file__).resolve())
        for submode in ("violate_bound", "violate_overlap", "violate_ls"):
            proc = subprocess.run([sys.executable, script, "--self-test-mode", submode], capture_output=True, text=True)
            if proc.returncode != VIOLATION_EXIT or "VIOLATION:" not in proc.stdout:
                print(f"SELF-TEST FAILED on {submode}: rc={proc.returncode} stdout={proc.stdout!r} stderr={proc.stderr!r}")
                raise SystemExit(1)
            print(f"[SELF-TEST {submode}] rc={proc.returncode} -> {proc.stdout.strip()}")
        run_self_test("control")


def main() -> None:
    ap = argparse.ArgumentParser(description="Gate-0 exact verifier for Erdos #461 compute packet")
    ap.add_argument("--write-constants", default=None, help="Write constants JSON to path")
    ap.add_argument("--self-test", action="store_true", help="Run direction-aware planted violation + control self-test")
    ap.add_argument("--self-test-mode", default=None, help=argparse.SUPPRESS)
    args = ap.parse_args()

    if args.self_test_mode:
        run_self_test(args.self_test_mode)
        return
    if args.self_test:
        run_self_test("all")
        return
    run_all_checks(write_constants_path=args.write_constants)


if __name__ == "__main__":
    main()
