#!/usr/bin/env python3
"""Erdos Problem #461: deterministic exact verifier for explicit CRT residue
certificates improving the uniform constant upper bound c for
f(n, t) >= c * t (strictly beating David Balsa's Dec 24, 2026 c <= 0.408).

Python 3.9+ standard library only (< 5 s). Checks performed:
  1. SHA-256 integrity of every certificate file results/residues_t*.txt
     against results.json.
  2. Complete prime coverage (every prime p < t appears strictly once in
     ascending order) and exact CRT non-leakage condition:
       0 <= R_p < p^{E_p}  and  (R_p + j) % p^{E_p} != 0 for all 1 <= j <= t,
     which unconditionally guarantees by the Chinese Remainder Theorem that
     EVERY integer n satisfying n == R_p (mod p^{E_p}) for all p < t has
     exact valuation v_p(n + j) = v_p(R_p + j) for every 1 <= j <= t.
  3. Exact arbitrary-precision integer computation of s_t(n + j) =
     prod_{p < t} p^{v_p(R_p + j)} for every 1 <= j <= t, confirming
     len(set(s_t)) == claimed f(n, t) and exact agreement with Implementation A
     (opt_461.c) and Implementation B (verify_461_b.c).
  4. Explicit concrete CRT integer reconstruction n_0 > 0 (using Python exact
     big integers) for every certificate with t <= 2000, directly extracting
     s_t(n_0 + j) from n_0 + j by trial division on primes p < t and confirming
     identical count f(n_0, t).

Options:
  --self-test        plant 6 direction-aware faults in child processes; each
                     must exit 10 + VIOLATION:, positive control 0 + CONTROL_OK.
  --emit-constants F write constants.json binding README markers.
  --doc FILE         with --emit-constants, filter to markers used in FILE.
"""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys

EXIT_VIOLATION = 10
EXIT_FAIL = 1
HERE = os.path.dirname(os.path.abspath(__file__))

_OVERRIDE = {}


class CheckError(Exception):
    pass


def fail(msg):
    raise CheckError(msg)


def read_text(path):
    if path in _OVERRIDE:
        return _OVERRIDE[path]
    with open(path, "r", encoding="utf-8", newline="") as fh:
        return fh.read()


def sha256_text(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def primes_below(t):
    if t <= 2:
        return []
    s = bytearray(b"\x01") * t
    s[0] = s[1] = 0
    for i in range(2, int(t ** 0.5) + 1):
        if s[i]:
            s[i * i:t:i] = bytearray(len(s[i * i:t:i]))
    return [i for i in range(2, t) if s[i]]


def verify_certificate(t, text, do_concrete_crt=False):
    exp_primes = primes_below(t)
    rows = []
    for ln in text.splitlines():
        s = ln.strip()
        if not s or s.startswith("#"):
            continue
        parts = s.split()
        if len(parts) != 3:
            fail("t=%d malformed certificate line: %r" % (t, s))
        rows.append((int(parts[0]), int(parts[1]), int(parts[2])))

    if [r[0] for r in rows] != exp_primes:
        fail("t=%d prime list mismatch: got %d primes, expected %d primes < %d" % (
            t, len(rows), len(exp_primes), t))

    # Build exact smooth parts s_t(n + j) as exact Python ints
    smooth = [1] * (t + 1)
    for p, E, R in rows:
        if E < 1:
            fail("t=%d p=%d invalid exponent E=%d" % (t, p, E))
        M = p ** E
        if not (0 <= R < M):
            fail("t=%d p=%d R=%d out of range [0, %d)" % (t, p, R, M))
        # Check non-leakage: no j in [1, t] hits (R + j) == 0 mod M
        # Wait: (R + j) == 0 mod M iff j == (-R) mod M lies in [1, t]
        first_zero = (M - R) % M
        if first_zero == 0:
            first_zero = M
        if first_zero <= t:
            fail("t=%d p=%d CRT leakage: (R + %d) == 0 (mod %d^%d)" % (t, p, first_zero, p, E))
        # Walk multiples of p in [1, t]
        first_p = (p - (R % p)) % p
        if first_p == 0:
            first_p = p
        for j in range(first_p, t + 1, p):
            x = (R + j) % M
            pv = 1
            while x % p == 0:
                x //= p
                pv *= p
            smooth[j] *= pv

    f_val = len(set(smooth[1:]))

    # Optional concrete CRT integer reconstruction for t <= 2000
    if do_concrete_crt:
        # Pairwise coprime moduli M_i = p_i^{E_i}
        M_tot = 1
        for p, E, _R in rows:
            M_tot *= (p ** E)
        n0 = 0
        for p, E, R in rows:
            mi = p ** E
            Mi = M_tot // mi
            inv = pow(Mi, -1, mi)
            n0 = (n0 + R * Mi * inv) % M_tot
        if n0 == 0:
            n0 = M_tot
        # Directly extract s_t(n0 + j) from concrete integer n0 + j
        conc = [1] * (t + 1)
        for p in exp_primes:
            first_p = (p - (n0 % p)) % p
            if first_p == 0:
                first_p = p
            for j in range(first_p, t + 1, p):
                x = n0 + j
                pv = 1
                while x % p == 0:
                    x //= p
                    pv *= p
                conc[j] *= pv
        if conc[1:] != smooth[1:]:
            fail("t=%d concrete CRT integer n0 smooth parts disagree with residue formula" % t)
    return f_val


def main_check(_opts):
    p_res = os.path.join(HERE, "results.json")
    res = json.loads(read_text(p_res))

    best_ratio = 1.0
    best_t = 0
    best_f = 0
    out = {}
    concrete_checked = 0

    for entry in res["certificates"]:
        t = int(entry["t"])
        fname = entry["file"]
        p_cert = os.path.join(HERE, "results", fname)
        txt = read_text(p_cert)
        got_sha = sha256_text(txt)
        if got_sha != entry["sha256"]:
            fail("t=%d sha256 mismatch: got %s != %s" % (t, got_sha, entry["sha256"]))

        do_crt = (t <= 2000)
        f_py = verify_certificate(t, txt, do_concrete_crt=do_crt)
        if do_crt:
            concrete_checked += 1

        if f_py != int(entry["f_a"]) or f_py != int(entry["f_b"]):
            fail("t=%d A/B/Python f mismatch: py=%d A=%d B=%d" % (t, f_py, entry["f_a"], entry["f_b"]))

        rat = f_py / t
        if rat < best_ratio:
            best_ratio = rat
            best_t = t
            best_f = f_py

        out[f"F_T{t}"] = f_py
        out[f"R_T{t}"] = "%.6f" % rat
        out[f"SHA_T{t}"] = got_sha

    if best_ratio >= 0.408:
        fail("best ratio %.6f does not strictly beat prior 0.408 frontier" % best_ratio)

    out["BEST_T"] = best_t
    out["BEST_F"] = best_f
    out["BEST_RATIO"] = "%.6f" % best_ratio
    out["N_CERTS"] = len(res["certificates"])
    out["CONCRETE_CRT_CHECKED"] = concrete_checked
    return out


def run_self_test():
    cases = [
        ("crt_zero_leakage", "bad_leak"),
        ("missing_prime", "bad_prime"),
        ("understated_f_claim", "bad_f"),
        ("ab_disagreement", "bad_ab"),
        ("no_improvement_over_0408", "bad_bound"),
        ("tampered_digest", "bad_sha"),
    ]
    for name, mode in cases:
        proc = subprocess.run(
            [sys.executable, os.path.abspath(__file__), "--internal-fault", mode],
            capture_output=True, text=True, check=False,
        )
        out = (proc.stdout + proc.stderr).strip()
        if proc.returncode != EXIT_VIOLATION or "VIOLATION:" not in out:
            print("SELF-TEST FAIL on %s: rc=%d out=%r" % (name, proc.returncode, out))
            return EXIT_FAIL
        print("%s: detected -> %s" % (name, out.splitlines()[-1]))

    ctrl = subprocess.run(
        [sys.executable, os.path.abspath(__file__), "--internal-fault", "control"],
        capture_output=True, text=True, check=False,
    )
    out = (ctrl.stdout + ctrl.stderr).strip()
    if ctrl.returncode != 0 or "CONTROL_OK" not in out:
        print("SELF-TEST FAIL on control: rc=%d out=%r" % (ctrl.returncode, out))
        return EXIT_FAIL
    print("positive control: CONTROL_OK")
    print("SELF-TEST PASSED: %d planted violations rejected, control accepted" % len(cases))
    return 0


def run_fault_mode(mode):
    p_res = os.path.join(HERE, "results.json")
    if mode == "control":
        main_check(None)
        print("CONTROL_OK")
        return 0

    res = json.loads(read_text(p_res))
    entry = res["certificates"][0]
    p_cert = os.path.join(HERE, "results", entry["file"])
    txt = read_text(p_cert)
    lines = txt.splitlines()

    if mode == "bad_leak":
        # Set p=2 row to R = 2^E - 1 so R + 1 == 0 mod 2^E (CRT leakage!)
        for i, ln in enumerate(lines):
            if ln.startswith("2 "):
                p, E, _R = map(int, ln.split())
                lines[i] = "%d %d %d" % (p, E, (p ** E) - 1)
                break
        nt = "\n".join(lines) + "\n"
        entry["sha256"] = sha256_text(nt)
        _OVERRIDE[p_cert] = nt
        _OVERRIDE[p_res] = json.dumps(res)
    elif mode == "bad_prime":
        # Drop last prime line
        lines.pop()
        nt = "\n".join(lines) + "\n"
        entry["sha256"] = sha256_text(nt)
        _OVERRIDE[p_cert] = nt
        _OVERRIDE[p_res] = json.dumps(res)
    elif mode == "bad_f":
        entry["f_a"] = int(entry["f_a"]) - 1
        entry["f_b"] = int(entry["f_b"]) - 1
        _OVERRIDE[p_res] = json.dumps(res)
    elif mode == "bad_ab":
        entry["f_b"] = int(entry["f_b"]) + 1
        _OVERRIDE[p_res] = json.dumps(res)
    elif mode == "bad_bound":
        # Replace all certs with trivial n=0 (all R=0, f(0,t)=t => ratio=1.0 >= 0.408)
        for ent in res["certificates"]:
            t = int(ent["t"])
            pc = os.path.join(HERE, "results", ent["file"])
            out_l = []
            for p in primes_below(t):
                e = 1
                while p ** e <= t:
                    e += 1
                out_l.append("%d %d 0" % (p, e))
            nt = "\n".join(out_l) + "\n"
            ent["sha256"] = sha256_text(nt)
            ent["f_a"] = t
            ent["f_b"] = t
            _OVERRIDE[pc] = nt
        _OVERRIDE[p_res] = json.dumps(res)
    elif mode == "bad_sha":
        entry["sha256"] = "0" * 64
        _OVERRIDE[p_res] = json.dumps(res)
    else:
        return EXIT_FAIL

    try:
        main_check(None)
    except CheckError as exc:
        print("VIOLATION: %s" % exc)
        return EXIT_VIOLATION
    print("UNEXPECTED_PASS for fault %s" % mode)
    return EXIT_FAIL


def emit_constants(out_path, doc_path, values):
    keys = None
    if doc_path:
        doc_txt = read_text(doc_path)
        keys = set(re.findall(r"<!--\s*const:([A-Za-z0-9_]+)\s*-->", doc_txt))
    payload = {}
    for k, v in values.items():
        if keys is None or k in keys:
            payload[k] = str(v)
    with open(os.path.abspath(__file__), "rb") as sfh:
        script_sha = hashlib.sha256(sfh.read()).hexdigest()
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump({"script_sha256": script_sha, "constants": payload}, fh, indent=2, sort_keys=True)
        fh.write("\n")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--emit-constants", metavar="FILE")
    ap.add_argument("--doc", metavar="FILE")
    ap.add_argument("--internal-fault", metavar="MODE")
    opts = ap.parse_args()

    if opts.internal_fault:
        return run_fault_mode(opts.internal_fault)
    if opts.self_test:
        return run_self_test()

    try:
        out = main_check(opts)
    except CheckError as exc:
        print("VIOLATION: %s" % exc)
        return EXIT_VIOLATION

    print("Erdos #461 explicit CRT smooth-component certificate verification report")
    print("certificates verified: %d (including %d concrete big-int CRT reconstructions)" % (
        out["N_CERTS"], out["CONCRETE_CRT_CHECKED"]))
    print("strongest bound: f(n, %d) = %d => uniform constant c <= %s (strictly beats Dec 24 0.408)" % (
        out["BEST_T"], out["BEST_F"], out["BEST_RATIO"]))
    print("PASS")

    if opts.emit_constants:
        emit_constants(opts.emit_constants, opts.doc, out)
        print("constants written to %s" % opts.emit_constants)
    return 0


if __name__ == "__main__":
    sys.exit(main())
