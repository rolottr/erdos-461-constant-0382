# Erdős Problem #461 — explicit CRT smooth-component certificates improving uniform constant $c \le 0.3820625$

> **Scope, up front.** This is a **partial computational result**. Erdős Problem
> [#461](https://www.erdosproblems.com/461) (Erdős–Graham) is **open** and asks whether
> $f(n, t) = \#\{s_t(m) : m \in [n + 1, n + t]\} \gg t$ uniformly in $n$ and $t$, where
> $s_t(m)$ is the $t$-smooth part of $m$ (product of all prime powers $p^{v_p(m)}$ with
> $p < t$). Nothing asymptotic is proved here. What is certified here is a family of six
> explicit Chinese Remainder Theorem (CRT) residue certificates strictly improving every
> benchmark of David Balsa's December 24, 2026 frontier (`c <= 0.408`, `f(n, 2000) = 816`)
> and lowering the explicit uniform upper bound to **$c \le \text{<!-- const:BEST_F -->6113<!-- /const -->} / \text{<!-- const:BEST_T -->16000<!-- /const -->} = \text{<!-- const:BEST_RATIO -->0.382063<!-- /const -->}$**.

## Main results

| $t$ | Prior frontier (Dec 24, 2026) | Certified $f(n, t)$ | Ratio $f(n, t)/t$ | Certificate SHA-256 |
|---:|---|---:|---:|---|
| **500** | `212` (`0.424000`, Balsa) | **`<!-- const:F_T500 -->203<!-- /const -->`** | `<!-- const:R_T500 -->0.406000<!-- /const -->` | `<!-- const:SHA_T500 -->b2ca747e9b57b218dc74c54f03eac9d422541dccc51f2a96e1ad779ff16ffcf3<!-- /const -->` |
| **1,000** | `420` (`0.420000`, Balsa) | **`<!-- const:F_T1000 -->396<!-- /const -->`** | `<!-- const:R_T1000 -->0.396000<!-- /const -->` | `<!-- const:SHA_T1000 -->bbefdebddbc4283e71c878402a5421f35381232d7fa970fa2a56058bf78d3728<!-- /const -->` |
| **2,000** | `816` (`0.408000`, Balsa) | **`<!-- const:F_T2000 -->771<!-- /const -->`** | `<!-- const:R_T2000 -->0.385500<!-- /const -->` | `<!-- const:SHA_T2000 -->5775a025ad01231de13242fec1bec0957de35123b60c4c9fa3daa2471dcbfc07<!-- /const -->` |
| **4,000** | — | **`<!-- const:F_T4000 -->1564<!-- /const -->`** | `<!-- const:R_T4000 -->0.391000<!-- /const -->` | `<!-- const:SHA_T4000 -->701e52809ca4a01036fdf0b1317951d08e117107cfcecbe51db5ec2a3d884663<!-- /const -->` |
| **8,000** | — | **`<!-- const:F_T8000 -->3102<!-- /const -->`** | `<!-- const:R_T8000 -->0.387750<!-- /const -->` | `<!-- const:SHA_T8000 -->8576ffacbede8c692835ed569fc8863fa62900c0c5ac158cab9df1dd9fbeeec4<!-- /const -->` |
| **16,000** | — | **`<!-- const:F_T16000 -->6113<!-- /const -->`** | **`<!-- const:R_T16000 -->0.382063<!-- /const -->`** | `<!-- const:SHA_T16000 -->a5e2e8a102a007e6ad80389365c5efc4b3d40d741a3d1d7392c1b40f0a1ea08c<!-- /const -->` |

* **Uniform upper bound:** any constant $c$ satisfying $f(n, t) \ge c \cdot t$ for all $n, t$
  must satisfy **$c \le \text{<!-- const:BEST_F -->6113<!-- /const -->}/\text{<!-- const:BEST_T -->16000<!-- /const -->} = \text{<!-- const:BEST_RATIO -->0.382063<!-- /const -->}$**
  (and already $c \le 771/2000 = 0.3855$ at $t = 2{,}000$, where the concrete positive CRT
  integer $n_0$ is reconstructed and checked directly in Python!).

## Exact CRT certificate structure & three-way verification

Each certificate file `results/residues_t<T>.txt` specifies, for every prime $p < t$, an
exponent $E_p \ge 1$ and residue $0 \le R_p < p^{E_p}$ satisfying the **strict non-leakage
condition**:
$$(R_p + j) \not\equiv 0 \pmod{p^{E_p}} \qquad \forall\, j \in \{1, \dots, t\}.$$
Because the moduli $\{p^{E_p}\}_{p < t}$ are pairwise coprime, the Chinese Remainder Theorem
guarantees infinitely many positive integers $n$ satisfying $n \equiv R_p \pmod{p^{E_p}}$ for
every $p < t$, and strict non-leakage guarantees $v_p(n + j) = v_p(R_p + j) < E_p$ for every
$1 \le j \le t$ and every $p < t$. Hence $s_t(n + j) = \prod_{p < t} p^{v_p(R_p + j)}$ is
100% unconditionally fixed by the certificate.

Every certificate is verified independently by three separate implementations:

1. **Generator / Implementation A (`opt_461.c`):** exact trash-can reduction (locking all
   primes $p > t/2$ onto the single index $j_0 = \lfloor t/2 \rfloor + 1$) + multi-start
   tombstone-free incremental Simulated Annealing + coordinate descent over $p \le t/2$.
2. **Independent Exact Verifier / Implementation B (`verify_461_b.c`):** ZERO hashing — checks
   prime completeness, strict CRT non-leakage using 128-bit arithmetic, constructs exact
   canonical prime-power factorization lists `[(p, v_p)]` for all $1 \le j \le t$, sorts them
   lexicographically via `qsort`, and counts exact distinct $t$-smooth parts.
3. **Pure-Python `verify.py` (< 5 s, stdlib only):** verifies all `<!-- const:N_CERTS -->6<!-- /const -->`
   certificates' SHA-256 digests, prime completeness, strict CRT non-leakage, exact
   arbitrary-precision Python `int` values $s_t(n + j)$, **reconstructs the explicit concrete
   CRT integer $n_0 > 0$ for all `<!-- const:CONCRETE_CRT_CHECKED -->3<!-- /const -->` certificates
   with $t \le 2{,}000$** ($t = 500, 1000, 2000$) and checks $s_t(n_0 + j)$ directly on $n_0 + j$,
   and runs a 6-case planted-fault `--self-test`.

## Verify

Python 3.9+ standard library only (< 5 s):

```sh
./verify.sh                     # full verification + 6-case planted-fault self-test
python3 verify.py               # digests, non-leakage, exact big-int s_t, concrete CRT for t<=2000
python3 verify.py --self-test   # 6 planted faults rejected (exit 10 + VIOLATION:), control CONTROL_OK
```

## Prior work and credits

* David Balsa (`davidbp87-droid/erdos-461-constant-0408`, 2026-12-24): explicit CRT certificates
  $f(n, 500) = 212$, $f(n, 1000) = 420$, $f(n, 2000) = 816$ ($c \le 0.408$).
* `backlands420` (erdosproblemaday.com `5vsybf`, 2026-12-24): exact minima $\min_n f(n, t)$
  for $t = 14, 15, 16, 17$.
* erdosproblemaday.com working report `/report/461` (July 2026): $f(n, 500) = 218$ ($c \le 0.436$)
  and exact minima for $t \le 13$.
* Palomar `PALOMAR-2026-12-08-000022` (`egeoztass/erdos-461-lean`): uniform lower bounds in Lean 4.

## Licence

MIT (see `LICENCE`).
