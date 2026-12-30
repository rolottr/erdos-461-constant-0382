# Erdős #461 · CRT certificates and Lean reductions

**Erdős Problem [#461](https://www.erdosproblems.com/461) remains open.**
Version 0.2.0 adds four Lean modules and six finite witnesses. The original
CRT certificates still give the same constraint on any uniform constant,
$c\le 6113/16000=0.3820625$. This finite bound leaves open whether a
positive constant exists.

**Author** · Nicolas Fernando Martini ([nmartini.dev@gmail.com](mailto:nmartini.dev@gmail.com))

For each positive integer $m$, let $s_t(m)$ be the product of its prime
factors **strictly below** $t$, counted with multiplicity. Write $f(n,t)$
for the number of different products among $n+1,\ldots,n+t$. The question
is whether some $c>0$ satisfies $f(n,t)\ge ct$ for all natural $n,t$.

## What v0.2.0 adds

The [Lean project](lean/erdos461/) proves three equivalent formulations
of the question. Each still requires a uniform lower bound.

* **Large labels** — A fixed positive proportion of the labels must
  exceed $\varepsilon t$ for some fixed $\varepsilon>0$ in every window.
* **Radicals** — Counting only the distinct sets of prime divisors must
  still give a linear bound. For their number $R$ and any integer $D\ge1$,
  the proof gives $R\le f\le D^2R+2\max(0,\lfloor t/D\rfloor-D)$.
* **Residue patterns** — For arbitrary choices of $a(p)$ modulo each
  prime $p<t$, the sets of primes dividing $a(p)+i$ must take linearly
  many different values as $i$ runs from 1 to $t$.

A fourth module gives a **conditional** estimate. Let $H$ consist of
positions where $s_t(n+i)>t$. If they determine at most $C|H|$ different
distances in $(t/3,t/2]$ for an integer $C\ge1$, then $t\le(6C+3)f(n,t)$.
The hypothesis has to be checked for the window in question.

The [Gate 0 packet](gate0/report.md) separately checks strict thresholds,
radicals and divisor incidences. These examples use different residue
assignments from the certificates below. Lean proves the reductions without
using any computed values. No theorem here establishes or refutes the full
conjecture, or certifies the numerical CRT results in Lean.

## Original CRT certificates

At lengths 500, 1000 and 2000, the original witnesses improve on the corresponding values in
[David Balsa’s certificates](https://github.com/davidbp87-droid/erdos-461-constant-0408).
Ratios in the table are rounded to six decimal places.

| $t$ | Prior frontier (Dec 24, 2026) | Certified $f(n, t)$ | Ratio $f(n, t)/t$ | Certificate SHA-256 |
|---:|---|---:|---:|---|
| **500** | `212` (`0.424000`, Balsa) | **<!-- const:F_T500 -->203<!-- /const -->** | <!-- const:R_T500 -->0.406000<!-- /const --> | <!-- const:SHA_T500 -->b2ca747e9b57b218dc74c54f03eac9d422541dccc51f2a96e1ad779ff16ffcf3<!-- /const --> |
| **1,000** | `420` (`0.420000`, Balsa) | **<!-- const:F_T1000 -->396<!-- /const -->** | <!-- const:R_T1000 -->0.396000<!-- /const --> | <!-- const:SHA_T1000 -->bbefdebddbc4283e71c878402a5421f35381232d7fa970fa2a56058bf78d3728<!-- /const --> |
| **2,000** | `816` (`0.408000`, Balsa) | **<!-- const:F_T2000 -->771<!-- /const -->** | <!-- const:R_T2000 -->0.385500<!-- /const --> | <!-- const:SHA_T2000 -->5775a025ad01231de13242fec1bec0957de35123b60c4c9fa3daa2471dcbfc07<!-- /const --> |
| **4,000** | — | **<!-- const:F_T4000 -->1564<!-- /const -->** | <!-- const:R_T4000 -->0.391000<!-- /const --> | <!-- const:SHA_T4000 -->701e52809ca4a01036fdf0b1317951d08e117107cfcecbe51db5ec2a3d884663<!-- /const --> |
| **8,000** | — | **<!-- const:F_T8000 -->3102<!-- /const -->** | <!-- const:R_T8000 -->0.387750<!-- /const --> | <!-- const:SHA_T8000 -->8576ffacbede8c692835ed569fc8863fa62900c0c5ac158cab9df1dd9fbeeec4<!-- /const --> |
| **16,000** | — | **<!-- const:F_T16000 -->6113<!-- /const -->** | **<!-- const:R_T16000 -->0.382063<!-- /const -->** | <!-- const:SHA_T16000 -->a5e2e8a102a007e6ad80389365c5efc4b3d40d741a3d1d7392c1b40f0a1ea08c<!-- /const --> |

For the last row, the exact ratio is **<!-- const:BEST_F -->6113<!-- /const -->/<!-- const:BEST_T -->16000<!-- /const -->**
(approximately <!-- const:BEST_RATIO -->0.382063<!-- /const -->).
The certificate at length 2000 gives $771/2000=0.3855$.

### Why these certificates work

For each prime $p<t$, a file in [results](results/) provides an exponent
$E_p$ and residue $R_p$ modulo $p^{E_p}$. Every $R_p+j$ for $1\le j\le t$
is nonzero modulo $p^{E_p}$. CRT gives infinitely many positive starts
$n$ with these residues. The nonzero condition ensures that
$v_p(n+j)=v_p(R_p+j)<E_p$, fixing all the labels exactly.

[opt_461.c](opt_461.c) generated the certificates.
[verify_461_b.c](verify_461_b.c) counts sorted factorizations.
[verify.py](verify.py) checks the digests, prime coverage, valuations and
counts of all <!-- const:N_CERTS -->6<!-- /const --> certificates with
arbitrary-precision integers. It also reconstructs concrete starts for
the <!-- const:CONCRETE_CRT_CHECKED -->3<!-- /const --> lengths up to 2000
and checks every label by direct division.

## How to verify

On Linux with Bash, Python 3.9 or later, Git, GNU coreutils and
[elan](https://github.com/leanprover/elan), run from the repository root

```sh
sha256sum -c SHA256SUMS && ./verify.sh && ./verify_gate0.sh && ./verify_lean.sh
```

The two computational checks need only Python and standard shell tools.
The first Lean run downloads Lean and Mathlib v4.34.1. It builds and
replays all four modules and checks [15 named results](lean/erdos461/theorems.txt)
for dependencies on precisely `propext`, `Classical.choice` and `Quot.sound`.
The [workflow](.github/workflows/verify.yml) also cross-checks each original
count in C. The Lean definitions were compared with the upstream text.
There is no kernel-checked bridge to the upstream statement.

## Prior work · checked 30 December 2026

* [Erdős Ledger](https://erdosledger.com/api/problems/461),
  [Erdős Problems AI](https://erdosproblems.ai/problems/461),
  [Erdős Problem a Day](https://erdosproblemaday.com/problem/461) and
  [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/461.lean)
  list the question as open. The [working report](https://erdosproblemaday.com/report/461)
  gives $f(n,500)=218$ and exact least counts through length 13.
  [backlands420](https://erdosproblemaday.com/submission/5vsybf) extends
  that table through length 17.
* [Ege Öztaş](https://data.palomar-registry.org/entries/PALOMAR-2026-12-08-000022-v1.json)
  formalized the square-root bound and the eventual uniform
  $t^{1-\varepsilon}$ bound for each $\varepsilon>0$.
  [Levit’s preprint](https://zenodo.org/records/25684014) reports a lower
  bound with logarithmic losses and an asymptotic upper construction below
  $1-\log 2$. That reported upper bound is stronger than the finite ratio
  here. We have not independently verified the preprint.
* [mysticflounder/erdos-461-gap](https://github.com/mysticflounder/erdos-461-gap)
  derives necessary conditions for failure. The [manuscript](https://zenodo.org/records/25698271)
  selects quotient windows where the logarithmic gap is small compared
  with $\log M$ but large compared with $(\log\log M)^2$ in probability.
  Its Lean arguments require profile, discarded-mass and weighted-quotient
  hypotheses. The [divisor-marginals note](https://github.com/mysticflounder/erdos-461-gap/blob/637faf02ccc1d896b82dbb169c881fbb3e9d74b6/notes/divisor-marginals.md)
  already gives the tail equivalence with a weak threshold and a fractional
  obstruction. The strict threshold here follows by adjusting the constant.
  We claim no priority for this reformulation.
* [RexHannes’ 461B development](https://github.com/RexHannes/Erdos-461B-Lean)
  leaves an additional hypothesis in its route to a uniform bound.

## Authorship and licensing

AI tools assisted with formalization, computational checks and packaging.
The verification steps above are reproducible checks. No independent human
peer review is claimed.

The [original MIT licence](LICENCE) covers the v0.1.0 material. The
[MIT licence for additions](LICENSE) covers the new material outside
`lean/erdos461/`. The Lean project uses [Apache 2.0](lean/erdos461/LICENSE)
with [upstream attribution](lean/erdos461/NOTICE).
