# Four reductions for smooth components

Write $X_i=s_t(n+i)$ for $1\le i\le t$ and $f$ for the number of distinct
labels $X_i$. The definitions in [Tail461](Tail461.lean) follow the
[pinned upstream statement](https://github.com/google-deepmind/formal-conjectures/blob/81b9ece3370fcb843744d41c74fa69ae8a125ac4/FormalConjectures/ErdosProblems/461.lean).
The target is

```lean
∃ c : ℝ, 0 < c ∧ ∀ n t : ℕ, c * (t : ℝ) ≤ (f n t : ℝ)
```

All names below belong to `Erdos461`. The [audit list](theorems.txt)
selects 15 results from the four modules, which also contain auxiliary
lemmas. The project does not import the upstream conjecture or establish
a kernel-checked bridge to it.

### [Tail461](Tail461.lean)

A repeated label $d$ forces spacing at least $d$ and at least $2d$ when
$t>2$ (`label_spacing`). If $A$ counts positions with $X_i>\varepsilon t$,
then $f\le\varepsilon t+A$ for $\varepsilon\ge0$ (`support_le`).
For integers $K$ with $K\varepsilon\ge1$, `high_le` gives $A\le Kf$.
Thus the target is equivalent to the existence of fixed positive
$\varepsilon,\delta$ with $A\ge\delta t$ for every window (`linear_iff_tail`).

### [Radical461](Radical461.lean)

Let $R$ be the number of distinct products of the different prime divisors
of the labels. For each integer $D\ge1$, `support_le_radicals` gives

$$R\le f\le D^2 R + 2\max(0,\lfloor t/D\rfloor-D).$$

The first inequality follows by taking an image. The error term can be
made small relative to $t$ by fixing a sufficiently large $D$. Hence $f$
and $R$ admit uniform positive linear lower bounds under exactly the same
conditions (`linear_iff_radicals`).

### [Patterns461](Patterns461.lean)

Choose residues $a(p)$ independently for primes $p<t$. Associate to each
$i$ the set of such primes dividing $a(p)+i$. The Chinese remainder theorem
realizes these residues by a common start $n$ (`realize_patterns`).
The number of different sets equals $R$ (`patterns_card`). The target is
therefore equivalent to a uniform linear bound over all assignments
(`linear_iff_patterns`).

### [Band461](Band461.lean)

Let $H$ be the positions with $X_i>t$. For $k\ge2$, consider integer steps
$t/(k+1)<d\le t/k$. A step is covered when every multiple of $d$ in the
window lies in $H$. A divisor below $t$ survives in the label
(`divisor_retained`), and a positive label at most $t$ has at most one
divisor in the band (`unique_band_divisor`). At most $f-|H|$ steps are
uncovered (`band_bound`). Each covered step gives a progression of length
$k$ in $H$ (`progression_in_heavy`).

For $k=2$, let $B$ be the set of differences between heavy positions in
$(t/3,t/2]$. Then `distance_bound` gives
$\lfloor t/2\rfloor-\lfloor t/3\rfloor+|H|\le f+|B|$.
If $|B|\le C|H|$ for an integer $C\ge1$, `linear_of_few_distances`
gives $t\le(6C+3)f$ for that window. This argument supplies no uniform $C$.

## Verification

Run [verify_lean.sh](../../verify_lean.sh) from the repository root.
It checks the proof sources, builds all modules, replays them with
`leanchecker`, checks each Git dependency against the manifest and
requires the standard three axioms for each named result. Both Lean
and Mathlib are pinned to v4.34.1. The finite computations are independent.
