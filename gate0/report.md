# Finite checks for the interval reductions

The six files in [witnesses](witnesses/) give specific residue assignments.
They test different quantities from the original CRT certificates. They
supply no hypotheses to the Lean proofs. Run `./verify_gate0.sh` from the
repository root to check the data, the saved output digest and three planted faults.

## How to read the witnesses

In a three-column row $(p,q,r)$, $q=p^e$ is the least power strictly above
$t$. Choose $n$ by CRT so that $n+r$ is congruent to $q$ modulo $pq$.
Then $v_p(n+i)$ equals $e$ when $i=r$, and otherwise equals $v_p(|i-r|)$.
The verifier reconstructs $n$ explicitly at $t=500$ and uses direct division.
For larger windows it multiplies in one factor of $p$ for each hit
$i\equiv r\pmod{p^j}$ with $1\le j\le e$.

In a two-column row $(p,a)$ the hit condition is $i\equiv a\pmod p$,
so the residue assigned to $n$ in the Lean pattern definition is $-a$
modulo $p$. Each hit contributes one factor of $p$ to the radical.
Both computations may cap products at $t+1$. Any label or radical at least
$t$ is unique because two equal values would divide a positive difference
less than $t$. The verifier counts each such position separately.

## Selected counts

Write $P(u)$ for the proportion of positions with $s_t(n+i)>ut$ and $R$
for the number of distinct radicals. The rows at length 16000 use different witnesses. Parentheses give
the count divided by the window length.

| Witness | Checked value |
|---|---|
| `w1b_t500_eps_1_4.txt` | A <!-- const:concrete_t500_n_digits -->630<!-- /const -->-digit start gives $f=$ <!-- const:concrete_t500_f -->248<!-- /const --> and $P(1/4)=$ <!-- const:concrete_t500_p4 -->134<!-- /const -->/500 (<!-- const:concrete_t500_p4_pct -->0.2680<!-- /const -->) |
| `w1b_t2000_eps_1_4.txt` | $P(1/4)=$ <!-- const:replay_t2000_p4 -->565<!-- /const -->/2000 (<!-- const:replay_t2000_p4_pct -->0.2825<!-- /const -->) |
| `sig_t16000_e4.txt` | $P(1/4)=$ <!-- const:replay_t16000_sig_p4 -->4423<!-- /const -->/16000 (<!-- const:replay_t16000_sig_p4_pct -->0.2764<!-- /const -->) |
| `sig_t16000_e10.txt` | $P(1/10)=$ <!-- const:replay_t16000_sig_p10 -->5351<!-- /const -->/16000 (<!-- const:replay_t16000_sig_p10_pct -->0.3344<!-- /const -->) and $f=$ <!-- const:replay_t16000_sig_f -->6642<!-- /const --> (<!-- const:replay_t16000_sig_f_pct -->0.4151<!-- /const -->) |
| `R_min_t16000.txt` | $R=$ <!-- const:replay_t16000_R_min -->5242<!-- /const --> (<!-- const:replay_t16000_R_min_pct -->0.3276<!-- /const -->) |

The verifier also checks the radical witness at $t=500$, two centered
assignments, three finite divisor incidence calculations and two large
sieve inequalities. All decisions use integers or fractions. Decimal ratios
are for display. The filenames describe search objectives and imply no
optimality.

## Additional diagnostics

The centered assignment at length 2000 gives $R=$ <!-- const:base_cent_t2000_R -->609<!-- /const -->,
a fraction <!-- const:base_cent_t2000_R_pct -->0.3045<!-- /const --> of the window. For the length 2000
three-column witness the large sieve ratio is <!-- const:ls2000_ratio -->0.13008<!-- /const -->.

At length 16000 let $H$ contain positions with labels above $t$. Count hits
by divisors in $[t/z,t)$ whose prime factors all exceed $z$. Let $I_H$ and
$I_L$ count incidences inside and outside $H$, and $U_H$ the number of
positions hit in $H$. Each pair of distinct divisors in this range is checked
to have least common multiple above $t$.

| Witness | $z$ | $(\#H+I_L)/t$ | $I_H/U_H$ |
|---|---:|---:|---:|
| `sig_t16000_e4.txt` | 10 | <!-- const:dz16_z10_H_plus_IL_pct -->0.2591<!-- /const --> | <!-- const:dz16_z10_IH_over_UH -->2.67<!-- /const --> |
| `sig_t16000_e10.txt` | 30 | <!-- const:dz16_z30_H_plus_IL_pct -->0.2863<!-- /const --> | <!-- const:dz16_z30_IH_over_UH -->2.43<!-- /const --> |

In the last row a fraction <!-- const:dz16_z30_B2_surv_pct -->0.3696<!-- /const --> of hits by divisors
in $(t/z^2,t/z)$ with all prime factors above $z$ fall outside both $H$
and the positions hit by the first range.

## Witness digests

- [w1b_t500_eps_1_4.txt](witnesses/w1b_t500_eps_1_4.txt) — <!-- const:w500_sha256 -->cd6bf79f4124141f39da6f3d26f2c79dc86924cfa65307fcbafcccd95fa37e2e<!-- /const -->
- [w1b_t2000_eps_1_4.txt](witnesses/w1b_t2000_eps_1_4.txt) — <!-- const:w2k_sha256 -->abb26ac14afcd4acc0cfae501111dda43912218e48c9f0da3334519cddbc6a7d<!-- /const -->
- [sig_t16000_e4.txt](witnesses/sig_t16000_e4.txt) — <!-- const:sig16_4_sha256 -->361bc22d2704e8e04aa36745bd55ffcd6e9e28f68cae7f318a6f67803c1bad23<!-- /const -->
- [sig_t16000_e10.txt](witnesses/sig_t16000_e10.txt) — <!-- const:sig16_10_sha256 -->740555c17e1800a99545a11392a5171df1835d06efd9f6c907666dfb402ec9a5<!-- /const -->
- [R_min_t500.txt](witnesses/R_min_t500.txt) — <!-- const:r500_sha256 -->1476751cd1405c19e203a7302754516844d807e0cde0e059a62b6547b8dff269<!-- /const -->
- [R_min_t16000.txt](witnesses/R_min_t16000.txt) — <!-- const:r16_sha256 -->df50dc4a5957f8325f4431ccbb746955a13964b94a6cbbbfced371a79a31d351<!-- /const -->
