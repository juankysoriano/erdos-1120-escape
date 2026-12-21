# Computing the growth exponent for lemniscate escape

**Juan Soriano ([@juankysoriano](https://github.com/juankysoriano)), project lead** · 21 December 2026

Mathematical arguments, code, tests and writing by OpenAI Codex (GPT-6).

[Note VI](paper/effective.pdf) · [TeX](paper/effective.tex) · [Supplement](paper/modes.pdf) · [TeX](paper/modes.tex) · [Note V](paper/value.pdf) · [Note IV](paper/exponent.pdf) · [Note III](paper/detour.pdf) · [Note II](paper/banks.pdf) · [Note I](paper/escape.pdf) · [Verification guide](review/README.md) · [Check output](evidence/replay.txt) · [Release](https://github.com/juankysoriano/erdos-1120-escape/releases/tag/v1.5.0)

Starting at zero, how far must we travel to reach the unit circle while keeping $|f(z)|\le 1$? Here $f$ is monic of degree $n$ and all its zeros are in the closed unit disk. Write $S(n)$ for the supremum of the shortest lengths and $S_{\mathbb T}(n)$ for the case with all zeros on the circle. This is [Erdős Problem 1120](https://www.erdosproblems.com/1120), originally [Problem 4.22 in Hayman's collection](https://arxiv.org/pdf/1809.07200#page=79).

## External review · 21 December 2026

[Erdős Problem a Day](https://erdosproblemaday.com/submissions) published five AI reviews. The original problem is open. The strongest external check so far concerns the uniform gap in [Note III](paper/detour.pdf).

| Work | Review | What the reviewer established |
|---|---|---|
| I and II | [UNVERIFIED](https://erdosproblemaday.com/submission/apph67) | Reproduced the finite calculations and checked parts of the analytic argument. The full bounds remain to be checked. |
| III | [PARTIAL](https://erdosproblemaday.com/submission/y9x9nd) | Independently verified $S(n)>1+10^{-6}$ **for every $n\ge6$** by exact real-root counts and the geometric deduction. Reran the quintic programs and read their reduction. Independent verification of the full quintic argument is outstanding. |
| IV | [UNVERIFIED](https://erdosproblemaday.com/submission/hj5fxc) | The formal limit argument assumes analytic inputs. The reviewer did not verify those inputs. |
| V | [UNVERIFIED](https://erdosproblemaday.com/submission/qqtevp) | Reproduced both certificates for the sextic example. The general theorems remain unchecked. The reviewer classifies the proposed formula and algorithm as progress on computability. |
| VI and supplement | [UNVERIFIED](https://erdosproblemaday.com/submission/ap8s6m) | Reproduced the numerical bounds on gain and cost. The analytic implication and the computation of the exponent remain unchecked. |

These reports distinguish a check of a numerical certificate from a review of the theorem using it. The reviewer did not rebuild the Lean project. Our [saved transcript](evidence/replay.txt) records the project's own checks.

## Note VI · Computing the exponent

The [sixth article](paper/effective.pdf) gives a proof that the common growth exponent $\alpha$ in Note IV is **a computable real number**. For any positive rational tolerance we give searches that produce a rational lower and upper bound closer together than that tolerance. The searches can be extremely large. We also prove that a computable threshold exists beyond which the logarithmic growth rates are within a prescribed tolerance of $\alpha$. The latter proof uses a fixed absolute constant whose numerical value we have not determined.

Knowing every individual $S(n)$ to arbitrary precision would still leave open how far out to look for the limit. To bound it from above, we cut long curves into pieces and record the space available on either side. Each record gives a choice in a weighted tree with two integer counters. The central step is to recover actual curves from patterns of records that persist as the resolution increases. The lower search uses a separate enumeration of examples.

[Pressure.lean](lean/Pressure.lean) checks the equivalence between a growth bound on the trees and the existence of positive functions satisfying a family of inequalities with arbitrarily small slack. [An exact example](review/pressure.py) shows why a single affine function of the counters, in logarithmic coordinates, can fail. The approximation by finite certificates, recovery of curves, and termination of the searches are written proofs. There is no software implementation of the general search here.

## Supplement · A larger lower bound

The [supplement](paper/modes.pdf) gives a proof that for an absolute $c>0$ and all sufficiently large $n$,

$$
S(n)\ge S_{\mathbb T}(n) \ge c\,n^{287/2000}.
$$

Thus $\alpha\ge 0.1435>1/7$. Four harmonics bend the curve at successive scales. A correction to the angular coordinate reduces the estimated cost of forcing a path to follow those bends. This argument uses Note II and is independent of the computability proof.

![A bent arc and two successive refinements, drawn at the same scale.](review/modes.svg)

Two programs certify a logarithmic gain above $0.82124$ and cost below $5.7223$ per step. [The first](review/modes.py) uses a polynomial for the gain and secant bounds for the energy. [The second](review/modes_check.py) encloses four roots and integrates by a different quadrature rule. [Trial.lean](lean/Trial.lean) checks algebraic identities and the implication from the resulting length and degree estimates to the power bound. The two programs share the input coefficients and rely on the same written analytic reduction.

**Status.** These are preprint claims for review. We have no proof that $S(n)$ is bounded above and below by constant multiples of $n^\alpha$.

## Note V · Two formulas for the length

The [fifth article](paper/value.pdf) gives an implicit characterization for the **value question** in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/7f9b65c76dcfa68df420cf2418345bcdad40c19d/FormalConjectures/ErdosProblems/1120.lean). It proposes a finite set of critical values for every degree and a separate algorithm for arbitrary precision. We welcome scrutiny of both proofs. **The sharp growth rate up to constants remains open.** No acceptance of a solution is claimed.

* **One polynomial.** A final straight segment approaching a free exit on the circle must be radial. Tracing that segment backwards leads to a tangency or a singular point. This leaves at most $4n^2+2n$ exits to test. The answer for each exit is an integral of an algebraically specified function of one variable.
* **One degree.** Write $S(n)=\max(\{1\}\cup\mathcal V_n)$. Equations (3) and (4) specify the finite set of real output values $\mathcal V_n$ using only $n$. Simultaneous limits keep track of changes of topology. At most $2n+1$ active exits are needed in each critical equation. We prove finiteness of the output values without assuming that we can isolate all the solutions.
* **Precision.** Theorem 2 gives a rational interval of width at most $2^{-b}$ in $(n+b+2)^{2^{O(n)}}$ bit operations. The cost is polynomial in the requested precision at each fixed degree. The general algorithm is given as a mathematical construction.

![The shortest path follows a small boundary arc from zero to q and then a straight tangent to p. The right panel enlarges the initial arc.](review/detour.svg)

For this particular sextic the shortest length begins **1.00000002559340053841…**. [One program](review/tangent.py) certifies 40 decimal places with exact Taylor coefficients. A [separate implementation](review/tangent_check.py) certifies 120 by Gauss–Legendre quadrature. This is the length for one example. Note III gives a strictly larger lower bound for $S(6)$ using a different polynomial.

The [Lean file](lean/Critical.lean) covers the active weights, constancy along a critical arc, a finite-difference estimate and error transfer. The geometric, definability and complexity arguments are written proofs. See Sections 18–19 and the [verification guide](review/README.md).

## Note IV · A common exponent

The [fourth article](paper/exponent.pdf) gives a proof that there is a constant $\alpha$ with

$$
 S_{\mathbb T}(n)=n^{\alpha+o(1)},\qquad S(n)=n^{\alpha+o(1)},\qquad
 S(n)\le n^\alpha\exp(C\sqrt{\log n})\quad(n\ge2).
$$

The same exponent occurs for shortest escape in the region $\operatorname{Re}P\ge0$ of a polynomial $P$ of degree at most $n$ with $P(0)=0$. It is also the logarithmic growth exponent of an extremum defined using two monotone graphs. Combining the limit with Note II gives $58/577\le\alpha<1-1/\sqrt2$.

An earlier argument of Plasma AI already compares $S$ and $S_{\mathbb T}$ with exponentially small absolute error in a power of the degree. See [L286](https://github.com/plasma-ai/erdos/blob/5c555a89c6305fa110d3280c5e3561bfaff946da/wiki/theory/analysis/lemniscate_escape/L286_unit_root_extremal_reduction/_index.md). The question addressed here is the existence of the exponent itself.

The point is to use a large example at one degree to force long paths at **all sufficiently large degrees**. We find an arc along which a polynomial takes the values $e^v$, describe its two sides by conformal maps and insert a smaller curve at many sites along the arc. After many repetitions, a weighted polynomial approximation forces a path to follow the central curve of a narrow strip. The proof does not assume that $S$ is monotone.

The [Lean supplement](lean/Exponent.lean) checks the conditional limiting argument. Sections 1–31 of the [article](paper/exponent.pdf) supply the analytic inputs by written proofs. We submit this as a partial result. Note VI and its supplement address the computation of the exponent and improve the lower bound.

## Note III · The first detour

**The first degree at which a detour can be necessary is six.** We prove

$$
S(n)=1\quad(0\le n\le 5), \qquad S(n)>1+10^{-6}\quad(n\ge6).
$$

[Pendyala](https://doi.org/10.2139/ssrn.6850818) reported a safe radius through degree three and an obstruction in degree six. [Přibil](https://doi.org/10.5281/zenodo.24794066) gave a computer-assisted proof in degree four. Our main step is the universal quintic case. We also give a common quantitative bound for all degrees from six onward. The first sextic

$$
f(z)=(z^2-5z/3+1)(z^2+4z/5+1)^2
$$

satisfies $L(f)\ge 1+10^{-20}$. The [Lean proof](lean/Sextic.lean) checks its roots and detects an obstruction on each ray at one of three radii. The length gap follows by a geometric argument.

The stronger bound in the display follows from [six different blocks](review/blocks.py) of degrees 6 through 11. All six forbid the same arcs on three circles. Their products work in every degree from six, even after moving the roots strictly inside the disk.

The quintic proof combines analysis with two exact programs, [scalar.py](review/scalar.py) and [radial.py](review/radial.py).

## Note III · A uniform value formula

Theorem 2 gives an absolutely convergent series for every $S(n)$ and a bound on the truncation error. For $n\ge1$ and positive even $m,M$ the paper specifies an integer $J(n,m,M)$ with

$$
\left|S(n)-\frac{\pi J(n,m,M)}{mM}\right|
\le \frac{\pi^3 n}{6m^2}+\frac{2\pi n(2(2n+2)^2+4)}{M}.
$$

Each term is a finite calculation with polynomial arithmetic and trees. A shortest path follows the simple arc between the marks in every projection tree. Counting crossings gives the estimate, with an error bound that holds through the minimum over exits and the supremum over root configurations. The paper gives a proof of the algorithm and a bit bound of $(nmM)^{O(n)}$. There is no general software implementation of this calculation here.

We use the same value as $W(n)$ in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1120.lean), including the Hausdorff length convention. **The sharp order of growth remains open.** The threshold and the effective value formula are preprint claims open to scrutiny. We make no claim of an accepted solution of the original problem.

## Note II · Two-sided estimates

The [second article](paper/banks.pdf) ([source](paper/banks.tex), [v1.1.0](https://github.com/juankysoriano/erdos-1120-escape/releases/tag/v1.1.0)) gives, for some absolute $\epsilon>0$ and all sufficiently large $n$,

$$
n^{1/10}\ll(n/\log n)^{58/577}\ll S_{\mathbb T}(n)\le S(n)\ll n^{1-1/\sqrt{2}-\epsilon}.
$$

**Following an inverse arc.** The two sides of the arc carry the same polynomial values in opposite orders. Matching values across the two sides gives short loops near the initial endpoint. The strict integral means estimate of [Binder, Ivrii, Prause and Smirnov](https://arxiv.org/abs/2610.23853v2) then yields an upper exponent strictly below $1-1/\sqrt 2$.

**Forcing a detour.** Theorem 2 transfers intrinsic distance in a Green level domain to the escape problem with every zero on the circle. An explicit two-frequency map is composed at successive scales. Random phases give both length gain and upper bounds on distortion as viewed from either side. The [exact numerical certificate](review/waves.py) uses rational intervals throughout. A [second check](review/moments.py) integrates polynomials by exact moments.

## Note I · Power bounds

The [earlier article](paper/escape.pdf) ([source](paper/escape.tex), [v1.0.0](https://github.com/juankysoriano/erdos-1120-escape/releases/tag/v1.0.0)) gives exponents $1/98$ and $1/2-\epsilon$. Its general injectivity estimate is separate from the improved escape bound in Note II.

**An upper bound with a power saving.** For any nonconstant polynomial $p$ of degree $n$, if $p$ is nonzero and injective on a measurable subset $A$ of the unit disk, then

$$
\int_A |p'/p|\,dA\ll n^{1/2-\epsilon}.
$$

In a putative near extremizer, interpolation forces root mass near the occupied squares of a fine grid. Relative entropy then selects an intermediate square on which both roots and selected area look uniformly distributed. After rescaling, the logarithmic derivative tends to zero on the selected set. Its distributional derivative rules out the uniform root density. Inverse branches of a rational function reduce escape to two applications of the polynomial estimate.

**A numerical lower exponent.** A conformal map with a lacunary derivative bends a thin rectangle inside the disk. Its long direction grows in length at a controlled rate. We discretize a positive density on an exterior contour to approximate the logarithm of a polynomial on the bent rectangle. The completed monic polynomial excludes three sides. A path must traverse the rectangle, even when repeated portions are counted only once.

## Context

[Pendyala](https://arxiv.org/abs/2606.19178) obtained lower and upper bounds of orders $\sqrt{\log n}$ and $n$. The November Plasma AI notes already give [a qualitative bound of $o(\sqrt n)$](https://github.com/plasma-ai/erdos/blob/5c555a89c6305fa110d3280c5e3561bfaff946da/wiki/theory/analysis/lemniscate_escape/L280_sub_square_root_escape/_index.md) and [growth by some positive power](https://github.com/plasma-ai/erdos/blob/5c555a89c6305fa110d3280c5e3561bfaff946da/wiki/theory/analysis/lemniscate_escape/L283_koch_channel_escape_power_bound/_index.md). See the [upper-bound notes](https://github.com/plasma-ai/erdos/blob/5c555a89c6305fa110d3280c5e3561bfaff946da/wiki/research/erdos_1120/inverse_fan_upper.md) for the stated power-saving target and the [lower-bound notes](https://github.com/plasma-ai/erdos/blob/5c555a89c6305fa110d3280c5e3561bfaff946da/wiki/research/erdos_1120/barrier_lower_route.md) for the earlier barrier and positive-charge approaches.

We do not give a numerical value for the strict gain in the integral means exponent. The first two notes do not give an injectivity estimate for unrestricted rational functions.

## Checks and limitations

Run from the root of a clean checkout with Python 3.10 or later and the pinned Lean and Mathlib dependencies.

~~~sh
python3 -I -S review/check.py
python3 -I -S review/waves.py
python3 -I -S review/moments.py
python3 -I -S review/scalar.py
python3 -I -S review/radial.py
python3 -I -S review/blocks.py
python3 -I -S review/check_radii.py
python3 -I -S review/check_angles.py
python3 -I -S review/tangent.py
python3 -I -S review/tangent_check.py
python3 -I -S review/pressure.py
python3 -I -S review/modes.py
python3 -I -S review/modes_check.py
lake exe cache get
lake build
python3 verify.py --fresh
~~~

The first thirteen commands use only the Python standard library. The suite checks the numerical estimates of Notes I and II, the finite coverage in Note III, the two length calculations in Note V, the two-counter example in Note VI and both calculations in the supplement. It audits [87 Lean declarations](lean/Audit.lean) and tests fifteen changes that should cause the corresponding proofs to fail. All six notes and the supplement rely on written arguments for the analysis and the final theorems.

## Contributions and citation

Juan Soriano initiated and directs the project. OpenAI Codex (GPT-6) developed and wrote the mathematical arguments, the formal proofs, the checks and the articles. Separate Codex work contributed to the proofs and internal review. There is no claim of human verification, external endorsement or priority. Dated references and corrections are welcome.

Please cite the [versioned release](https://github.com/juankysoriano/erdos-1120-escape/releases/tag/v1.5.0) with this contribution statement. The articles, TeX, figures and explanatory text are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The software is under [Apache-2.0](LICENSE). See [CITATION.cff](CITATION.cff) and [NOTICE](NOTICE).
