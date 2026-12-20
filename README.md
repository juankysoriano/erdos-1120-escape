# Two-sided estimates for escape from polynomial lemniscates

**Juan Soriano ([@juankysoriano](https://github.com/juankysoriano)), project lead** · 20 December 2026

Mathematical arguments, code, tests and writing by OpenAI Codex (GPT-6).

[Note II](paper/banks.pdf) · [TeX](paper/banks.tex) · [Note I](paper/escape.pdf) · [Verification guide](review/README.md) · [Check output](evidence/replay.txt) · [Release](https://github.com/juankysoriano/erdos-1120-escape/releases/tag/v1.1.0)

Starting at zero, how far must we travel to reach the unit circle while keeping $|f(z)|\le 1$? Here $f$ is a monic polynomial of degree $n$ whose zeros all lie in the closed unit disk. Let $S(n)$ be the worst possible shortest length, and $S_{\mathbb T}(n)$ the same quantity with all zeros on the circle.

This is a **partial result** on [Erdős Problem 1120](https://www.erdosproblems.com/1120), originally [Problem 4.22 in Hayman's collection](https://arxiv.org/pdf/1809.07200#page=79). We give written proofs that for some absolute $\epsilon>0$ and all sufficiently large $n$,

$$
n^{1/10}\ll(n/\log n)^{58/577}\ll S_{\mathbb T}(n)\le S(n)\ll n^{1-1/\sqrt{2}-\epsilon}.
$$

The estimates hold for ordinary rectifiable length and for one-dimensional Hausdorff measure of a path image, as in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1120.lean). Neither the optimal exponent nor the exact worst length is determined.

## Note II · Two-sided estimates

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

We do not give a numerical value for the strict gain in the integral means exponent. Neither article gives an injectivity estimate for unrestricted rational functions.

## Checks and limitations

Run from the root of a clean checkout with Python 3.10 or later and the pinned Lean and Mathlib dependencies.

~~~sh
python3 -I -S review/check.py
python3 -I -S review/waves.py
python3 -I -S review/moments.py
lake exe cache get
lake build
python3 verify.py --fresh
~~~

The first three commands use only the Python standard library. The suite checks 650 rational intervals in Note I and 20 sets of angular samples in Note II. It audits 29 Lean declarations and tests five strengthened statements that the corresponding proofs must fail to establish. The [Lean files](lean/Audit.lean) cover selected inequalities, including the summation over scales and the quartic comparison. Both articles rely on written arguments for the analysis and the final theorems.

## Contributions and citation

Juan Soriano initiated and directs the project. OpenAI Codex (GPT-6) developed and wrote the mathematical arguments, the formal proofs, the checks and the articles. Separate Codex work contributed to the proofs and internal review. There is no claim of human verification, external endorsement or priority. Dated references and corrections are welcome.

Please cite the [versioned release](https://github.com/juankysoriano/erdos-1120-escape/releases/tag/v1.1.0) with this contribution statement. The articles, TeX and explanatory text are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The software is under [Apache-2.0](LICENSE). See [CITATION.cff](CITATION.cff) and [NOTICE](NOTICE).
