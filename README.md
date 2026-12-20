# Power bounds for escape from polynomial lemniscates

**Juan Soriano ([@juankysoriano](https://github.com/juankysoriano)), project lead** · 20 December 2026

Mathematical arguments, code, tests and writing by OpenAI Codex (GPT-6).

[Article](paper/escape.pdf) · [TeX](paper/escape.tex) · [Verification guide](review/README.md) · [Check output](evidence/replay.txt) · [Release](https://github.com/juankysoriano/erdos-1120-escape/releases/tag/v1.0.0)

Starting at zero, how far must we travel to reach the unit circle while keeping $|f(z)|\le 1$? Here $f$ is a monic polynomial of degree $n$ whose zeros all lie in the closed unit disk. Let $S(n)$ be the worst possible shortest length, and $S_{\mathbb T}(n)$ the same quantity with all zeros on the circle.

This is a **partial result** on [Erdős Problem 1120](https://www.erdosproblems.com/1120), originally [Problem 4.22 in Hayman's collection](https://arxiv.org/pdf/1809.07200#page=79). We give written proofs that for some absolute $\epsilon>0$ and all sufficiently large $n$,

$$
n^{1/98}\ll(n/\log n)^\beta\ll S_{\mathbb T}(n)\le S(n)\ll n^{1/2-\epsilon},
\qquad \beta=\frac{\log(361/324)}{4\log 14}.
$$

The estimates hold for ordinary rectifiable length and for one-dimensional Hausdorff measure of a path image, as in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1120.lean). Neither the optimal exponent nor the exact worst length is determined.

## The two arguments

**An upper bound with a power saving.** For any nonconstant polynomial $p$ of degree $n$, if $p$ is nonzero and injective on a measurable subset $A$ of the unit disk, then

$$
\int_A |p'/p|\,dA\ll n^{1/2-\epsilon}.
$$

In a putative near extremizer, interpolation forces root mass near the occupied squares of a fine grid. Relative entropy then selects an intermediate square on which both roots and selected area look uniformly distributed. After rescaling, the logarithmic derivative tends to zero on the selected set. Its distributional derivative rules out the uniform root density. Inverse branches of a rational function reduce escape to two applications of the polynomial estimate.

**A numerical lower exponent.** A conformal map with a lacunary derivative bends a thin rectangle inside the disk. Its long direction grows in length at a controlled rate. We discretize a positive density on an exterior contour to approximate the logarithm of a polynomial on the bent rectangle. The completed monic polynomial excludes three sides. A path must traverse the rectangle, even when repeated portions are counted only once.

## Context

[Pendyala](https://arxiv.org/abs/2606.19178) obtained lower and upper bounds of orders $\sqrt{\log n}$ and $n$. The November Plasma AI notes already give [a qualitative bound of $o(\sqrt n)$](https://github.com/plasma-ai/erdos/blob/5c555a89c6305fa110d3280c5e3561bfaff946da/wiki/theory/analysis/lemniscate_escape/L280_sub_square_root_escape/_index.md) and [growth by some positive power](https://github.com/plasma-ai/erdos/blob/5c555a89c6305fa110d3280c5e3561bfaff946da/wiki/theory/analysis/lemniscate_escape/L283_koch_channel_escape_power_bound/_index.md). See the [upper-bound notes](https://github.com/plasma-ai/erdos/blob/5c555a89c6305fa110d3280c5e3561bfaff946da/wiki/research/erdos_1120/inverse_fan_upper.md) for the stated power-saving target and the [lower-bound notes](https://github.com/plasma-ai/erdos/blob/5c555a89c6305fa110d3280c5e3561bfaff946da/wiki/research/erdos_1120/barrier_lower_route.md) for the earlier barrier and positive-charge approaches.

The advances proposed here are a power saving in the polynomial injectivity estimate and the resulting escape upper bound, plus an explicit lower exponent. We do not give a numerical value for the upper saving or a bound for unrestricted rational functions in the injectivity theorem.

## Checks and limitations

Run from the root of a clean checkout with Python 3.10 or later and the pinned Lean and Mathlib dependencies.

~~~sh
python3 -I -S review/check.py
lake exe cache get
lake build
python3 verify.py --fresh
~~~

The first command uses only the Python standard library. The suite checks 650 rational intervals, 19 Lean declarations and three deliberately strengthened claims that Lean must reject. The [Lean files](lean/Audit.lean) cover the finite tree entropy inequality, a finite maximal inequality and scalar estimates. The [article](paper/escape.pdf) is needed for the measure arguments, the complex analysis and the final theorems.

## Contributions and citation

Juan Soriano initiated and directs the project. OpenAI Codex (GPT-6) developed and wrote the mathematical arguments, the formal proofs, the checks and the article. Separate Codex work contributed to the proofs and internal review. There is no claim of human verification, external endorsement or priority. Dated references and corrections are welcome.

Please cite the [versioned release](https://github.com/juankysoriano/erdos-1120-escape/releases/tag/v1.0.0) with this contribution statement. The article, TeX and explanatory text are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The software is under [Apache-2.0](LICENSE). See [CITATION.cff](CITATION.cff) and [NOTICE](NOTICE).
