# Reproducing the checks

Use the repository root for the following commands. See [Note I](../paper/escape.pdf), [Note II](../paper/banks.pdf), [Note III](../paper/detour.pdf), [Note IV](../paper/exponent.pdf), [Note V](../paper/value.pdf), [Note VI](../paper/effective.pdf) and the [supplement](../paper/modes.pdf) for the full written arguments. The checks are deliberately limited to parts that can be replayed independently.

## Note VI · Bounding the growth of trees

~~~sh
python3 -I -S review/pressure.py
~~~

[Pressure.lean](../lean/Pressure.lean) treats the abstract weighted tree recursion of Section 4. In the formalization a choice includes any permitted prior decrease in the counters. Each child has its own index, even when two children have the same weight and destination.

- `graft` extends trees and gives supermultiplicativity at the origin.
- `root_bound` bounds the root value at every height using a positive nondecreasing function satisfying the inequalities.
- `sum_all` and `construct` build this function by summing a discounted series, using the ability to reach every state.
- `two_counters` gives the equivalence in the presence of a positive simultaneous unit step. A root bound $r^k$ at all heights corresponds to such a function for **every** $R>r$. The theorem `log_band` bounds the increment of its logarithm.

[pressure.py](pressure.py) checks the worked example of Section 77. The upper comparison covers all states by testing the active linear pieces. A two-step tree supplies the lower bound. The additional recursion through height 24 is a diagnostic.

**Written steps to review.** Start with the guide on page 2. Sections 5–9 use finite data to handle unbounded counters. Sections 10–28 extract a tree from a curve. Check both the exhaustion of impossible records (Sections 29–35) and the reconstruction from limiting records (Sections 36–56), particularly the simultaneous cutoff of Section 47. Sections 57–65 assemble the recovered pieces. Sections 66–76 give the lower search and the convergence statement. The algorithm for the number itself has explicit tests. The modulus of convergence uses an absolute comparison constant with no numerical evaluation here.

## Supplement · Two estimates for the same map

~~~sh
python3 -I -S review/modes.py
python3 -I -S review/modes_check.py
~~~

The two files implement the same input tables and angular comparison in Sections 2 and 12–14. They use distinct arithmetic, gain bounds and horizontal integration methods.

1. [modes.py](modes.py) uses intervals at scale $10^{-24}$, half angles, a polynomial for the logarithm and exact integration of rational functions against secant bounds. The energy is below $5.722225069861$.
2. [modes_check.py](modes_check.py) uses balls at scale $2^{-108}$, Taylor enclosures for the angular nodes, four disjoint exterior root disks and a positive quadrature rule on 127 nodes with a Taylor remainder. The energy is below $5.722038111487$.

Both give gain above $0.8212459$. When checking the angular comparison, apply the Chebyshev factor to the entire nonnegative energy before expanding into mixed terms. A signed term need not satisfy the same comparison on its own.

[Trial.lean](../lean/Trial.lean) proves local algebraic identities for the quadratic form, determinant, secants and signed moments, and checks scalar margins. Its theorem `signed_rate` deduces the eventual lower bound from the implication

$$
C(k+1)e^{5.7223k}\le n\quad\Longrightarrow\quad F(n)\ge c\,e^{0.82124k}
$$

for all large $k$ and every degree $n$, with $c,C>0$. No monotonicity of $F$ is required. Sections 1–11 supply the analytic argument, including the two sides of the arc, averaging, the barrier and the Fourier reduction. These steps and the quadrature justifications require written review. The computations alone do not prove the lower bound.

## Note V · Two certificates of the same length

~~~sh
python3 -I -S review/tangent.py
python3 -I -S review/tangent_check.py
~~~

Both programs use the Python standard library. The geometric proof in Sections 17–18 identifies the minimizing tangent and the lower bound for every competing path. The two programs check the inequalities used in that argument and enclose the length of the proposed minimizer.

1. [tangent.py](tangent.py) expands the bivariate polynomial and uses exact Bernstein coefficients along the barrier and the final segment. The zero coefficients on the segment follow from the endpoint and tangency identities. The program brackets the contact height and solves the implicit equation by formal power series. It integrates the arc to degree 44 with a Cauchy bound for the tail and certifies the 40-decimal truncation.
2. [tangent_check.py](tangent_check.py) starts from the coefficients of the complex sextic. Horner evaluation gives the function, gradient and Hessian. Interval subdivision checks the segment, using derivatives at both ends. Newton iterations only suggest brackets. Integer intervals with outward rounding verify the signs, enclose all 72 Gauss–Legendre nodes and their weights, and certify the 120-decimal truncation. Exactness through degree 143 and positivity bound the quadrature error by twice the length of the integration interval times a uniform Taylor remainder bound.

[Critical.lean](../lean/Critical.lean) verifies four parts of the general argument.

- `critical_certificate` gives positive active weights with distinct indices and the dimension bound.
- `critical_arc` proves constancy along a differentiable arc satisfying the active equalities and derivative conditions.
- `forward_mean` and `derivative_size` verify the mean value formula and bound used at each finite spacing.
- `value_error` transfers uniform error through the supremum of infima.

The geometric reduction and compactification, the use of integration and o-minimality, the construction of the cells and the bit analysis require written review. In Sections 13–14 the long base condition must stay at the parent when a short root description is passed to the next level. There is no implementation of the general precision algorithm in this release.

## Note IV · A conditional limit theorem

[Exponent.lean](../lean/Exponent.lean) proves a theorem about three real-valued sequences of logarithmic rates. In the application these come from harmonic escape, monic polynomials and monic polynomials with unit-circle roots. The input is the comparison in Section 1 and the existence, at each sufficiently good parent degree, of the estimates on cost and length in Sections 32–33. Section 35 gives the dictionary between the symbols and the code.

- `lower_rate` passes from one repeated example to eventual strict lower bounds for every smaller rate.
- `common_limit` takes the supremum of all simultaneous eventual lower bounds and proves convergence.
- `parent_loss` bounds the loss in converting from the degree of the parent to that of a repeated example.
- `exponent` combines these steps. It gives the same limit for all three sequences and the one-sided error for the first two.

The hypotheses about the comparison, charts, repetition and polynomial construction are not machine checked. In particular a mathematical review should check the two graph scales in Sections 13–19, the range and normalization of the inserted charts in Sections 20–25, and the normal derivative jumps and weighted estimates in Sections 26–31.

## Note III · Exact finite coverage

~~~sh
python3 -I -S review/scalar.py
python3 -I -S review/radial.py
python3 -I -S review/blocks.py
python3 -I -S review/check_radii.py
python3 -I -S review/check_angles.py
~~~

[scalar.py](scalar.py) checks the scalar estimates by exact rational arithmetic. It converts polynomials of degree at most ten to Bernstein coefficients using eleven interpolation values and subdivides if necessary. It checks the trigonometric constants with Taylor bounds and rational bounds on $\pi$. The sextic example is also checked in Lean.

[radial.py](radial.py) works with integer enclosures over closed boxes of real inputs. It covers ordered root moduli for the small-product case, including 2,647 leaves for quintics with second radius at most $0.83$. For the large-product case the program covers four angular coordinates after fixing one root by rotation. There are 576 leaves for $[0.805,0.95]$ and 5,053 leaves for $[0.95,1]$, including boxes excluded by the ordering or gap conditions. Every angular interval represents a continuum. Trial directions are used to find a certificate valid over an entire box. An unresolved box is a failure.

[blocks.py](blocks.py) constructs the six rational polynomials of Section 2, transforms the squared modulus on four angular intervals to the Bernstein basis and verifies all 24 displayed integer margins. It checks the perturbation and excess constants for the uniform gap.

[check_radii.py](check_radii.py) and [check_angles.py](check_angles.py) were written separately within the project to cross-check the quintic proof. They use the same mathematical reduction. The first uses exact rational boxes and a different traversal, including 2,007 leaves for degree five. The second starts from a small-angle enclosure with 27 double-angle steps. It uses prefix sums of monomial coefficients to bound polynomials by summation by parts on binary subintervals. Its angular cover has 446 and 1,129 leaves in the two ranges. These scripts provide a check against programming and rounding errors. They cannot detect every possible error in the shared mathematical argument.

Sections 3–9 justify the bounds and the reduction to these boxes, including the case of four large roots, the convex decomposition and the nearly regular pentagons. When auditing a change, compare the code to the printed formulas as well as rerunning the programs. The reduction and the general integer algorithm of Sections 10–16 are written proofs. Section 17 gives exact small cases for the latter.

## Notes I and II · Exact scalar comparisons

~~~sh
python3 -I -S review/check.py
python3 -I -S review/waves.py
python3 -I -S review/moments.py
~~~

[check.py](check.py) uses rational arithmetic from the Python standard library. The function $g(t)=t e^{-t}$ increases up to one and decreases thereafter. On each of the 650 intervals in equation (13) the script takes the appropriate endpoint or the peak for each of the three middle terms. It uses the degree-16 lower Taylor bound for the exponential and rational upper bounds on both tails. It checks the largest enclosure and its location.

The script also checks that a smaller envelope of $11/25$ fails using just four terms at $x=61/50$. It checks the conversion to dilatation four, the first three Bessel terms, and the two exact integer comparisons putting the displayed exponent strictly between $1/98$ and $1/97$.

[waves.py](waves.py) checks the finite bounds in Sections 15–17 of Note II. It uses exact fractions, Taylor series with explicit remainder bounds, and integer square roots rounded outwards at each half-angle step. On each of the four strips it samples both ends and three equally spaced interior points. Each angular mean uses 128 equally spaced angles by symmetry, so 65 distinct cosine values suffice. Shared endpoints are checked twice with their respective one-sided derivatives.

The program bounds $J$ and $E_2$ at the samples and checks the margins in the Bernstein step. It verifies all twenty entries of the chord table, the upper bound $5.743$ for the sum of its weighted integrals, and the logarithmic gain at the center. The use of Bernstein's inequality, exactness for low trigonometric degrees, and the analytic interpretation of the entries are written arguments.

[moments.py](moments.py) checks the table a second way. This calculation uses integer intervals at precision $10^{-120}$, with outward rounding. It encloses the hyperbolic functions by their own power series. It bounds $J,E_2$ through polynomial Bernstein coefficients on 32 subintervals of $[-1,1]$ in the variable $z=\cos y$. For a polynomial of degree $d$ whose local power coefficients on a rescaled unit interval are $c_i$, coefficient $k$ in the Bernstein basis is $\sum_{i\le k} c_i\binom{k}{i}/\binom{d}{i}$. The basis is nonnegative and sums to one. The script integrates the geometric polynomial $R$ with even moments $\binom{2i}{i}/4^i$ and odd moments zero. It also checks the sum of the printed chords by the alternating logarithm series.

## Lean

The toolchain is [Lean 4.34.1](../lean-toolchain), with the Mathlib revision and transitive dependencies pinned in [lake-manifest.json](../lake-manifest.json). With Lean and Lake on the path, a clean installation can use

~~~sh
lake exe cache get
lake build
python3 verify.py --fresh
~~~

The last command reruns all thirteen scripts, audits [87 declarations](../lean/Audit.lean), checks fifteen negative controls and replays the audit module with its dependencies in a fresh kernel. See the [saved output](../evidence/replay.txt).

- [Entropy.lean](../lean/Entropy.lean) treats two probability laws on a finite tree with four children at each split. The support hypothesis is one-sided and zero probabilities are allowed. The file proves the scalar Hellinger lower bound for relative entropy, the absolute log estimate, the chain identity from the leaf masses, and the expected variation estimate in Section 5. The theorem covers trees with leaves at different depths.
- [Windows.lean](../lean/Windows.lean) defines maximum excess over the initial segments of a finite list. It proves attainment, the equivalence with a violating prefix, and the count bound for all bad starting positions in Section 6. Apply it also to the reversed list.
- [Rates.lean](../lean/Rates.lean) checks selected exponent comparisons, the conversion from the assumed envelope to the derivative and dilatation bounds, the three-term value and the strict power comparison for the lower bound. The numerical envelope itself is checked in Python.
- [Banks.lean](../lean/Banks.lean) checks the parameter choice in Note II and the existence of exponents that allow summation and absorption of a logarithm. Its diameter estimate uses square roots of areas as inputs and proves a finite telescoping version of the sum in Section 8, conditional on the loop inequalities. It checks the quartic implication, sampling margins, geometric error bound, transfer via an exact mean, convexity of the squared affine ratio, and the final rational exponent comparison.
- [Sextic.lean](../lean/Sextic.lean) checks that the example in Section 2 of Note III is monic of degree six and that its roots are on the unit circle. It proves the failure of every radius via a squared modulus margin of at least one ten-millionth at one of three points. It does not formalize the deduction about the length.

The first three mutations reduce the coefficient of terminal entropy in the variation bound, double the left side in the maximal inequality, and ask for the larger exponent $1/97$. Two further controls divide the diameter bound by four and increase the quartic gain threshold to $1.80$. The sixth increases the squared modulus margin in Note III to one tenth. Controls seven and eight halve the parent loss in Note IV and reverse the sign of the allowed upper error. Controls nine through eleven reduce the dimension bound by one, omit the forward difference factor and halve the allowed uniform error. The last four double the graft bound, increase the discounted slack by one, reverse the second moment correction and round the claimed exponent up to $0.144$. All fifteen are run on temporary copies, after compiling the unchanged sources. The verifier expects Lean to reject the modified proof in each case.

**Scope.** The main results of all six notes and the supplement depend on the written proofs. In particular, the local mass argument, the passage to a limiting Cauchy transform, the quasiconformal extension, the contour approximation and the geometry of the crossing are written proofs. In Note II, particular care is needed with the uniform constant in Section 1, the matched crosscuts in Sections 6–8, the buffer and logarithmic discretization in Sections 10–12, and the two boundary charts in Sections 19–21.

## Articles

From the repository root with Tectonic and the TeX Gyre Pagella fonts available,

~~~sh
SOURCE_DATE_EPOCH=1797724800 tectonic --untrusted paper/escape.tex
SOURCE_DATE_EPOCH=1797724800 tectonic --untrusted paper/banks.tex
SOURCE_DATE_EPOCH=1797811200 tectonic --untrusted paper/detour.tex
SOURCE_DATE_EPOCH=1797811200 tectonic --untrusted paper/exponent.tex
SOURCE_DATE_EPOCH=1797811200 tectonic --untrusted paper/value.tex
SOURCE_DATE_EPOCH=1797811200 tectonic --untrusted paper/effective.tex
SOURCE_DATE_EPOCH=1797811200 tectonic --untrusted paper/modes.tex
~~~

The title, theorem statements, attribution and verification scope are in [escape.tex](../paper/escape.tex), [banks.tex](../paper/banks.tex), [detour.tex](../paper/detour.tex), [exponent.tex](../paper/exponent.tex), [value.tex](../paper/value.tex), [effective.tex](../paper/effective.tex) and [modes.tex](../paper/modes.tex). The [layout](../paper/layout.tex) is separate. A local rebuild with the same TeX resources reproduced all seven PDFs byte for byte. Different TeX distributions may produce different binary output.

The fifth article uses the supplied [detour figure](../paper/detour-figure.pdf) and the supplement uses the [bent arcs](../paper/modes-figure.pdf). To redraw both locally with Python and librsvg, use the commands below. The drawings are illustrative. Rendering depends on installed fonts.

~~~sh
python3 -I -S review/figure.py
SOURCE_DATE_EPOCH=1797811200 rsvg-convert -f pdf1.5 -o paper/detour-figure.pdf review/detour.svg
python3 -I -S review/draw_modes.py
SOURCE_DATE_EPOCH=1797811200 rsvg-convert -f pdf1.5 -o paper/modes-figure.pdf review/modes.svg
~~~
