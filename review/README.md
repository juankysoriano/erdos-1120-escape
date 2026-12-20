# Reproducing the checks

Use the repository root for the following commands. See [Note I](../paper/escape.pdf) and [Note II](../paper/banks.pdf) for the full written arguments. The checks are deliberately limited to parts that can be replayed independently.

## Exact scalar comparisons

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

The last command reruns all three scripts, audits [29 declarations](../lean/Audit.lean), checks five negative controls and replays the audit module with its dependencies in a fresh kernel. See the [saved output](../evidence/replay.txt).

- [Entropy.lean](../lean/Entropy.lean) treats two probability laws on a finite tree with four children at each split. The support hypothesis is one-sided and zero probabilities are allowed. The file proves the scalar Hellinger lower bound for relative entropy, the absolute log estimate, the chain identity from the leaf masses, and the expected variation estimate in Section 5. The theorem covers trees with leaves at different depths.
- [Windows.lean](../lean/Windows.lean) defines maximum excess over the initial segments of a finite list. It proves attainment, the equivalence with a violating prefix, and the count bound for all bad starting positions in Section 6. Apply it also to the reversed list.
- [Rates.lean](../lean/Rates.lean) checks selected exponent comparisons, the conversion from the assumed envelope to the derivative and dilatation bounds, the three-term value and the strict power comparison for the lower bound. The numerical envelope itself is checked in Python.
- [Banks.lean](../lean/Banks.lean) checks the parameter choice in Note II and the existence of exponents that allow summation and absorption of a logarithm. Its diameter estimate uses square roots of areas as inputs and proves a finite telescoping version of the sum in Section 8, conditional on the loop inequalities. It checks the quartic implication, sampling margins, geometric error bound, transfer via an exact mean, convexity of the squared affine ratio, and the final rational exponent comparison.

The first three mutations reduce the coefficient of terminal entropy in the variation bound, double the left side in the maximal inequality, and ask for the larger exponent $1/97$. Two further controls divide the diameter bound by four and increase the quartic gain threshold to $1.80$. All five are run on temporary copies, after compiling the unchanged sources. The verifier expects Lean to reject the modified proof in each case.

**Scope.** The main results of both notes depend on the written proofs. In particular, the local mass argument, the passage to a limiting Cauchy transform, the quasiconformal extension, the contour approximation and the geometry of the crossing are written proofs. In Note II, particular care is needed with the uniform constant in Section 1, the matched crosscuts in Sections 6–8, the buffer and logarithmic discretization in Sections 10–12, and the two boundary charts in Sections 19–21.

## Articles

From the repository root with Tectonic and the TeX Gyre Pagella fonts available,

~~~sh
SOURCE_DATE_EPOCH=1797724800 tectonic --untrusted paper/escape.tex
SOURCE_DATE_EPOCH=1797724800 tectonic --untrusted paper/banks.tex
~~~

The title, theorem statements, attribution and verification scope are in [escape.tex](../paper/escape.tex) and [banks.tex](../paper/banks.tex). The [layout](../paper/layout.tex) is separate. A local rebuild with the same TeX resources reproduced both PDFs byte for byte. Different TeX distributions may produce different binary output.
