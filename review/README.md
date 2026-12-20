# Reproducing the checks

Use the repository root for the following commands. The [article](../paper/escape.pdf) gives the full written argument. The checks are deliberately limited to parts that can be replayed independently.

## Exact scalar comparisons

~~~sh
python3 -I -S review/check.py
~~~

[check.py](check.py) uses rational arithmetic from the Python standard library. The function $g(t)=t e^{-t}$ increases up to one and decreases thereafter. On each of the 650 intervals in equation (13) the script takes the appropriate endpoint or the peak for each of the three middle terms. It uses the degree-16 lower Taylor bound for the exponential and rational upper bounds on both tails. It checks the largest enclosure and its location.

The script also checks that a smaller envelope of $11/25$ fails using just four terms at $x=61/50$. It checks the conversion to dilatation four, the first three Bessel terms, and the two exact integer comparisons putting the displayed exponent strictly between $1/98$ and $1/97$.

## Lean

The toolchain is [Lean 4.34.1](../lean-toolchain), with the Mathlib revision and transitive dependencies pinned in [lake-manifest.json](../lake-manifest.json). With Lean and Lake on the path, a clean installation can use

~~~sh
lake exe cache get
lake build
python3 verify.py --fresh
~~~

The last command reruns the scalar check, audits [19 declarations](../lean/Audit.lean), checks three negative controls and replays the audit module with its dependencies in a fresh kernel. See the [saved output](../evidence/replay.txt).

- [Entropy.lean](../lean/Entropy.lean) treats two probability laws on a finite tree with four children at each split. The support hypothesis is one-sided and zero probabilities are allowed. The file proves the scalar Hellinger lower bound for relative entropy, the absolute log estimate, the chain identity from the leaf masses, and the expected variation estimate in Section 5. The theorem covers trees with leaves at different depths.
- [Windows.lean](../lean/Windows.lean) defines maximum excess over the initial segments of a finite list. It proves attainment, the equivalence with a violating prefix, and the count bound for all bad starting positions in Section 6. Apply it also to the reversed list.
- [Rates.lean](../lean/Rates.lean) checks selected exponent comparisons, the conversion from the assumed envelope to the derivative and dilatation bounds, the three-term value and the strict power comparison for the lower bound. The numerical envelope itself is checked in Python.

The three mutations reduce the coefficient of terminal entropy in the variation bound, double the left side in the maximal inequality, and ask for the larger exponent $1/97$. They are run on temporary copies, after compiling the unchanged sources. The verifier expects Lean to reject the modified proof in each case.

**Scope.** These files do not formalize Theorem 1 or Theorem 2. In particular, the local mass argument, the passage to a limiting Cauchy transform, the quasiconformal extension, the contour approximation and the geometry of the crossing are written proofs. Sections 3, 6–8, 11–12 and 13.1 are important places to check.

## Article

From the repository root with Tectonic and the TeX Gyre Pagella fonts available,

~~~sh
SOURCE_DATE_EPOCH=1797724800 tectonic --untrusted paper/escape.tex
~~~

The title, theorem statements, attribution and verification scope are in [escape.tex](../paper/escape.tex). The [layout](../paper/layout.tex) is separate. A local rebuild with the same TeX resources reproduced the PDF byte for byte. Different TeX distributions may produce different binary output.
