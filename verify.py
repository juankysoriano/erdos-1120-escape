"""Reproduce the exact arithmetic and Lean checks in Notes I through VI."""
# Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
# Project led by Juan Soriano. Mathematics and code by OpenAI Codex (GPT-6).

import argparse
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
AUDITS = {
    "Audit": {
        "Escape.hellinger",
        "Escape.scalar",
        "Escape.one_split",
        "Escape.Tree.log_step",
        "Escape.Tree.chain",
        "Escape.Tree.total_cost",
        "Escape.Tree.entropy_variation",
        "Escape.excess_nonneg",
        "Escape.excess_prefix",
        "Escape.excess_attained",
        "Escape.excessive_iff",
        "Escape.maximal_budget",
        "Escape.maximal",
        "Escape.bessel_three",
        "Escape.dilatation",
        "Escape.strict_power",
        "Escape.rate",
        "Escape.local_gap",
        "Escape.growth_gap",
        "Escape.Banks.parameter",
        "Escape.Banks.choose_exponents",
        "Escape.Banks.diameter_step",
        "Escape.Banks.diameter_sum",
        "Escape.Banks.sample_margins",
        "Escape.Banks.convex_ratio",
        "Escape.Banks.transfer",
        "Escape.Banks.wave_rate",
        "Escape.Banks.quartic_gain",
        "Escape.Banks.quadrature_error",
        "Escape.Radial.quad_spec",
        "Escape.Radial.sextic_spec",
        "Escape.Radial.quad_roots",
        "Escape.Radial.sextic_roots",
        "Escape.Radial.quad_part",
        "Escape.Radial.sextic_value",
        "Escape.Radial.segment1",
        "Escape.Radial.segment2",
        "Escape.Radial.segment3",
        "Escape.Radial.segment4",
        "Escape.Radial.obstruction",
        "Escape.Radial.no_safe_radius",
        "Escape.Exponent.lower_rate",
        "Escape.Exponent.common_limit",
        "Escape.Exponent.parent_loss",
        "Escape.Exponent.exponent",
        "Escape.Critical.forward_bound",
        "Escape.Critical.forward_deriv",
        "Escape.Critical.forward_mean",
        "Escape.Critical.derivative_size",
        "Escape.Critical.strict_direction",
        "Escape.Critical.increases",
        "Escape.Critical.active_hull",
        "Escape.Critical.critical_certificate",
        "Escape.Critical.critical_arc",
        "Escape.Critical.upper_transfer",
        "Escape.Critical.value_error",
        "Escape.Pressure.System.step",
        "Escape.Pressure.System.upper",
        "Escape.Pressure.System.value_mono",
        "Escape.Pressure.System.nonneg",
        "Escape.Pressure.System.score_mono",
        "Escape.Pressure.System.score_smul",
        "Escape.Pressure.System.graft",
        "Escape.Pressure.System.certificate_bound",
        "Escape.Pressure.System.root_bound",
        "Escape.Pressure.System.lift_steps",
        "Escape.Pressure.System.discounted_nonneg",
        "Escape.Pressure.System.discounted_lift",
        "Escape.Pressure.System.sum_all",
        "Escape.Pressure.System.potential_lift",
        "Escape.Pressure.System.potential_gap",
        "Escape.Pressure.System.construct",
        "Escape.Pressure.System.characterize",
        "Escape.Pressure.System.bump_iter",
        "Escape.Pressure.System.reach_both",
        "Escape.Pressure.System.two_counters",
        "Escape.Pressure.System.log_band",
        "Escape.Trial.cofactor",
        "Escape.Trial.jacobian",
        "Escape.Trial.secant",
        "Escape.Trial.moments",
        "Escape.Trial.mixed",
        "Escape.Trial.angular_bound",
        "Escape.Trial.margins",
        "Escape.Trial.log_cost",
        "Escape.Trial.degree",
        "Escape.Trial.signed_rate",
    }
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run(args, cwd=ROOT, success=True):
    p = subprocess.run(
        args, cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT
    )
    if success and p.returncode != 0:
        raise SystemExit(p.stdout)
    return p


def check_lean():
    for path in (ROOT / "lean").rglob("*.lean"):
        if re.search(
            r"\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by)\b",
            path.read_text(),
        ):
            raise SystemExit(f"Review forbidden token in {path.name}")
    for module, claims in AUDITS.items():
        log = run(["lake", "env", "lean", f"lean/{module}.lean"]).stdout
        print(log.strip())
        reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
        if {t for t, _ in reports} != claims or len(reports) != len(claims):
            raise SystemExit("Unexpected audit roster")
        for decl, axioms in reports:
            if set(x.strip() for x in axioms.split(",")) - AXIOMS:
                raise SystemExit(f"Unexpected axiom in {decl}")
        print(
            f"PASS  all {len(claims)} declarations from {module} use standard axioms only"
        )


def controls():
    cases = [
        (
            "Entropy",
            "(t+1) * T.leaves 1 1",
            "t * T.leaves 1 1",
            "reducing the coefficient on terminal entropy",
        ),
        (
            "Windows",
            "t * (badStarts t xs : ℝ) ≤ xs.sum",
            "2*t * (badStarts t xs : ℝ) ≤ xs.sum",
            "doubling the maximal inequality",
        ),
        (
            "Rates",
            "(1:ℝ)/98 < log",
            "(1:ℝ)/97 < log",
            "claiming an exponent of 1/97",
        ),
        (
            "Banks",
            "d ≤ (1+C*(1+2*K))*(x-y)",
            "d ≤ (1+C*(1+2*K))*(x-y)/4",
            "dividing the loop estimate by four",
        ),
        (
            "Banks",
            "179/100 < (7/20)/r",
            "180/100 < (7/20)/r",
            "increasing the gain threshold from 1.79 to 1.80",
        ),
        (
            "Sextic",
            "1 + 1/10000000 ≤ ‖sextic.eval",
            "1 + 1/10 ≤ ‖sextic.eval",
            "raising the squared modulus margin from one ten-millionth to a tenth",
        ),
        (
            "Exponent",
            "h - 4 * δ ≤ (g - δ * d) / d",
            "h - 2 * δ ≤ (g - δ * d) / d",
            "halving the permitted loss for one parent",
        ),
        (
            "Exponent",
            "0 ≤ a ∧ Tendsto h atTop (𝓝 a) ∧ Tendsto s atTop (𝓝 a) ∧\n"
            "      Tendsto t atTop (𝓝 a) ∧ ∀ᶠ n in atTop, h n ≤ a + e n",
            "0 ≤ a ∧ Tendsto h atTop (𝓝 a) ∧ Tendsto s atTop (𝓝 a) ∧\n"
            "      Tendsto t atTop (𝓝 a) ∧ ∀ᶠ n in atTop, h n ≤ a - e n",
            "reversing the sign of the parent error",
        ),
        (
            "Critical",
            "m ≤ Module.finrank ℝ E + 1 ∧ Function.Injective j",
            "m ≤ Module.finrank ℝ E ∧ Function.Injective j",
            "removing one active index from the dimension bound",
        ),
        (
            "Critical",
            "|f k z| ≤ 2^k / h^k",
            "|f k z| ≤ 1^k / h^k",
            "dropping the forward difference factor",
        ),
        (
            "Critical",
            "|value D - value G| ≤ ε",
            "|value D - value G| ≤ ε/2",
            "halving the uniform error after both optimizations",
        ),
        (
            "Pressure",
            "M.value l ⊥ * M.value k q ≤ M.value (k+l) q",
            "2 * M.value l ⊥ * M.value k q ≤ M.value (k+l) q",
            "doubling the tree graft lower bound",
        ),
        (
            "Pressure",
            "M.score a (M.potential R) ≤ R * (M.potential R q - 1)",
            "M.score a (M.potential R) ≤ R * (M.potential R q - 2)",
            "claiming an extra unit of discounted slack",
        ),
        (
            "Trial",
            "h*((v+t*h)*(V+T*h) + t*T*h^2)",
            "h*((v+t*h)*(V+T*h) - t*T*h^2)",
            "reversing the second exponential moment correction",
        ),
        (
            "Trial",
            "((287:ℝ)/2000) ≤ F n",
            "((288:ℝ)/2000) ≤ F n",
            "rounding the lower exponent up to 0.144",
        ),
    ]
    checked = set()
    with tempfile.TemporaryDirectory() as d:
        for name, old, new, label in cases:
            source = (ROOT / "lean" / f"{name}.lean").read_text()
            if source.count(old) != 1:
                raise SystemExit("Control no longer applies")
            file = Path(d) / f"{name}Check.lean"
            if name not in checked:
                file.write_text(source)
                run(["lake", "env", "lean", str(file)])
                checked.add(name)
            file.write_text(source.replace(old, new))
            p = run(["lake", "env", "lean", str(file)], success=False)
            if (
                p.returncode == 0
                or "error:" not in p.stdout
                or any(
                    s in p.stdout.lower()
                    for s in (
                        "unknown module",
                        "unknown identifier",
                        "timeout",
                        "unexpected token",
                    )
                )
            ):
                raise SystemExit(f"Control failed for {name}")
            print(f"PASS  Lean rejected {label}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--fresh", action="store_true", help="run leanchecker on the audit module"
    )
    args = parser.parse_args()
    print(run([sys.executable, "-I", "-S", "review/check.py"]).stdout.strip())
    print(run([sys.executable, "-I", "-S", "review/waves.py"]).stdout.strip())
    print(run([sys.executable, "-I", "-S", "review/moments.py"]).stdout.strip())
    print(run([sys.executable, "-I", "-S", "review/scalar.py"]).stdout.strip())
    print(run([sys.executable, "-I", "-S", "review/radial.py"]).stdout.strip())
    print(run([sys.executable, "-I", "-S", "review/blocks.py"]).stdout.strip())
    print(run([sys.executable, "-I", "-S", "review/check_radii.py"]).stdout.strip())
    print(run([sys.executable, "-I", "-S", "review/check_angles.py"]).stdout.strip())
    print(run([sys.executable, "-I", "-S", "review/tangent.py"]).stdout.strip())
    print(run([sys.executable, "-I", "-S", "review/tangent_check.py"]).stdout.strip())
    print(run([sys.executable, "-I", "-S", "review/pressure.py"]).stdout.strip())
    print(run([sys.executable, "-I", "-S", "review/modes.py"]).stdout.strip())
    print(run([sys.executable, "-I", "-S", "review/modes_check.py"]).stdout.strip())
    check_lean()
    controls()
    if args.fresh:
        for module in AUDITS:
            print(
                run(
                    ["lake", "env", "leanchecker", "--fresh", "-v", module]
                ).stdout.strip()
            )
            print(f"PASS  fresh kernel replay of {module} and its imports")


if __name__ == "__main__":
    main()
