/-
Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
Project led by Juan Soriano. Mathematics and code by OpenAI Codex (GPT-6).
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Escape
open Finset Real
noncomputable section

/-- Lower bound obtained by retaining three positive terms in the Bessel series. -/
theorem bessel_three :
    (1:ℝ) + ((2/3)/2)^2 + ((2/3)/2)^4 / 4 = 361/324 := by norm_num

/-- Distortion arithmetic for the extension, conditional on the lacunary envelope. -/
theorem dilatation {v : ℝ} (h : v ≤ 9/20) :
    2 * (2/3:ℝ) * v ≤ 3/5 ∧
    (1 + 2 * (2/3:ℝ)*v) / (1 - 2 * (2/3:ℝ)*v) ≤ 4 := by
  constructor
  · linarith
  · rw [div_le_iff₀ (by linarith : 0 < 1 - 2 * (2/3:ℝ)*v)]
    linarith

theorem strict_power : (14:ℝ)^2 < (361/324:ℝ)^49 := by norm_num

theorem rate : (1:ℝ)/98 < log (361/324) / (4 * log 14) := by
  have h := log_lt_log (by norm_num : (0:ℝ) < 14^2) strict_power
  rw [log_pow, log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 14)
  rw [lt_div_iff₀ (by positivity : 0 < 4 * log 14)]
  linarith

/-- Exponent gap between the energy lower bound in a square and its linear term.
The assumptions make the subpower losses explicit in base-n exponents. -/
theorem local_gap {lossA lossB : ℝ}
    (ha : lossA ≤ 1/10) (hb : lossB ≤ 1/10) :
    1/2 - 1/10 + lossA < 1 - 2 * (1/10:ℝ) - lossB := by linarith

/-- The selected ancestor growth exponent lies strictly below the threshold
three needed for summing the second derivative of the exterior field. -/
theorem growth_gap {d : ℝ} (h : d ≤ 1/5) :
    (2+d)/(9/10) < 5/2 ∧ (5/2:ℝ) < 3 := by constructor <;> linarith

end
end Escape
