/-
Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
Project led by Juan Soriano. Mathematics and code by OpenAI Codex (GPT-6).
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Escape.Trial
open Filter Finset Real
noncomputable section

/-- The pullback matrix applied to one real gradient vector. -/
theorem cofactor (d e f g x y : ℝ) :
    (f^2 + g^2) * x^2 - 2 * (d*f + e*g)*x*y + (d^2 + e^2)*y^2 =
    (f*x - d*y)^2 + (g*x - e*y)^2 := by
  ring

/-- On a linear interpolation interval, the determinant is affine. -/
theorem jacobian (d e f g F G t : ℝ) :
    d*((1-t)*g + t*G) - e*((1-t)*f + t*F) =
    (1-t)*(d*g - e*f) + t*(d*G - e*F) := by
  ring

/-- The secant bound for a single real square over the affine Jacobian.
Adding the real and imaginary component estimates gives the complex form. -/
theorem secant {u v t : ℝ} (hu : 0 < u) (hv : 0 < v) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (x y : ℝ) :
    ((1-t)*x + t*y)^2 / ((1-t)*u + t*v) ≤ (1-t)*(x^2/u) + t*(y^2/v) := by
  have hc : 0 < (1-t)*u + t*v := by
    rcases eq_or_lt_of_le ht' with h|h
    · rw [h]; simpa using hv
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) hu)
        (mul_nonneg ht hv.le)
  field_simp
  nlinarith only [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (sq_nonneg (v*x-u*y))]

/-- Frequency moments of (v + t λ)(V + T λ). -/
theorem moments (v t V T h : ℝ) :
    h*v*V + h^2*(v*T+t*V) + 2*h^3*t*T =
    h*((v+t*h)*(V+T*h) + t*T*h^2) := by
  ring

/-- Pair the off-diagonal terms with sine coefficients of opposite sign. -/
theorem mixed (u v U V b : ℝ) :
    b*(v*U-u*V) + (-b)*(V*u-U*v) =
    -2*b*u*V - 2*(-b)*U*v := by
  ring

/-- Positivity is needed before passing from the sample mean to the integral. -/
theorem angular_bound {B mean sample middle : ℝ} (hb : 1 < B)
    (lo : (B-1)*mean ≤ middle) (hi : middle ≤ (B+1)*sample) :
    mean ≤ (B+1)/(B-1)*sample := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hb), mul_comm]
  exact lo.trans hi

theorem margins :
    (1:ℝ)/7 < 287/2000 ∧
    (287:ℝ)/2000 * (57223/10000 + 1/10000) < 82124/100000 ∧
    (4:ℝ)*110*10^26/2^126 < 1/10^8 := by
  norm_num

/-- A logarithmic price for choosing scale k can be absorbed in any
positive increase of the exponential cost, uniformly in k. -/
theorem log_cost (C E : ℝ) (hC : 0 < C) {δ : ℝ} (hd : 0 < δ) (k : ℕ) :
    C*((k:ℝ)+1)*exp (E*k) ≤ exp (log C + δ - log δ + (E+δ)*k) := by
  have hk : 0 < (k:ℝ)+1 := by positivity
  apply (log_le_log_iff (by positivity) (exp_pos _)).1
  rw [log_mul (by positivity) (exp_pos _).ne', log_mul hC.ne' hk.ne',
    log_exp, log_exp]
  have h := log_le_sub_one_of_pos (mul_pos hd hk)
  rw [log_mul hd.ne' hk.ne'] at h
  linarith

/-- No monotonicity of the polynomial extremum F is required. -/
theorem degree {F : ℕ → ℝ} {a d g c : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hg : a*d ≤ g) (hc : 0 < c) (A : ℝ) (k₀ : ℕ)
    (ht : ∀ k ≥ k₀, ∀ n : ℕ, exp (A+d*k) ≤ (n:ℝ) → c * exp (g*k) ≤ F n) :
    ∃ B > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, B * (n:ℝ)^a ≤ F n := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (exp (A + d*k₀))
  refine ⟨c * exp (-(A+d)*a), by positivity, n₀, ?_⟩
  intro n hn
  have large := hn₀.le.trans (Nat.cast_le.mpr hn)
  have hn' := lt_of_lt_of_le (exp_pos _) large
  let x := (log (n:ℝ)-A)/d
  let k := ⌊x⌋₊
  have hx : (k₀:ℝ) ≤ x := by
    have e := log_le_log (exp_pos _) large
    rw [log_exp] at e
    unfold x
    rw [le_div_iff₀ hd]
    linarith
  have hkl := Nat.floor_le ((Nat.cast_nonneg k₀).trans hx)
  have hku := Nat.lt_floor_add_one x
  have hkn : exp (A + d*k) ≤ (n:ℝ) := by
    apply (log_le_log_iff (exp_pos _) hn').1
    rw [log_exp]
    have w : (k:ℝ)*d ≤ log (n:ℝ)-A := (le_div_iff₀ hd).1 hkl
    linarith
  apply le_trans _ (ht k (Nat.le_floor hx) n hkn)
  rw [mul_assoc, rpow_def_of_pos hn', ← exp_add]
  apply mul_le_mul_of_nonneg_left _ hc.le
  rw [exp_le_exp]
  have z : log (n:ℝ) - A < ((k:ℝ)+1)*d := (div_lt_iff₀ hd).1 hku
  linarith only [mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg k),
    mul_lt_mul_of_pos_left z ha]

theorem signed_rate {F : ℕ → ℝ} {C c : ℝ} (hC : 0 < C) (hc : 0 < c) (k₀ : ℕ)
    (ht : ∀ k ≥ k₀, ∀ n : ℕ,
      C*((k:ℝ)+1)*exp (57223/10000*k) ≤ (n:ℝ) →
        c * exp (82124/100000*k) ≤ F n) :
    ∃ B > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, B * (n:ℝ)^((287:ℝ)/2000) ≤ F n := by
  apply degree (by norm_num) (by norm_num : (0:ℝ) < 57223/10000 + 1/10000)
    margins.2.1.le hc (log C + 1/10000 - log (1/10000)) k₀
  intro k hk n hn
  exact ht k hk n ((log_cost C (57223/10000) hC (by norm_num : (0:ℝ) < 1/10000) k).trans hn)

end
end Escape.Trial
