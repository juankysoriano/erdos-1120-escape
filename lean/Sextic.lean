/-
Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
Project led by Juan Soriano. Mathematics and code by OpenAI Codex (GPT-6).
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Escape.Radial
open Polynomial
noncomputable section


open scoped ComplexConjugate

/-- Monic quadratic with real coefficients and constant term one. -/
def quad (a : ℝ) : ℂ[X] := (X - C ((2*a : ℝ) : ℂ)) * X + 1

/-- The example of degree six. -/
def sextic : ℂ[X] := quad (5/6) * (quad (-2/5))^2

theorem quad_spec (a : ℝ) : (quad a).Monic ∧ (quad a).natDegree = 2 := by
  let c : ℂ := ↑(2*a)
  have he : ((X - C c) * X).natDegree = 2 := by
    rw [natDegree_mul (monic_X_sub_C c).ne_zero X_ne_zero,
        natDegree_X_sub_C, natDegree_X]
  have lt : (1 : ℂ[X]).natDegree < ((X - C c) * X).natDegree := by
    rw [he, natDegree_one]
    norm_num
  exact ⟨((monic_X_sub_C c).mul monic_X).add_of_left (degree_lt_degree lt),
    (natDegree_add_eq_left_of_natDegree_lt lt).trans he⟩

theorem sextic_spec : sextic.Monic ∧ sextic.natDegree = 6 := by
  obtain ⟨a,da⟩ := quad_spec (5/6)
  obtain ⟨b,db⟩ := quad_spec (-2/5)
  refine ⟨a.mul (b.pow 2), ?_⟩
  unfold sextic
  rw [natDegree_mul a.ne_zero (b.pow 2).ne_zero, natDegree_pow, da, db]

theorem quad_roots (a : ℝ) (ha : a^2 < 1) (z : ℂ)
    (hz : (quad a).eval z = 0) : ‖z‖ = 1 := by
  have hr := congrArg Complex.re hz
  have hi := congrArg Complex.im hz
  simp [quad, Complex.mul_re, Complex.mul_im] at hr hi
  have hne : z.im ≠ 0 := by
    intro e
    rw [e] at hr
    nlinarith [sq_nonneg (z.re-a)]
  have he : (z.re - a)*z.im = 0 := by linarith
  have hx := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hne)
  have hq : ‖z‖^2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    rw [hx] at hr ⊢
    linarith
  nlinarith [norm_nonneg z]

theorem sextic_roots : sextic.rootSet ℂ ⊆ Metric.closedBall 0 1 := by
  intro z hz
  have he : sextic.eval z = 0 := by
    simpa using (mem_rootSet.mp hz).2
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [sextic, eval_mul, eval_pow] at he
  rcases mul_eq_zero.mp he with h|h
  · exact (quad_roots _ (by norm_num) z h).le
  · have hb : (quad (-2/5)).eval z = 0 := by
      by_contra hb
      exact pow_ne_zero 2 hb h
    exact (quad_roots _ (by norm_num) z hb).le

def part (x t a : ℝ) :=
  ((1+t^2)*x - 2*a*t)^2 + (1-t^2)^2*(1-x^2)

def value (x t : ℝ) := part x t (5/6) * (part x t (-2/5))^2

theorem quad_part (u : ℂ) (hu : ‖u‖ = 1) (a t : ℝ) :
    ‖(quad a).eval (↑t*u)‖^2 = part u.re t a := by
  have he : u * conj u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    norm_num
  have hq : (quad a).eval (↑t*u) * conj u =
      (↑t:ℂ)^2 * u - ↑(2*a*t:ℝ) + conj u := by
    simp only [quad, eval_add, eval_mul, eval_sub, eval_X, eval_one, eval_C,
      Complex.ofReal_mul]
    calc
      _ = (↑t:ℂ)^2*u*(u*conj u) - ↑(2:ℝ)*↑a*↑t*(u*conj u) + conj u := by ring
      _ = _ := by rw [he]; ring
  have hn := Complex.sq_norm u
  rw [hu, Complex.normSq_apply] at hn
  have hm : 1 - u.re^2 = u.im * u.im := by linarith
  rw [← mul_one ‖_‖, ← hu, ← Complex.norm_conj u, ← norm_mul, hq,
      Complex.sq_norm, Complex.normSq_apply, part, hm]
  simp [Complex.mul_re, Complex.mul_im, pow_two]
  ring

theorem sextic_value (u : ℂ) (hu : ‖u‖ = 1) (t : ℝ) :
    ‖sextic.eval (↑t*u)‖^2 = value u.re t := by
  rw [sextic, eval_mul, eval_pow, norm_mul, norm_pow, mul_pow, value,
      quad_part u hu, quad_part u hu]

set_option maxHeartbeats 1500000

theorem segment1 (x : ℝ) (hl : (-1) ≤ x) (hu : x ≤ (-1/100)) :
    1+1/10000000 ≤ value x (1/4000) := by
  have hx : 0 ≤ x-(-1) := sub_nonneg.mpr hl
  have hy : 0 ≤ (-1/100)-x := sub_nonneg.mpr hu
  rw [← sub_nonneg]
  have hid :
      value x (1/4000) - (1+1/10000000) =
          (559609363384036017993341027330648107201/15795415826212847616000000000000000000000000) * (x-(-1))^0 * ((-1/100)-x)^6 +
          (465986524700901414206605269925694430313/2632569304368807936000000000000000000000000) * (x-(-1))^1 * ((-1/100)-x)^5 +
          (1863154636605700885272282512782601558357/5265138608737615872000000000000000000000000) * (x-(-1))^2 * ((-1/100)-x)^4 +
          (1397712244774037139138207080870460269981/3948853956553211904000000000000000000000000) * (x-(-1))^3 * ((-1/100)-x)^3 +
          (933604836886647767964639955413118724837/5265138608737615872000000000000000000000000) * (x-(-1))^4 * ((-1/100)-x)^2 +
          (3766654417179936719114152454534591089/105302772174752317440000000000000000000000) * (x-(-1))^5 * ((-1/100)-x)^1 +
          (1878506017465818758846663874131368369/15795415826212847616000000000000000000000000) * (x-(-1))^6 * ((-1/100)-x)^0 := by
    unfold value part
    ring
  rw [hid]
  positivity

theorem segment2 (x : ℝ) (hl : (-1/100) ≤ x) (hu : x ≤ (7/10)) :
    1+1/10000000 ≤ value x (1) := by
  have hx : 0 ≤ x-(-1/100) := sub_nonneg.mpr hl
  have hy : 0 ≤ (7/10)-x := sub_nonneg.mpr hu
  rw [← sub_nonneg]
  have hid :
      value x (1) - (1+1/10000000) =
          (53020664224/128100283921) * (x-(-1/100))^0 * ((7/10)-x)^6 +
          (6213204655680/128100283921) * (x-(-1/100))^1 * ((7/10)-x)^5 +
          (39045445706400/128100283921) * (x-(-1/100))^2 * ((7/10)-x)^4 +
          (272102974352000/384300851763) * (x-(-1/100))^3 * ((7/10)-x)^3 +
          (745050526660000/1152902555289) * (x-(-1/100))^4 * ((7/10)-x)^2 +
          (156915578600000/1152902555289) * (x-(-1/100))^5 * ((7/10)-x)^1 +
          (5992383100000/1152902555289) * (x-(-1/100))^6 * ((7/10)-x)^0 := by
    unfold value part
    ring
  rw [hid]
  positivity

theorem segment3 (x : ℝ) (hl : (7/10) ≤ x) (hu : x ≤ (19/20)) :
    1+1/10000000 ≤ value x (1/2) := by
  have hx : 0 ≤ x-(7/10) := sub_nonneg.mpr hl
  have hy : 0 ≤ (19/20)-x := sub_nonneg.mpr hu
  rw [← sub_nonneg]
  have hid :
      value x (1/2) - (1+1/10000000) =
          (17804843/78125) * (x-(7/10))^0 * ((19/20)-x)^6 +
          (118833183/78125) * (x-(7/10))^1 * ((19/20)-x)^5 +
          (66022629/15625) * (x-(7/10))^2 * ((19/20)-x)^4 +
          (304977316/46875) * (x-(7/10))^3 * ((19/20)-x)^3 +
          (852676036/140625) * (x-(7/10))^4 * ((19/20)-x)^2 +
          (2312400772/703125) * (x-(7/10))^5 * ((19/20)-x)^1 +
          (562620212/703125) * (x-(7/10))^6 * ((19/20)-x)^0 := by
    unfold value part
    ring
  rw [hid]
  positivity

theorem segment4 (x : ℝ) (hl : (19/20) ≤ x) (hu : x ≤ (1)) :
    1+1/10000000 ≤ value x (1) := by
  have hx : 0 ≤ x-(19/20) := sub_nonneg.mpr hl
  have hy : 0 ≤ (1)-x := sub_nonneg.mpr hu
  rw [← sub_nonneg]
  have hid :
      value x (1) - (1+1/10000000) =
          (605888288/5) * (x-(19/20))^0 * ((1)-x)^6 +
          (4566116928/5) * (x-(19/20))^1 * ((1)-x)^5 +
          (2807503008) * (x-(19/20))^2 * ((1)-x)^4 +
          (4527714176) * (x-(19/20))^3 * ((1)-x)^3 +
          (36477054112/9) * (x-(19/20))^4 * ((1)-x)^2 +
          (86122699072/45) * (x-(19/20))^5 * ((1)-x)^1 +
          (16788991712/45) * (x-(19/20))^6 * ((1)-x)^0 := by
    unfold value part
    ring
  rw [hid]
  positivity

/-- Three rational radii suffice to witness failure in every direction. -/
theorem obstruction (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ t : ℝ, (t = 1/4000 ∨ t = 1/2 ∨ t = 1) ∧ t ∈ Set.Icc (0:ℝ) 1 ∧
        1 + 1/10000000 ≤ ‖sextic.eval (↑t*u)‖^2 := by
  have hc := Complex.abs_re_le_norm u
  rw [hu] at hc
  obtain ⟨hl,hr⟩ := abs_le.mp hc
  rcases le_total u.re (-1/100) with h|h
  · exact ⟨1/4000, Or.inl rfl, by norm_num [Set.mem_Icc],
           by rw [sextic_value u hu]; exact segment1 u.re hl h⟩
  rcases le_total u.re (7/10) with b|b
  · exact ⟨1, Or.inr (Or.inr rfl), by norm_num [Set.mem_Icc],
           by rw [sextic_value u hu]; exact segment2 u.re h b⟩
  rcases le_total u.re (19/20) with w|w
  · exact ⟨1/2, Or.inr (Or.inl rfl), by norm_num [Set.mem_Icc],
           by rw [sextic_value u hu]; exact segment3 u.re b w⟩
  exact ⟨1, Or.inr (Or.inr rfl), by norm_num [Set.mem_Icc],
         by rw [sextic_value u hu]; exact segment4 u.re w hr⟩

theorem no_safe_radius :
    ¬ ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, ‖sextic.eval (↑t*u)‖ ≤ 1 := by
  rintro ⟨u,hu,good⟩
  obtain ⟨t,_,ht,bad⟩ := obstruction u hu
  nlinarith [good t ht, norm_nonneg (sextic.eval (↑t*u))]

end
end Escape.Radial
