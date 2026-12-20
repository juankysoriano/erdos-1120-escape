/-
Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
Project led by Juan Soriano. Mathematics and code by OpenAI Codex (GPT-6).
-/
import Rates

/-!
Selected implications from Note II. Area, integral means, sampling and
geometric hypotheses are inputs, not theorems about conformal maps here.
-/
namespace Escape.Banks
open Real Finset
noncomputable section

/-- The parameter at which the two exponent constraints agree. -/
theorem parameter :
    let p : ℝ := 4 - 2*√2
    1 < p ∧ p < 2 ∧ p^2/4 = 2*(p-1) ∧ p/4 < 292894/1000000 := by
  dsimp
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have ht := Real.sqrt_nonneg (2:ℝ)
  have hl : (1414213:ℝ)/1000000 < √2 := by
    by_contra! h
    nlinarith [mul_self_le_mul_self ht h]
  have hu : √2 < 3/2 := by
    by_contra! h
    nlinarith [mul_self_le_mul_self (show (0:ℝ) ≤ 3/2 by norm_num) h]
  refine ⟨by linarith, by linarith, ?_, by linarith⟩
  nlinarith

/-- A strict gain in the integral means estimate suffices for summation,
with a positive exponent gap left to absorb a logarithm. -/
theorem choose_exponents {p B : ℝ} (hp : 1 < p) (e : p^2/4 = 2*(p-1))
    (hb : B < p^2/4) :
    (∃ q : ℝ, 1 < q ∧ q < 2 ∧ B < q*(p-1)) ∧
    (∃ ε : ℝ, 0 < ε ∧ B/p + ε < p/4) := by
  have h : B/(p-1) < 2 := (div_lt_iff₀ (by linarith : 0 < p-1)).2 (by linarith)
  constructor
  · obtain ⟨q, hq, hq'⟩ :=
      exists_between (max_lt (show (1:ℝ) < 2 by norm_num) h)
    exact ⟨q, (le_max_left ..).trans_lt hq,
      hq', (div_lt_iff₀ (by linarith : 0 < p-1)).1 ((le_max_right ..).trans_lt hq)⟩
  · have h' : B/p < p/4 := (div_lt_iff₀ (by linarith : 0 < p)).2 (by nlinarith)
    exact ⟨(p/4-B/p)/2, by linarith, by linarith⟩

/-- A good scale has diameter d. The square roots of the outer and inner
areas are x and y. The loop bound yields a telescoping inequality. -/
theorem diameter_step {C K d x y : ℝ} (hc : 0 ≤ C) (hk : 0 ≤ K)
    (hd : 0 ≤ d) (hyx : y ≤ x)
    (area : y ≤ K*d) (loopBound : d^2 ≤ C*(x^2-y^2)) :
    d ≤ (1+C*(1+2*K))*(x-y) := by
  have hxy : 0 ≤ x-y := sub_nonneg.mpr hyx
  have hpos : 0 ≤ C*(1+2*K)*(x-y) := by positivity
  rcases le_or_gt d (x-y) with h | h
  · nlinarith
  · have h1 : x+y ≤ (1+2*K)*d := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hc hxy)
    apply le_of_mul_le_mul_right _ (hxy.trans_lt h)
    nlinarith [mul_nonneg hd hxy]

/-- Sum over any finite number of scales. On each exceptional index the
nonnegative allowance e i must cover its diameter. On other indices e i
may be zero. This uses the area and loop hypotheses only at good scales. -/
theorem diameter_sum {C K : ℝ} (hc : 0 ≤ C) (hk : 0 ≤ K) (m : ℕ)
    (d x e : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hx : ∀ i, 0 ≤ x i)
    (he : ∀ i, 0 ≤ e i) (hm : ∀ i, x (i+1) ≤ x i)
    (h : ∀ i, d i ≤ e i ∨ (x (i+1) ≤ K*d i ∧ d i^2 ≤ C*(x i^2-x (i+1)^2))) :
    ∑ i ∈ range m, d i ≤ (1+C*(1+2*K))*x 0 + ∑ i ∈ range m, e i := by
  let L := 1+C*(1+2*K)
  have hl : 0 ≤ L := by unfold L; positivity
  have step (i : ℕ) : d i ≤ L*(x i-x (i+1)) + e i := by
    rcases h i with bad | ⟨area, loopBound⟩
    · exact bad.trans (le_add_of_nonneg_left (mul_nonneg hl (sub_nonneg.mpr (hm i))))
    · exact (diameter_step hc hk (hd i) (hm i) area loopBound).trans
        (le_add_of_nonneg_right (he i))
  refine (sum_le_sum (s := range m) (fun i _ => step i)).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_range_sub']
  exact add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_self _ (hx m)) hl) _

/-- At the extrema the relative sampling error uses the unknown supremum
norm S. The first inequality eliminates it by absorption. -/
theorem sample_margins {S s : ℝ} (hi : S ≤ 23/10 + S/200)
    (lo : 34/100 - S/200 ≤ s) : S < 24/10 ∧ 3/10 < s := by
  constructor <;> linarith

/-- Convexity needed for every squared affine entry divided by J. -/
theorem convex_ratio {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (h : 0 < s*a+t*b) (u v : ℝ) :
    (s*u+t*v)^2/(s*a+t*b) ≤ s*(u^2/a)+t*(v^2/b) := by
  field_simp
  nlinarith only [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (b*u-a*v))]

/-- Passing between a true and discrete mean through a third one that
is exact on the sample grid. -/
theorem transfer {M S R ρ : ℝ} (hr : ρ < 1)
    (hm : (1-ρ)*M ≤ R) (hs : R ≤ (1+ρ)*S) :
    M ≤ ((1+ρ)/(1-ρ))*S := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1-ρ)]
  linarith

/-- The measured logarithmic gain and distortion allow a strict tenth. -/
theorem wave_rate : (1:ℝ)/10 < 58/577 ∧ (58:ℝ)/577 = (58/100)/(577/100) := by
  norm_num

/-- The coefficient identity for the two inner roots forces B/r > 1.79.
Here B = 7/20 and the coefficient A equals 2. -/
theorem quartic_gain {r : ℝ} (hr : 0 < r) (hu : r < 1)
    (coef : (7/20)*(r+1/r) - r/((7/20)*(1-r)^2) = 1) :
    179/100 < (7/20)/r := by
  rw [lt_div_iff₀ hr]
  by_contra! h
  have hb : (35:ℝ)/179 ≤ r := by linarith
  have h1 : r+1/r ≤ 35/179 + 179/35 := by
    have hc := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hu.le)
    field_simp
    nlinarith
  have h2 : (35/179)/((7/20)*(1-35/179)^2) ≤ r/((7/20)*(1-r)^2) := by
    apply div_le_div₀ hr.le hb
    · exact mul_pos (by norm_num : (0:ℝ) < 7/20) (sq_pos_of_pos (sub_pos.mpr hu))
    · nlinarith [mul_self_le_mul_self (sub_nonneg.mpr hu.le)
        (sub_le_sub_left hb 1)]
  linarith

/-- Error of the truncated geometric expansion at any sample or angle.
R = (H/J) * (1-(1-3J/4)^30). -/
theorem quadrature_error {J V : ℝ} (lo : 3/10 ≤ J) (hi : J ≤ 24/10) (hv : 0 ≤ V) :
    let a := 1-3*J/4
    (1-(4/5:ℝ)^30)*V ≤ (1-a^30)*V ∧ (1-a^30)*V ≤ (1+(4/5:ℝ)^30)*V := by
  dsimp
  have ha : |1-3*J/4| ≤ 4/5 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hpow := pow_le_pow_left₀ (abs_nonneg _) ha 30
  rw [← abs_pow] at hpow
  obtain ⟨h1,h2⟩ := abs_le.mp hpow
  constructor <;> apply mul_le_mul_of_nonneg_right _ hv <;> linarith

end
end Escape.Banks
