/-
Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
Project led by Juan Soriano. Mathematics and code by OpenAI Codex (GPT-6).
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Escape.Critical
open Filter Set
open scoped Topology RealInnerProductSpace
noncomputable section

/-- Forward differences, with real step size h. -/
def forward (h : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => f x
  | k+1, x => forward h f k (x+h) - forward h f k x

theorem forward_bound {h : ℝ} (hh : 0 < h) (f : ℝ → ℝ) (k : ℕ) {x : ℝ}
    (hf : ∀ t ∈ Icc x (x+k*h), |f t| ≤ 1) :
    |forward h f k x| ≤ 2^k := by
  induction k generalizing x with
  | zero => simpa [forward] using hf x (by simp)
  | succ k ih =>
    push_cast at hf
    have h₁ := ih (x := x+h) (fun t ht =>
      hf t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have h₂ := ih (x := x) (fun t ht =>
      hf t ⟨ht.1, by linarith [ht.2]⟩)
    rw [forward, pow_succ]
    exact (abs_sub _ _).trans (by linarith)

theorem forward_deriv {h : ℝ} (hh : 0 < h) (f g : ℝ → ℝ) (k : ℕ) {x : ℝ}
    (hd : ∀ t ∈ Icc x (x+k*h), HasDerivAt f (g t) t) :
    HasDerivAt (forward h f k) (forward h g k x) x := by
  induction k generalizing x with
  | zero =>
    change HasDerivAt f (g x) x
    exact hd x (by simp)
  | succ k ih =>
    push_cast at hd
    have d₁ := ih (x := x+h) (fun t ht =>
      hd t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have d₂ := ih (x := x) (fun t ht =>
      hd t ⟨ht.1, by linarith [ht.2]⟩)
    have d₃ := d₁.comp x ((hasDerivAt_id x).add_const h)
    rw [mul_one] at d₃
    exact d₃.sub d₂

/-- A mean value identity on the closed interval covered by a difference stencil. -/
theorem forward_mean {h : ℝ} (hh : 0 < h) (f : ℕ → ℝ → ℝ) (k : ℕ) {x : ℝ}
    (hd : ∀ i < k, ∀ t ∈ Icc x (x+k*h), HasDerivAt (f i) (f (i+1) t) t) :
    ∃ y ∈ Icc x (x+k*h), forward h (f 0) k x = h^k * f k y := by
  induction k generalizing x f with
  | zero => exact ⟨x, by simp, by simp [forward]⟩
  | succ k ih =>
    push_cast at hd ⊢
    have dx : ∀ z ∈ Icc x (x+h),
        HasDerivAt (forward h (f 0) k) (forward h (f 1) k z) z := by
      intro z hz
      apply forward_deriv hh
      intro t ht
      exact hd 0 (Nat.zero_lt_succ _) t
        ⟨hz.1.trans ht.1, by linarith [ht.2, hz.2]⟩
    obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope _ _
      (show x < x+h by linarith)
      (fun z hz => (dx z hz).continuousAt.continuousWithinAt)
      (fun z hz => dx z (Ioo_subset_Icc_self hz))
    obtain ⟨y,hy,hy'⟩ := ih (fun i => f (i+1)) (x := z) (fun i hi t ht =>
      hd (i+1) (Nat.succ_lt_succ hi) t
        ⟨hz.1.le.trans ht.1, by linarith [hz.2, ht.2]⟩)
    refine ⟨y, ⟨hz.1.le.trans hy.1, by linarith [hz.2, hy.2]⟩, ?_⟩
    rw [add_sub_cancel_left] at he
    rw [forward, ← (eq_div_iff hh.ne').mp he, hy', pow_succ]
    ring

/-- At the endpoint with least derivative magnitude, for a step arbitrarily
close to the available one-sided distance divided by k. -/
theorem derivative_size {h : ℝ} (hh : 0 < h) (f : ℕ → ℝ → ℝ) (k : ℕ) {x z : ℝ}
    (hd : ∀ i < k, ∀ t ∈ Icc x (x+k*h), HasDerivAt (f i) (f (i+1) t) t)
    (hf : ∀ t ∈ Icc x (x+k*h), |f 0 t| ≤ 1)
    (hz : ∀ t ∈ Icc x (x+k*h), |f k z| ≤ |f k t|) :
    |f k z| ≤ 2^k / h^k := by
  obtain ⟨y, hy, he⟩ := forward_mean hh f k hd
  have hb := forward_bound hh (f 0) k hf
  rw [he, abs_mul, abs_of_pos (pow_pos hh k)] at hb
  exact (hz y hy).trans ((le_div_iff₀ (pow_pos hh k)).mpr (by rwa [mul_comm]))

section Gradients

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {J : Type*} [Finite J]

/-- The nonzero nearest point in the convex hull is a strict direction. -/
theorem strict_direction {A : Set E} (hfin : A.Finite) (hne : A.Nonempty)
    (h : (0:E) ∉ convexHull ℝ A) :
    ∃ d : E, ∀ z ∈ A, 0 < ⟪z,d⟫ := by
  have hc := convex_convexHull ℝ A
  obtain ⟨d,hd,hm⟩ := exists_norm_eq_iInf_of_complete_convex
    (hne.mono (subset_convexHull ℝ A)) (hfin.isCompact_convexHull ℝ).isComplete hc 0
  have hd0 : d ≠ 0 := by
    intro he
    exact h (he ▸ hd)
  refine ⟨d, fun z hz => ?_⟩
  have hu := (norm_eq_iInf_iff_real_inner_le_zero hc hd).mp hm z
    (subset_convexHull ℝ A hz)
  rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_comm z d] at hu
  linarith [sq_pos_of_pos (norm_pos_iff.mpr hd0)]

variable [CompleteSpace E]

theorem increases {V : E → ℝ} {x g d : E} (hg : HasGradientAt V g x)
    (hd : 0 < ⟪g,d⟫) : ∀ᶠ t : ℝ in 𝓝[>] 0, V x < V (x+t • d) := by
  have hl : HasDerivAt (fun t : ℝ => x+t • d) d 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const d).const_add x
  have dg : HasFDerivAt V (InnerProductSpace.toDual ℝ E g) (x+(0:ℝ) • d) := by
    simpa using hg.hasFDerivAt
  have dt := (dg.comp_hasDerivAt _ hl).tendsto_slope_zero_right
  have ev := dt.eventually (lt_mem_nhds hd)
  filter_upwards [ev, self_mem_nhdsWithin] with t ht ht0
  change 0 < t at ht0
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul] at ht
  exact sub_pos.mp (pos_of_mul_pos_right ht (inv_nonneg.mpr ht0.le))

/-- At a local maximum of a finite lower envelope, the active gradients
surround the origin in the real chart. -/
theorem active_hull {x : E} {V : J → E → ℝ} {g : J → E} {v : ℝ}
    (hd : ∀ i, HasGradientAt (V i) (g i) x)
    (lo : ∀ i, v ≤ V i x)
    (hi : ∀ᶠ y in 𝓝 x, ∃ i, V i y ≤ v) :
    (0:E) ∈ convexHull ℝ (g '' {i | V i x = v}) := by
  obtain ⟨j,hj⟩ := hi.self_of_nhds
  by_contra hn
  have hn' : (g '' {i | V i x = v}).Nonempty := ⟨g j,j,hj.antisymm (lo j),rfl⟩
  obtain ⟨d,hde⟩ := strict_direction (Set.toFinite _) hn' hn
  have hline : Tendsto (fun t : ℝ => x+t • d) (𝓝[>] 0) (𝓝 x) := by
    have hc : Continuous (fun t : ℝ => x+t • d) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hall : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, v < V i (x+t • d) := by
    apply eventually_all.mpr
    intro i
    rcases (lo i).eq_or_lt with he | hl
    · have hpos := hde (g i) ⟨i,he.symm,rfl⟩
      rw [he]
      exact increases (hd i) hpos
    · exact ((hd i).continuousAt.tendsto.comp hline).eventually (lt_mem_nhds hl)
  obtain ⟨t,ht,i,hi'⟩ := (hall.and (hline.eventually hi)).exists
  exact (ht i).not_ge hi'

/-- Equation (4) with support of size at most r + 1 in an r-dimensional chart.
The selected gradients are affinely independent, so each uses a different index. -/
theorem critical_certificate [FiniteDimensional ℝ E] {x : E}
    {V : J → E → ℝ} {g : J → E} {v : ℝ}
    (hd : ∀ i, HasGradientAt (V i) (g i) x)
    (lo : ∀ i, v ≤ V i x)
    (hi : ∀ᶠ y in 𝓝 x, ∃ i, V i y ≤ v) :
    ∃ (m : ℕ) (j : Fin m → J) (w : Fin m → ℝ),
      m ≤ Module.finrank ℝ E + 1 ∧ Function.Injective j ∧
      (∀ i, V (j i) x = v) ∧ (∀ i, 0 < w i) ∧
      ∑ i, w i = 1 ∧ ∑ i, w i • g (j i) = 0 := by
  obtain ⟨ι,fi,z,w,hr,ha,hw,hs,hz⟩ :=
    eq_pos_convex_span_of_mem_convexHull (active_hull hd lo hi)
  have he : ∀ i : ι, ∃ j, V j x = v ∧ g j = z i :=
    fun i => hr (mem_range_self i)
  choose j hj hj' using he
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun i => j (e i), fun i => w (e i), ?_, ?_,
    fun i => hj (e i), fun i => hw (e i), ?_, ?_⟩
  · exact ha.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  · intro a b hab
    apply e.injective
    apply ha.injective
    rw [← hj', ← hj']
    exact congrArg g hab
  · exact (e.sum_comp w).trans hs
  · simp only [hj']
    exact (e.sum_comp (fun i => w i • z i)).trans hz

/-- Along a differentiable arc of one critical system all output values agree.
There is no derivative assumption on the multipliers. -/
theorem critical_arc {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m)
    {V : Fin m → E → ℝ} {g : Fin m → ℝ → E}
    {y dy : ℝ → E} {val : ℝ → ℝ} {w : ℝ → Fin m → ℝ}
    (hc : ContinuousOn val (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt y (dy t) t)
    (hg : ∀ t ∈ Ioo a b, ∀ i, HasGradientAt (V i) (g i t) (y t))
    (he : ∀ t ∈ Icc a b, ∀ i, V i (y t) = val t)
    (hs : ∀ t ∈ Ioo a b, ∑ i, w t i = 1)
    (hz : ∀ t ∈ Ioo a b, ∑ i, w t i • g i t = 0) :
    val a = val b := by
  have hzero : ∀ t ∈ Ioo a b, HasDerivAt val 0 t := by
    intro t ht
    have hall (i : Fin m) : HasDerivAt val ⟪g i t,dy t⟫ t := by
      have h := (hg t ht i).hasFDerivAt.comp_hasDerivAt t (hd t ht)
      apply h.congr_of_eventuallyEq
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with z hzt
      exact (he z hzt i).symm
    let i₀ : Fin m := ⟨0,hm⟩
    have H : ⟪g i₀ t, dy t⟫ = 0 := by
      calc
        _ = (∑ i, w t i) * ⟪g i₀ t,dy t⟫ := by rw [hs t ht, one_mul]
        _ = ∑ i, w t i * ⟪g i₀ t,dy t⟫ := Finset.sum_mul _ _ _
        _ = ∑ i, ⟪dy t,w t i • g i t⟫ := by
          apply Finset.sum_congr rfl
          intro i _
          rw [real_inner_comm (w t i • g i t) _, real_inner_smul_left,
            (hall i₀).unique (hall i)]
        _ = 0 := by rw [← inner_sum, hz t ht, inner_zero_right]
    exact H ▸ hall i₀
  obtain ⟨t,ht,he'⟩ := exists_hasDerivAt_eq_slope val (fun _ => 0) hab hc hzero
  have hn := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he'
  linarith

end Gradients

section Approximation

variable {X : Type*} [Nonempty X] {P : X → Type*} [∀ x, Nonempty (P x)]
variable {B ε : ℝ} {D G : (x : X) → P x → ℝ}

def value (d : (x : X) → P x → ℝ) : ℝ := ⨆ x, ⨅ p, d x p

theorem upper_transfer (hD : ∀ x p, |D x p| ≤ B)
    (hG : ∀ x p, |G x p| ≤ B) (h : ∀ x p, D x p ≤ G x p + ε) :
    value D ≤ value G + ε := by
  apply ciSup_le
  intro x
  have hb : BddAbove (range (fun y => ⨅ p, G y p)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨y,rfl⟩
    obtain ⟨p⟩ := ‹∀ y, Nonempty (P y)› y
    have low : BddBelow (range (G y)) := by
      refine ⟨-B, ?_⟩
      rintro _ ⟨q,rfl⟩
      exact (abs_le.mp (hG y q)).1
    exact (ciInf_le low p).trans (abs_le.mp (hG y p)).2
  have low : BddBelow (range (D x)) := by
    refine ⟨-B, ?_⟩
    rintro _ ⟨q,rfl⟩
    exact (abs_le.mp (hD x q)).1
  apply sub_le_iff_le_add.mp
  apply le_trans _ (le_ciSup hb x)
  apply le_ciInf
  intro p
  exact sub_le_iff_le_add.mpr ((ciInf_le low p).trans (h x p))

/-- Uniform error survives both optimizations even when the optima need not exist. -/
theorem value_error (hD : ∀ x p, |D x p| ≤ B)
    (hG : ∀ x p, |G x p| ≤ B) (h : ∀ x p, |D x p - G x p| ≤ ε) :
    |value D - value G| ≤ ε := by
  have up := upper_transfer (ε := ε) hD hG (fun x p => by linarith [(abs_le.mp (h x p)).2])
  have dn := upper_transfer (ε := ε) hG hD (fun x p => by linarith [(abs_le.mp (h x p)).1])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Approximation

end
end Escape.Critical
