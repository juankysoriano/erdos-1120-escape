/-
Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
Project led by Juan Soriano. Mathematics and code by OpenAI Codex (GPT-6).
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Escape.Exponent
open Filter Real
open scoped Topology
noncomputable section

/-- Repetition of one finite model. The real-valued function f records the
logarithmic rate at each degree. The repetition count may be chosen separately
for every degree. The quantities d, g and c depend on the fixed model. -/
def Repeats (f : ℕ → ℝ) (r : ℝ) : Prop :=
  ∃ (k : ℕ → ℕ) (d g c : ℝ), 0 < d ∧ r ≤ g/d ∧
    Tendsto k atTop atTop ∧
    Tendsto (fun n : ℕ => log (n : ℝ) / (k n : ℝ)) atTop (𝓝 d) ∧
    ∀ᶠ n in atTop, (k n : ℝ) * g - c ≤ f n * log (n : ℝ)

theorem lower_rate {f : ℕ → ℝ} {r b : ℝ} (h : Repeats f r) (hb : b < r) :
    ∀ᶠ n in atTop, b < f n := by
  obtain ⟨k, d, g, c, hd, hg, hk, hcost, hgain⟩ := h
  have ht : Tendsto (fun n : ℕ => (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk
  have hc : Tendsto (fun n : ℕ => c / (k n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hlim : Tendsto (fun n : ℕ => (g - c / (k n : ℝ)) /
      (log (n : ℝ) / (k n : ℝ))) atTop (𝓝 (g / d)) := by
    simpa only [sub_zero, Pi.div_def] using (hc.const_sub g).div hcost hd.ne'
  filter_upwards [hlim.eventually_const_lt (hb.trans_le hg),
      ht.eventually (eventually_gt_atTop 0),
      hcost.eventually_const_lt hd, hgain] with n hn hkn hdn hgn
  refine hn.trans_le ((div_le_iff₀ hdn).2 ?_)
  rw [← mul_div_assoc]
  convert (div_le_div_of_nonneg_right hgn hkn.le) using 1
  field_simp

/-- The nonnegative rates h, s, t correspond to harmonic escape, monic
escape, and monic escape with circle roots. An upper comparison may use an
arbitrary degree change j tending to infinity. Each sufficiently good parent
only has to transfer its rate up to the loss e. The constants for repeating
different parents need not be uniform. -/
theorem common_limit {h s t e u : ℕ → ℝ} {j : ℕ → ℕ} {bound : ℝ}
    (hj : Tendsto j atTop atTop)
    (he : Tendsto e atTop (𝓝 0)) (hu : Tendsto u atTop (𝓝 0))
    (hbase : ∀ᶠ n in atTop, 0 ≤ h n ∧ 0 ≤ t n ∧ h n ≤ bound)
    (hcomp : ∀ᶠ n in atTop, t n ≤ s n ∧ s n ≤ h (j n) + u n)
    (htransfer : ∀ᶠ n in atTop, h n ≤ e n ∨
      (Repeats h (h n - e n) ∧ Repeats t (h n - e n))) :
    ∃ a : ℝ, 0 ≤ a ∧ Tendsto h atTop (𝓝 a) ∧ Tendsto s atTop (𝓝 a) ∧
      Tendsto t atTop (𝓝 a) ∧ ∀ᶠ n in atTop, h n ≤ a + e n := by
  let L : Set ℝ := {x | ∀ᶠ n in atTop, x ≤ h n ∧ x ≤ t n}
  have hz : (0 : ℝ) ∈ L := by
    change ∀ᶠ n in atTop, 0 ≤ h n ∧ 0 ≤ t n
    filter_upwards [hbase] with n hn using ⟨hn.1, hn.2.1⟩
  have hb : BddAbove L := by
    refine ⟨bound, ?_⟩
    intro x hx
    change ∀ᶠ n in atTop, x ≤ h n ∧ x ≤ t n at hx
    obtain ⟨n, hn, hbn⟩ := (hx.and hbase).exists
    exact hn.1.trans hbn.2.2
  let a := sSup L
  have ha : 0 ≤ a := le_csSup hb hz
  have lower (x : ℝ) (hx : x < a) : ∀ᶠ n in atTop, x < h n ∧ x < t n := by
    obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup (s := L) ⟨0, hz⟩ hx
    change ∀ᶠ n in atTop, y ≤ h n ∧ y ≤ t n at hy
    filter_upwards [hy] with n hn using ⟨hxy.trans_le hn.1, hxy.trans_le hn.2⟩
  have upper : ∀ᶠ n in atTop, h n ≤ a + e n := by
    filter_upwards [htransfer] with n hn
    rcases hn with hsmall | ⟨hh, ht⟩
    · linarith
    by_contra! hfail
    obtain ⟨x, hax, hx⟩ := exists_between (show a < h n - e n by linarith)
    have hmem : x ∈ L := by
      change ∀ᶠ m in atTop, x ≤ h m ∧ x ≤ t m
      filter_upwards [lower_rate hh hx, lower_rate ht hx] with m hm htm
      exact ⟨hm.le, htm.le⟩
    exact hax.not_ge (le_csSup hb hmem)
  have hlim : Tendsto h atTop (𝓝 a) := by
    refine tendsto_order.2 ⟨fun x hx => (lower x hx).mono (fun _ hn => hn.1), ?_⟩
    intro x hx
    filter_upwards [upper, he.eventually_lt_const (sub_pos.mpr hx)] with n h1 h2
    linarith
  have slim : Tendsto s atTop (𝓝 a) := by
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro x hx
      filter_upwards [lower x hx, hcomp] with n hn hc using hn.2.trans_le hc.1
    · intro x hx
      have hsum : Tendsto (fun n => h (j n) + u n) atTop (𝓝 a) := by
        simpa using (hlim.comp hj).add hu
      filter_upwards [hsum.eventually_lt_const hx, hcomp] with n hn hc
      exact hc.2.trans_lt hn
  refine ⟨a, ha, hlim, slim, ?_, upper⟩
  refine tendsto_order.2 ⟨fun x hx => (lower x hx).mono (fun _ hn => hn.2), ?_⟩
  intro x hx
  filter_upwards [slim.eventually_lt_const hx, hcomp] with n hn hc
  exact hc.1.trans_lt hn

/-- Loss per parent when the gain log g is at least (h-δ) times the
parent log size ℓ and the cost log d is at most (1+δ) times ℓ. -/
theorem parent_loss {ℓ h δ d g : ℝ} (hℓ : 0 < ℓ) (hδ : 0 ≤ δ)
    (hbig : 4 * δ ≤ h) (hh : h ≤ 2) (hd : 0 < d)
    (hc : d ≤ (1 + δ) * ℓ) (hg : (h - δ) * ℓ ≤ g) :
    h - 4 * δ ≤ (g - δ * d) / d := by
  rw [le_div_iff₀ hd]
  have hs : (h - 3 * δ) * (1 + δ) ≤ h - δ := by
    nlinarith [mul_le_mul_of_nonneg_right hh hδ]
  have hp := mul_le_mul_of_nonneg_right hs hℓ.le
  have hq := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ h - 3 * δ)
  rw [← mul_assoc] at hq
  linarith

/-- Input to the iteration argument from the analytic estimates. For each
fixed parent n, the same count k, cost d and gain g serve all later degrees.
No monotonicity of the rates is assumed. -/
def Parent (h t : ℕ → ℝ) (n : ℕ) (δ : ℝ) : Prop :=
  ∃ (k : ℕ → ℕ) (d g c : ℝ), 0 < d ∧
    d ≤ (1 + δ) * log (n : ℝ) ∧ (h n - δ) * log (n : ℝ) ≤ g ∧
    Tendsto k atTop atTop ∧
    Tendsto (fun m : ℕ => log (m : ℝ) / (k m : ℝ)) atTop (𝓝 d) ∧
    ∀ᶠ m in atTop, (k m : ℝ) * (g - δ * d) - c ≤
      min (h m) (t m) * log (m : ℝ)

/-- Conditional exponent theorem, with a one-sided error for both the
harmonic and the monic extremum. The input j in the paper is n ↦ 2n. -/
theorem exponent {h s t δ u : ℕ → ℝ} {j : ℕ → ℕ}
    (hj : Tendsto j atTop atTop)
    (hloss : Tendsto δ atTop (𝓝 0)) (hu : Tendsto u atTop (𝓝 0))
    (hbase : ∀ᶠ n in atTop, 0 ≤ h n ∧ 0 ≤ t n ∧ h n ≤ 2)
    (hcomp : ∀ᶠ n in atTop, t n ≤ s n ∧ s n ≤ h (j n) + u n)
    (hp : ∀ᶠ n in atTop, 0 ≤ δ n ∧ (4 * δ n < h n → Parent h t n (δ n))) :
    ∃ a : ℝ, 0 ≤ a ∧ Tendsto h atTop (𝓝 a) ∧ Tendsto s atTop (𝓝 a) ∧
      Tendsto t atTop (𝓝 a) ∧ ∀ᶠ n in atTop,
        h n ≤ a + 4 * δ n ∧ s n ≤ a + 4 * δ (j n) + u n := by
  let e (n : ℕ) := 4 * δ n
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e] using hloss.const_mul 4
  have tr : ∀ᶠ n in atTop, h n ≤ e n ∨
      (Repeats h (h n - e n) ∧ Repeats t (h n - e n)) := by
    filter_upwards [hbase, hp, eventually_gt_atTop 1] with n hn hpn hn1
    rcases le_or_gt (h n) (4 * δ n) with hs | hb
    · exact Or.inl hs
    obtain ⟨k, d, g, c, hd, hc, hg, hk, hl, hboth⟩ := hpn.2 hb
    have price := parent_loss (Real.log_pos (by exact_mod_cast hn1 : 1 < (n : ℝ)))
      hpn.1 hb.le hn.2.2 hd hc hg
    right
    constructor
    · refine ⟨k, d, g - δ n * d, c, hd, price, hk, hl, ?_⟩
      filter_upwards [hboth, eventually_gt_atTop 1] with m hm hm1
      exact hm.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Real.log_nonneg (by exact_mod_cast hm1.le)))
    · refine ⟨k, d, g - δ n * d, c, hd, price, hk, hl, ?_⟩
      filter_upwards [hboth, eventually_gt_atTop 1] with m hm hm1
      exact hm.trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (Real.log_nonneg (by exact_mod_cast hm1.le)))
  obtain ⟨a, ha, hh, hs, ht, hupper⟩ := common_limit hj he hu hbase hcomp tr
  refine ⟨a, ha, hh, hs, ht, ?_⟩
  filter_upwards [hcomp, hupper, hj.eventually hupper] with n hn hm hk
  exact ⟨hm, hn.2.trans (add_le_add_left hk _)⟩

end
end Escape.Exponent
