/-
Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
Project led by Juan Soriano. Mathematics and code by OpenAI Codex (GPT-6).
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Escape.Pressure
open Filter Finset
noncomputable section

/-- A choice names its source, so a free decrease of state is encoded by
inclusion of the sets of available choices. Indices distinguish branches
that lead to the same successor. -/
structure System (σ A I : Type*) [Preorder σ] where
  choices : σ → Finset A
  live : ∀ q, (choices q).Nonempty
  dispose : Monotone choices
  branches : A → Finset I
  toState : A → I → σ
  weight : A → I → ℝ
  pos : ∀ a i, 0 ≤ weight a i

namespace System

variable {σ A I : Type*} [Preorder σ] (M : System σ A I)

def score (a : A) (f : σ → ℝ) : ℝ :=
  ∑ i ∈ M.branches a, M.weight a i * f (M.toState a i)

def value : ℕ → σ → ℝ
  | 0, _ => 1
  | k+1, q => (M.choices q).sup' (M.live q) (fun a => M.score a (value k))

theorem step {a : A} {q : σ} (ha : a ∈ M.choices q) (k : ℕ) :
    M.score a (M.value k) ≤ M.value (k+1) q := by
  rw [value]
  exact le_sup' (fun a => M.score a (M.value k)) ha

theorem upper (q : σ) (k : ℕ) {b : ℝ}
    (h : ∀ a ∈ M.choices q, M.score a (M.value k) ≤ b) :
    M.value (k+1) q ≤ b := by
  rw [value]
  exact sup'_le _ _ h

theorem value_mono (k : ℕ) : Monotone (M.value k) := by
  intro p q hpq
  cases k with
  | zero => simp [value]
  | succ k =>
    apply M.upper
    intro a ha
    exact M.step (M.dispose hpq ha) k

theorem nonneg (k : ℕ) (q : σ) : 0 ≤ M.value k q := by
  induction k generalizing q with
  | zero => simp [value]
  | succ k ih =>
    obtain ⟨a, ha⟩ := M.live q
    exact le_trans (sum_nonneg (fun i _ => mul_nonneg (M.pos a i) (ih _))) (M.step ha k)

theorem score_mono (a : A) {f g : σ → ℝ} (h : ∀ q, f q ≤ g q) :
    M.score a f ≤ M.score a g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (M.pos a i)

theorem score_smul (a : A) (c : ℝ) (f : σ → ℝ) :
    M.score a (fun q => c * f q) = c * M.score a f := by
  unfold score
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Extending each leaf by a tree of depth l. -/
theorem graft [OrderBot σ] (k l : ℕ) (q : σ) :
    M.value l ⊥ * M.value k q ≤ M.value (k+l) q := by
  induction k generalizing q with
  | zero =>
    simp only [zero_add, value, mul_one]
    exact M.value_mono l bot_le
  | succ k ih =>
    rw [Nat.succ_add]
    obtain ⟨a, ha, he⟩ := exists_mem_eq_sup' (M.live q) (fun a => M.score a (M.value k))
    rw [value, he, ← M.score_smul]
    exact le_trans (M.score_mono a ih) (M.step ha (k+l))

/-- The multiplicative potential is 2 raised to the log potential.
R is the allowed growth factor per step. -/
def Certificate (R : ℝ) (W : σ → ℝ) : Prop :=
  (∀ q, 0 < W q) ∧ Monotone W ∧ ∀ q a, a ∈ M.choices q → M.score a W ≤ R * W q

theorem certificate_bound [OrderBot σ] {R : ℝ} (hR : 0 < R)
    {W : σ → ℝ} (hc : M.Certificate R W) (k : ℕ) (q : σ) :
    M.value k q * W ⊥ ≤ R^k * W q := by
  induction k generalizing q with
  | zero =>
    simp only [value, pow_zero, one_mul]
    exact hc.2.1 bot_le
  | succ k ih =>
    obtain ⟨a, ha, he⟩ := exists_mem_eq_sup' (M.live q) (fun a => M.score a (M.value k))
    have step' : M.score a (M.value k) * W ⊥ ≤ R^k * W q * R := by
      rw [mul_comm, ← M.score_smul]
      have h := M.score_mono a (f := fun s => W ⊥ * M.value k s)
        (g := fun s => R^k * W s) (fun s => by rw [mul_comm]; exact ih s)
      rw [M.score_smul a (R^k)] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (hc.2.2 q a ha)
        (pow_nonneg hR.le k)).trans_eq (by ring))
    rw [value, he, pow_succ]
    exact step'.trans_eq (by ring)

theorem root_bound [OrderBot σ] {R : ℝ} (hR : 0 < R)
    {W : σ → ℝ} (hc : M.Certificate R W) (k : ℕ) :
    M.value k ⊥ ≤ R^k := by
  exact (mul_le_mul_iff_left₀ (hc.1 ⊥)).mp (M.certificate_bound hR hc k ⊥)

/-- An available one-child move of weight b. -/
def Booster (f : σ → σ) (b : ℝ) : Prop :=
  ∀ q, ∃ a ∈ M.choices q, ∀ g, M.score a g = b * g (f q)

theorem lift_steps {f : σ → σ} {b : ℝ} (hb : 0 < b) (hs : M.Booster f b)
    (k d : ℕ) {p q : σ} (h : q ≤ f^[d] p) :
    b^d * M.value k q ≤ M.value (k + d) p := by
  induction d generalizing p with
  | zero =>
    simp only [pow_zero, one_mul, add_zero]
    exact M.value_mono k h
  | succ d ih =>
    obtain ⟨a, ha, he⟩ := hs p
    have le := M.step ha (k+d)
    rw [he] at le
    rw [Function.iterate_succ_apply] at h
    rw [pow_succ', mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (ih h) hb.le) le

def discounted (R : ℝ) (q : σ) (k : ℕ) : ℝ := M.value k q / R^k

def potential (R : ℝ) (q : σ) : ℝ := ∑' k, M.discounted R q k

theorem discounted_nonneg {R : ℝ} (hR : 0 < R) (q : σ) (k : ℕ) :
    0 ≤ M.discounted R q k :=
  div_nonneg (M.nonneg k q) (pow_nonneg hR.le k)

theorem discounted_lift {f : σ → σ} {b R : ℝ} (hb : 0 < b) (hs : M.Booster f b)
    (hR : 0 < R) (k d : ℕ) {p q : σ} (h : q ≤ f^[d] p) :
    M.discounted R q k ≤ (R/b)^d * M.discounted R p (k + d) := by
  unfold discounted
  rw [div_pow, pow_add]
  have H := M.lift_steps hb hs k d h
  field_simp
  simpa only [mul_comm] using H

/-- A strict exponential bound only at the root suffices to sum the
discounted recursion at every state. -/
theorem sum_all [OrderBot σ] {f : σ → σ} {b r R : ℝ} (hb : 0 < b)
    (hs : M.Booster f b) (reach : ∀ q, ∃ d : ℕ, q ≤ f^[d] ⊥)
    (hr : 0 < r) (hlt : r < R) (hu : ∀ k, M.value k ⊥ ≤ r^k) (q : σ) :
    Summable (M.discounted R q) := by
  have hR := hr.trans hlt
  have hg := summable_geometric_of_lt_one (div_nonneg hr.le hR.le)
    ((div_lt_one hR).mpr hlt)
  have h0 : Summable (M.discounted R ⊥) := by
    refine Summable.of_nonneg_of_le (M.discounted_nonneg hR _) (fun k => ?_) hg
    dsimp only [discounted]
    rw [div_pow]
    exact div_le_div_of_nonneg_right (hu k) (pow_nonneg hR.le _)
  obtain ⟨d, hd⟩ := reach q
  exact Summable.of_nonneg_of_le (M.discounted_nonneg hR _)
    (fun k => M.discounted_lift hb hs hR k d hd)
    (((summable_nat_add_iff d).2 h0).mul_left ((R/b)^d))

theorem potential_lift {f : σ → σ} {b R : ℝ} (hb : 0 < b) (hs : M.Booster f b)
    (hR : 0 < R) (hS : ∀ q, Summable (M.discounted R q))
    (d : ℕ) {p q : σ} (h : q ≤ f^[d] p) :
    M.potential R q ≤ (R/b)^d * M.potential R p := by
  have hp := (summable_nat_add_iff d).2 (hS p)
  have tail : ∑' k, M.discounted R p (k+d) ≤ M.potential R p := by
    unfold potential
    conv_rhs => rw [← (hS p).sum_add_tsum_nat_add d]
    exact le_add_of_nonneg_left (sum_nonneg (fun k _ => M.discounted_nonneg hR p k))
  have hl := (hS q).tsum_le_tsum (fun k => M.discounted_lift hb hs hR k d h)
    (hp.mul_left ((R/b)^d))
  rw [hp.tsum_mul_left] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left tail (by positivity))

/-- Discounting leaves the full first summand as slack. -/
theorem potential_gap {R : ℝ} (hR : 0 < R)
    (hS : ∀ q, Summable (M.discounted R q)) {q : σ} {a : A} (ha : a ∈ M.choices q) :
    M.score a (M.potential R) ≤ R * (M.potential R q - 1) := by
  let row : I → ℕ → ℝ := fun i k =>
    M.weight a i * M.discounted R (M.toState a i) k
  have sm : ∀ i ∈ M.branches a, Summable (row i) :=
    fun i _ => (hS _).mul_left _
  have sr := (summable_nat_add_iff 1).2 (hS q)
  have st : ∀ k, (∑ i ∈ M.branches a, row i k) ≤ R * M.discounted R q (k+1) := by
    intro k
    calc
      _ = M.score a (M.value k) / R^k := by
        unfold score
        rw [div_eq_mul_inv, sum_mul]
        apply sum_congr rfl
        intro i _
        dsimp only [row, discounted]
        rw [div_eq_mul_inv, mul_assoc]
      _ ≤ M.value (k+1) q / R^k := by
        exact div_le_div_of_nonneg_right (M.step ha k) (pow_nonneg hR.le k)
      _ = _ := by unfold discounted; rw [pow_succ]; field_simp
  have hs := (summable_sum sm).tsum_le_tsum st (sr.mul_left R)
  rw [Summable.tsum_finsetSum sm, sr.tsum_mul_left] at hs
  have tail : M.potential R q - 1 = ∑' k, M.discounted R q (k+1) := by
    unfold potential
    rw [(hS q).tsum_eq_zero_add]
    have h0 : M.discounted R q 0 = 1 := by simp [discounted, value]
    rw [h0, add_comm, add_sub_cancel_right]
  rw [tail]
  refine le_trans (le_of_eq ?_) hs
  exact sum_congr rfl fun i _ => ((hS _).tsum_mul_left (M.weight a i)).symm

theorem construct {R : ℝ} (hR : 0 < R)
    (hS : ∀ q, Summable (M.discounted R q)) :
    M.Certificate R (M.potential R) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q
    have h := (hS q).le_tsum 0 fun k _ => M.discounted_nonneg hR q k
    exact lt_of_lt_of_le (by simp [discounted, value]) h
  · intro p q hpq
    exact (hS p).tsum_le_tsum (fun k =>
      div_le_div_of_nonneg_right (M.value_mono k hpq) (pow_nonneg hR.le k)) (hS q)
  · intro q a ha
    exact (M.potential_gap hR hS ha).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hR.le)

/-- A root growth bound is equivalent to positive monotone potentials at
every larger factor. No finite specification of those potentials is assumed. -/
theorem characterize [OrderBot σ] {f : σ → σ} {b r : ℝ} (hb : 0 < b)
    (hs : M.Booster f b) (reach : ∀ q, ∃ d : ℕ, q ≤ f^[d] ⊥) (hr : 0 < r) :
    (∀ k, M.value k ⊥ ≤ r^k) ↔ ∀ R > r, ∃ W, M.Certificate R W := by
  constructor
  · intro hu R hR
    exact ⟨_, M.construct (hr.trans hR) (M.sum_all hb hs reach hr hR hu)⟩
  · intro h k
    have hc : Continuous (fun x : ℝ => x^k) := continuous_id.pow k
    apply ge_of_tendsto (hc.continuousWithinAt (x := r) (s := Set.Ioi r)).tendsto
    filter_upwards [self_mem_nhdsWithin] with R hR
    obtain ⟨W, hW⟩ := h R hR
    exact M.root_bound (hr.trans hR) hW k

def bump (q : ℕ × ℕ) : ℕ × ℕ := (q.1 + 1, q.2 + 1)

theorem bump_iter (p : ℕ × ℕ) (d : ℕ) :
    bump^[d] p = (p.1 + d, p.2 + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

variable (T : System (ℕ × ℕ) A I)

theorem reach_both (q : ℕ × ℕ) : ∃ d : ℕ, q ≤ bump^[d] ⊥ := by
  refine ⟨max q.1 q.2, ?_⟩
  rw [bump_iter]
  change q.1 ≤ 0 + max q.1 q.2 ∧ q.2 ≤ 0 + max q.1 q.2
  rw [zero_add]
  exact ⟨le_max_left _ _, le_max_right _ _⟩

theorem two_counters {b r : ℝ} (hb : 0 < b) (hs : T.Booster bump b) (hr : 0 < r) :
    (∀ k, T.value k ⊥ ≤ r^k) ↔ ∀ R > r, ∃ W, T.Certificate R W :=
  T.characterize hb hs reach_both hr

/-- The logarithmic potential has the stated band of increments for
ordered pairs. The logarithm base is immaterial. -/
theorem log_band {b r R : ℝ} (hb : 0 < b) (hs : T.Booster bump b)
    (hr : 0 < r) (hlt : r < R) (hu : ∀ k, T.value k ⊥ ≤ r^k)
    {p q : ℕ × ℕ} (hpq : p ≤ q) :
    0 ≤ Real.log (T.potential R q) - Real.log (T.potential R p) ∧
    Real.log (T.potential R q) - Real.log (T.potential R p) ≤
      (max (q.1 - p.1) (q.2 - p.2) : ℕ) * (Real.log R - Real.log b) := by
  let d := max (q.1 - p.1) (q.2 - p.2)
  have he : q ≤ bump^[d] p := by
    rw [bump_iter]
    change q.1 ≤ p.1 + d ∧ q.2 ≤ p.2 + d
    dsimp [d]
    omega
  have hR := hr.trans hlt
  have hS := T.sum_all hb hs reach_both hr hlt hu
  have hc := T.construct hR hS
  have hw := hc.1 p
  have hupp := Real.log_le_log (hc.1 q) (T.potential_lift hb hs hR hS d he)
  rw [Real.log_mul (by positivity) hw.ne', Real.log_pow, Real.log_div hR.ne' hb.ne'] at hupp
  exact ⟨sub_nonneg.mpr (Real.log_le_log hw (hc.2.1 hpq)), (sub_le_iff_le_add).2 hupp⟩

end System

end
end Escape.Pressure
