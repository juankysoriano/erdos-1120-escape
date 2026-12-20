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

/-- The nonnegative integrand in the relative entropy of finite measures. -/
def loss (a b : ℝ) := a * log (a / b) - a + b

theorem hellinger {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < a → 0 < b) :
    (√a - √b)^2 ≤ loss a b := by
  rcases ha.eq_or_lt with h | h
  · subst a
    simp [loss, Real.sq_sqrt hb]
  have h' := hs h
  have sa := sqrt_pos_of_pos h
  have sb := sqrt_pos_of_pos h'
  have r := log_le_sub_one_of_pos (div_pos sb sa)
  rw [log_div sb.ne' sa.ne', log_sqrt hb, log_sqrt ha] at r
  have r' := mul_le_mul_of_nonneg_left r ha
  have eq : a * (√b / √a - 1) = √a * √b - a := by
    rw [mul_sub, mul_one, ← mul_div_assoc, div_eq_iff sa.ne' |>.mpr
      (show a * √b = √a * √b * √a by nlinarith [congrArg (· * √b) (sq_sqrt ha)])]
  rw [eq] at r'
  unfold loss
  rw [log_div h.ne' h'.ne']
  nlinarith [sq_sqrt ha, sq_sqrt hb]

theorem scalar {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < a → 0 < b)
    (ht : 0 ≤ t) :
    t * (a * |log (a/b)|) ≤ t^2 * (a+b) + (t+1) * loss a b := by
  have h := hellinger ha hb hs
  have h0 := le_trans (sq_nonneg _) h
  have h1 : a * |log (a/b)| ≤ loss a b + |a-b| := by
    rw [← abs_of_nonneg ha, ← abs_mul, abs_of_nonneg ha]
    rw [abs_le]
    constructor
    · have h2 : a * log (a/b) = loss a b + (a-b) := by unfold loss; ring
      linarith [neg_le_abs (a-b)]
    · unfold loss
      linarith [le_abs_self (a-b)]
  have h2 : t^2 * (√a + √b)^2 ≤ 2*t^2*(a+b) := by
    have e : (√a + √b)^2 ≤ 2*(a+b) := by
      nlinarith [sq_sqrt ha, sq_sqrt hb, sq_nonneg (√a - √b)]
    nlinarith [mul_le_mul_of_nonneg_left e (sq_nonneg t)]
  have h3 : t * |a-b| ≤ t^2*(a+b) + loss a b := by
    rw [← abs_of_nonneg ht, ← abs_mul, abs_of_nonneg ht, abs_le]
    have e : t*(a-b) = t*(√a + √b)*(√a - √b) := by
      rw [mul_assoc, ← sq_sub_sq, sq_sqrt ha, sq_sqrt hb]
    rw [e]
    constructor <;> nlinarith [sq_nonneg (t*(√a+√b) - (√a-√b)),
      sq_nonneg (t*(√a+√b) + (√a-√b)), sq_nonneg (√a - √b)]
  nlinarith [mul_le_mul_of_nonneg_left h1 ht]

/-- Two conditional probability vectors on the same four children. -/
structure Split where
  p : Fin 4 → ℝ
  q : Fin 4 → ℝ
  p_nonneg : ∀ i, 0 ≤ p i
  q_nonneg : ∀ i, 0 ≤ q i
  supported : ∀ i, 0 < p i → 0 < q i
  p_total : ∑ i, p i = 1
  q_total : ∑ i, q i = 1

def Split.entropy (s : Split) := ∑ i, s.p i * log (s.p i / s.q i)
def Split.absolute (s : Split) := ∑ i, s.p i * |log (s.p i / s.q i)|

theorem one_split (s : Split) {t : ℝ} (ht : 0 ≤ t) :
    t * s.absolute ≤ 2*t^2 + (t+1) * s.entropy := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    scalar (s.p_nonneg i) (s.q_nonneg i) (s.supported i) ht
  simp only [← mul_sum, sum_add_distrib, loss, sum_sub_distrib,
    s.p_total, s.q_total] at h
  unfold Split.absolute Split.entropy
  linarith

/-- A finite tree of pairs of laws. The leaves can be at different depths.
Conditional laws on subtrees of zero mass can be chosen arbitrarily. -/
inductive Tree where
  | leaf
  | node (s : Split) (next : Fin 4 → Tree)

namespace Tree

def cost (f : Split → ℝ) : Tree → ℝ
  | .leaf => 0
  | .node s next => f s + ∑ i, s.p i * cost f (next i)

/-- The (unnormalized) sum of a log(a/b) over terminal cells, with incoming
masses a and b. Both masses split multiplicatively down each branch. -/
def leaves : Tree → ℝ → ℝ → ℝ
  | .leaf, a, b => a * log (a/b)
  | .node s next, a, b => ∑ i, leaves (next i) (a * s.p i) (b * s.q i)

theorem log_step {a b x y : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x)
    (hb : 0 < a → 0 < b) (hy : 0 < x → 0 < y) :
    (a*x) * log ((a*x)/(b*y)) = (a*x)*(log (a/b) + log (x/y)) := by
  rcases ha.eq_or_lt with h | h
  · subst a; simp
  rcases hx.eq_or_lt with k | k
  · subst x; simp
  have t := hb h
  have u := hy k
  rw [log_div (mul_pos h k).ne' (mul_pos t u).ne', log_mul h.ne' k.ne',
    log_mul t.ne' u.ne', log_div h.ne' t.ne', log_div k.ne' u.ne']
  ring

theorem chain (T : Tree) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 < a → 0 < b) :
    T.leaves a b = a * log (a/b) + a * T.cost Split.entropy := by
  induction T generalizing a b with
  | leaf => simp [leaves, cost]
  | node s next ih =>
    rw [leaves, cost]
    calc
      _ = ∑ i, ((a * log (a/b)) * s.p i +
                (a * (s.p i * log (s.p i / s.q i)) +
                 a * (s.p i * (next i).cost Split.entropy))) := by
        apply sum_congr rfl
        intro i _
        have hh : 0 < a * s.p i → 0 < b * s.q i := by
          intro h
          rcases mul_pos_iff.mp h with h' | h'
          · exact mul_pos (hs h'.1) (s.supported i h'.2)
          · exact False.elim (ha.not_gt h'.1)
        rw [ih i (mul_nonneg ha (s.p_nonneg i)) (mul_nonneg hb (s.q_nonneg i)) hh,
          log_step ha (s.p_nonneg i) hs (s.supported i)]
        ring
      _ = _ := by
        unfold Split.entropy
        simp only [sum_add_distrib, ← mul_sum, s.p_total]
        ring

theorem total_cost (T : Tree) {t : ℝ} (ht : 0 ≤ t) :
    t * T.cost Split.absolute ≤ 2*t^2 * T.cost (fun _ => 1) +
      (t+1) * T.cost Split.entropy := by
  induction T with
  | leaf => simp [cost]
  | node s next ih =>
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left (ih i) (s.p_nonneg i)
    simp only [mul_add, mul_left_comm (s.p _) t, mul_left_comm (s.p _) (2*t^2),
      mul_left_comm (s.p _) (t+1), sum_add_distrib, ← mul_sum] at h
    rw [cost, cost, cost]
    linarith [one_split s ht]

/-- Expected sum of absolute changes of log likelihood along the path.
Only the terminal relative entropy and expected path length enter the bound. -/
theorem entropy_variation (T : Tree) {t : ℝ} (ht : 0 ≤ t) :
    t * T.cost Split.absolute ≤ 2*t^2 * T.cost (fun _ => 1) +
      (t+1) * T.leaves 1 1 := by
  rw [chain T zero_le_one zero_le_one (fun _ => zero_lt_one)]
  simpa using total_cost T ht

end Tree
end
end Escape
