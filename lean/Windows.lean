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

/-- Maximum excess over all initial intervals, including the empty one. -/
def excess (t : ℝ) : List ℝ → ℝ
  | [] => 0
  | a :: xs => max 0 (a - t + excess t xs)

def badStarts (t : ℝ) : List ℝ → ℕ
  | [] => 0
  | a :: xs => (if 0 < excess t (a :: xs) then 1 else 0) + badStarts t xs

theorem excess_nonneg (t : ℝ) (xs : List ℝ) : 0 ≤ excess t xs := by
  cases xs with
  | nil => simp [excess]
  | cons a xs => exact le_max_left _ _

theorem excess_prefix (t : ℝ) (xs : List ℝ) (j : ℕ) :
    (xs.take j).sum - ((xs.take j).length : ℝ) * t ≤ excess t xs := by
  induction xs generalizing j with
  | nil => simp [excess]
  | cons x xs ih =>
    cases j with
    | zero => simpa using excess_nonneg t (x :: xs)
    | succ k =>
      simp only [List.take_succ_cons, List.sum_cons, List.length_cons,
        Nat.cast_add, Nat.cast_one, excess]
      exact le_trans (by linarith [ih k] : _ ≤ x - t + excess t xs)
        (le_max_right _ _)

theorem excess_attained (t : ℝ) (xs : List ℝ) :
    ∃ j : ℕ, excess t xs = (xs.take j).sum - ((xs.take j).length : ℝ) * t := by
  induction xs with
  | nil => exact ⟨0, by simp [excess]⟩
  | cons x xs ih =>
    rcases le_total (x-t+excess t xs) 0 with h|h
    · exact ⟨0, by simp [excess, h]⟩
    · obtain ⟨k, hk⟩ := ih
      refine ⟨k+1, ?_⟩
      rw [excess, max_eq_right h, hk]
      simp only [List.take_succ_cons, List.sum_cons, List.length_cons,
        Nat.cast_add, Nat.cast_one]
      ring

theorem excessive_iff (t : ℝ) (xs : List ℝ) :
    0 < excess t xs ↔
      ∃ j : ℕ, ((xs.take j).length : ℝ) * t < (xs.take j).sum := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := excess_attained t xs
    exact ⟨k, by linarith⟩
  · rintro ⟨j,h⟩
    linarith [excess_prefix t xs j]

theorem maximal_budget (t : ℝ) (xs : List ℝ) (hp : ∀ a ∈ xs, 0 ≤ a) :
    t * (badStarts t xs : ℝ) + excess t xs ≤ xs.sum := by
  induction xs with
  | nil => simp [badStarts, excess]
  | cons a xs ih =>
    have h := ih (fun x hx => hp x (by simp [hx]))
    have ha := hp a (by simp)
    rw [badStarts, List.sum_cons, Nat.cast_add]
    by_cases he : 0 < excess t (a :: xs)
    · have hpos : 0 < a - t + excess t xs := by simpa [excess] using he
      simp only [he, ↓reduceIte, Nat.cast_one]
      rw [excess, max_eq_right hpos.le]
      linarith
    · have hzero := le_antisymm (le_of_not_gt he) (excess_nonneg _ _)
      simp only [he, ↓reduceIte, Nat.cast_zero]
      rw [hzero]
      linarith [excess_nonneg t xs]

theorem maximal (t : ℝ) (xs : List ℝ) (hp : ∀ a ∈ xs, 0 ≤ a) :
    t * (badStarts t xs : ℝ) ≤ xs.sum := by
  linarith [excess_nonneg t xs, maximal_budget t xs hp]

end
end Escape
