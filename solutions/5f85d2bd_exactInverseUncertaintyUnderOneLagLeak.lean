-- Prove2Me Theorem: MindUpload.LagLeakInverse.exactInverseUncertaintyUnderOneLagLeak
-- URL: https://prove2.me/theorems/5f85d2bd-0b40-5120-b5f2-1faf97c5257e

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MindUpload.LagLeakInverse

def radius (a e : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => e+a*radius a e n

def plausibleGap (a e : ℝ) (d : ℕ → ℝ) : Prop :=
  d 0 = 0 ∧ ∀ n, |d (n+1) + a*d n| ≤ e

private lemma radius_zero (a e : ℝ) : radius a e 0 = 0 := by simp [radius]
private lemma radius_succ (a e : ℝ) (n : ℕ) : radius a e (n+1) = e + a*radius a e n := by simp [radius]

private lemma radius_nonneg (a e : ℝ) (ha : 0 ≤ a) (he : 0 ≤ e) : ∀ n, 0 ≤ radius a e n := by
  intro n
  induction n with
  | zero => simp [radius_zero]
  | succ n ih =>
    rw [radius_succ]
    linarith [mul_nonneg ha ih]

private lemma abs_neg_one_pow (n : ℕ) : |(-1:ℝ)^n| = 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, abs_mul, ih, abs_neg, abs_one, one_mul]

theorem exactInverseUncertaintyUnderOneLagLeak (a e : ℝ) (ha : 0 ≤ a) (he : 0 ≤ e) :
    (∀ d, plausibleGap a e d → ∀ n, |d n| ≤ radius a e n) ∧
    (∃ d, plausibleGap a e d ∧ ∀ n, |d n| = radius a e n) := by
  constructor
  · intro d hd n
    obtain ⟨hd0, hd1⟩ := hd
    induction n with
    | zero => simp [hd0, radius_zero]
    | succ n ih =>
      have hx := abs_le.mp (hd1 n)
      have hmul : |a*d n| = a*|d n| := by
        rw [abs_mul, abs_of_nonneg ha]
      have hbound : |a*d n| ≤ a*radius a e n := by
        rw [hmul]
        exact mul_le_mul_of_nonneg_left ih ha
      have hbound' := abs_le.mp hbound
      rw [radius_succ]
      apply abs_le.mpr
      constructor
      · linarith
      · linarith
  · refine ⟨fun n => (-1:ℝ)^n * radius a e n, ?_, ?_⟩
    · constructor
      · simp [radius_zero]
      · intro n
        show |(-1:ℝ)^(n+1) * radius a e (n+1) + a * ((-1:ℝ)^n * radius a e n)| ≤ e
        have hcalc :
            (-1:ℝ)^(n+1) * radius a e (n+1) + a * ((-1:ℝ)^n * radius a e n) =
              (-1:ℝ)^n * (-e) := by
          rw [radius_succ, pow_succ]
          ring
        rw [hcalc]
        simp [abs_mul, abs_neg_one_pow n, abs_neg, abs_of_nonneg he]
    · intro n
      show |(-1:ℝ)^n * radius a e n| = radius a e n
      have hnonneg := radius_nonneg a e ha he n
      simp [abs_mul, abs_neg_one_pow n, abs_of_nonneg hnonneg]

end MindUpload.LagLeakInverse
