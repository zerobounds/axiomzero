-- Prove2Me Theorem: MindUpload.QuadraticCounterbalance.uniqueQuadraticNeutralEightTrialDesign
-- URL: https://prove2.me/theorems/9597843f-8cf4-5d91-8b9a-c3ac0007dbbf

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace MindUpload.QuadraticCounterbalance

def s (b : Bool) : ℤ := if b then 1 else -1

def Balanced (b c d e f g h : Bool) : Prop :=
  let B := s b; let C := s c; let D := s d; let E := s e
  let F := s f; let G := s g; let H := s h
  1+B+C+D+E+F+G+H=0 ∧
  B+2*C+3*D+4*E+5*F+6*G+7*H=0 ∧
  B+4*C+9*D+16*E+25*F+36*G+49*H=0

def Delta3 (a b c d : ℝ) : ℝ := -a+3*b-3*c+d

def Robust (M F : ℝ) : Prop :=
  ∀ a b c d e f g h : ℝ,
    |Delta3 a b c d| ≤ M → |Delta3 b c d e| ≤ M →
    |Delta3 c d e f| ≤ M → |Delta3 d e f g| ≤ M →
    |Delta3 e f g h| ≤ M →
    |a-b-c+d-e+f+g-h| ≤ 4*F

private lemma first_unique :
    ∀ b c d e f g h : Bool, Balanced b c d e f g h ↔
      (b,c,d,e,f,g,h) = (false,false,true,false,true,true,false) := by
  intros b c d e f g h
  unfold Balanced
  simp only [s]
  cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;>
    first
    | omega
    | decide

private lemma robust_upper (M F : ℝ) (hF : 2*M ≤ F) : Robust M F := by
  intro a b c d e f g h h0 h1 h2 h3 h4
  have hL : a-b-c+d-e+f+g-h =
      -(Delta3 a b c d + 2*Delta3 b c d e + 2*Delta3 c d e f + 2*Delta3 d e f g + Delta3 e f g h) := by
    simp only [Delta3]
    linarith
  rw [hL]
  have h0' := abs_le.mp h0
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  have h3' := abs_le.mp h3
  have h4' := abs_le.mp h4
  have hbound : |-(Delta3 a b c d + 2*Delta3 b c d e + 2*Delta3 c d e f + 2*Delta3 d e f g + Delta3 e f g h)| ≤ 8*M := by
    rw [abs_le]
    constructor <;> linarith
  linarith

private lemma robust_lower (M F : ℝ) (hM : 0 ≤ M) (hR : Robust M F) : 2*M ≤ F := by
  have h := hR 0 0 0 (-M) (-4*M) (-10*M) (-20*M) (-35*M)
  have c0 : |Delta3 0 0 0 (-M)| ≤ M := by
    simp only [Delta3]
    rw [abs_le]
    constructor <;> linarith
  have c1 : |Delta3 0 0 (-M) (-4*M)| ≤ M := by
    simp only [Delta3]
    rw [abs_le]
    constructor <;> linarith
  have c2 : |Delta3 0 (-M) (-4*M) (-10*M)| ≤ M := by
    simp only [Delta3]
    rw [abs_le]
    constructor <;> linarith
  have c3 : |Delta3 (-M) (-4*M) (-10*M) (-20*M)| ≤ M := by
    simp only [Delta3]
    rw [abs_le]
    constructor <;> linarith
  have c4 : |Delta3 (-4*M) (-10*M) (-20*M) (-35*M)| ≤ M := by
    simp only [Delta3]
    rw [abs_le]
    constructor <;> linarith
  have hL := h c0 c1 c2 c3 c4
  have hsum : (0:ℝ)-0-0+(-M)-(-4*M)+(-10*M)+(-20*M)-(-35*M) = 8*M := by linarith
  rw [hsum] at hL
  have hnonneg : 0 ≤ (8:ℝ)*M := by linarith
  rw [abs_of_nonneg hnonneg] at hL
  linarith

theorem uniqueQuadraticNeutralEightTrialDesign (M F : ℝ) (hM : 0 ≤ M) :
    (∀ b c d e f g h : Bool, Balanced b c d e f g h ↔
      (b,c,d,e,f,g,h) = (false,false,true,false,true,true,false)) ∧
    (Robust M F ↔ 2*M ≤ F) := by
  constructor
  · exact first_unique
  · constructor
    · exact robust_lower M F hM
    · exact robust_upper M F

end MindUpload.QuadraticCounterbalance
