module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# S08 · checking the two-normal reconstruction at a straight corner

Use the orientation of Section 7, with n₁=(0,1), n₂=(s,−c),
p₁=(1,0) and p₂=(−c,−s). Center a quadratic at the interior
evaluation point. A, B, C are its Hessian entries. The distances
from the evaluation point to its two projections are arbitrary.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S08.Corner
open Real

def quadratic (u v A B C x y : ℝ) :=
  u*x + v*y + (A*x^2 + 2*B*x*y + C*y^2)/2

def normal₂ (A B C s c : ℝ) := A*s^2 - 2*B*c*s + C*c^2
def tangent₂ (A B C s c : ℝ) := A*c^2 + 2*B*c*s + C*s^2
def slope₂ (A B C s c : ℝ) := -c*s*A + (c^2-s^2)*B + c*s*C

theorem mixed {s c : ℝ} (hc : s^2+c^2=1) (hs : s ≠ 0) (A B C : ℝ) :
    (B - slope₂ A B C s c + (-(A+C))*s*c) / (2*s) = s*B - c*C := by
  rw [div_eq_iff (mul_ne_zero (by norm_num) hs)]
  unfold slope₂
  linear_combination -B*hc

theorem trace_eq {s c : ℝ} (hc : s^2+c^2=1) (A B C : ℝ) :
    A + C - tangent₂ A B C s c = normal₂ A B C s c := by
  unfold tangent₂ normal₂
  linear_combination -(A+C)*hc

def reconstruct (s c d e g₁ g₂ b₁ b₂ f T₁ T₂ dg₁ dg₂ : ℝ) :=
  d*g₁ + e*g₂ + (d^2/2 - b₁*d)*(-f-T₁) +
  (e^2/2 - b₂*e)*(-f-T₂) + d*e*((dg₁-dg₂+f*s*c)/(2*s))

-- claim: S08-result-3@1
/-- Page S841, quadratic test of the expansion after (7.2).
The two normal fluxes are evaluated at the projected points,
including their two tangential derivatives. This checks the
mixed coefficient for every nondegenerate angle. It does not
establish coercivity or reproduce a numerical convergence rate. -/
theorem quadratic_corner (θ u v A B C x y b₁ b₂ : ℝ) (hs : sin θ ≠ 0) :
    let s := sin θ
    let c := cos θ
    let e := x / s
    let d := c/s*x + y
    let g₁ := v + b₁*C
    let g₂ := s*u-c*v + b₂*normal₂ A B C s c
    quadratic u v A B C x y =
      reconstruct s c d e g₁ g₂ b₁ b₂ (-(A+C)) A (tangent₂ A B C s c)
        B (slope₂ A B C s c) := by
  dsimp only
  have h := sin_sq_add_cos_sq θ
  unfold reconstruct
  rw [mixed h hs,neg_neg,trace_eq h]
  unfold normal₂ quadratic
  field_simp
  ring

#print axioms quadratic_corner
end NonLocalLib.Application.S08.Corner
