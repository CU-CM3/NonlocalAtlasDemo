module

public import NonLocalLib.Application.N11ElementSum
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# N11 · Exact affine-element mass in reference coordinates

The triangle has reference vertices (0,0), (1,0), (0,1). The
Jacobian for a physical triangle of area A is 2A. Replacing an
eliminated nodal degree by zero implements the Dirichlet constraint.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.Elements

open MeasureTheory

theorem cubic (a b c d r : ℝ) :
    (∫ t in (0:ℝ)..r, a + b*t^1 + c*t^2 + d*t^3) =
    a*r + b*r^2/2 + c*r^3/3 + d*r^4/4 := by
  rw [intervalIntegral.integral_add,intervalIntegral.integral_add,intervalIntegral.integral_add,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_pow,integral_pow,integral_pow,smul_eq_mul]
  · norm_num
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem strip (a b r : ℝ) :
    (∫ t in (0:ℝ)..r, (a + b*t)^2) = a^2*r + a*b*r^2 + b^2*r^3/3 := by
  have h : (fun t : ℝ => (a+b*t)^2) =
      (fun t => a^2 + (2*a*b)*t^1 + b^2*t^2 + 0*t^3) := by ext; ring
  rw [h,cubic]
  ring

theorem reference (a b c : ℝ) :
    (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1-x, (a*(1-x-y) + b*x + c*y)^2) =
      (a^2+b^2+c^2+(a+b+c)^2)/24 := by
  let u := b-a
  let v := c-a
  let A := a^2+a*v+v^2/3
  let B := 2*a*u-a^2 + u*v-2*a*v-v^2
  let C := u^2-2*a*u+a*v-2*u*v+v^2
  let D := -u^2+u*v-v^2/3
  have h (x : ℝ) : (∫ y in (0:ℝ)..1-x, (a*(1-x-y) + b*x + c*y)^2) =
      A + B*x^1 + C*x^2 + D*x^3 := by
    have lift : (fun y : ℝ => (a*(1-x-y) + b*x + c*y)^2) =
        fun y => ((a+u*x)+v*y)^2 := by ext; unfold u v; ring
    rw [lift,strip]
    unfold A B C D
    ring
  simp_rw [h]
  rw [cubic]
  unfold A B C D u v
  ring

-- claim: N11-t10@1
/-- In the reference triangle, directly integrate the square of the
affine function. The factor 2A is the physical area Jacobian. -/
theorem local_mass (A : ℝ) (u : Fin 3 → ℝ) :
    2*A * (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1-x, (u 0*(1-x-y) + u 1*x + u 2*y)^2) =
      mass A Finset.univ u := by
  rw [reference,mass,nodal,Fin.sum_univ_three,Fin.sum_univ_three]
  ring

#print axioms reference
#print axioms local_mass

end NonLocalLib.Application.N11.Elements
