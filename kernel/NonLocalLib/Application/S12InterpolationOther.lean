module

public import NonLocalLib.Application.S12InterpolationAxes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Cross-axis derivatives of the four-point rules

When the sampling coordinate differs from the differentiation
coordinate, the cell, knot and weights are constant along
the derivative line. This also applies to the first-derivative
rule, which is needed for mixed second derivatives.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι]
variable {h x : ι → ℝ} {i j : ι} {u v : ScalarMap ι}

theorem Partial.off_V (a : Partial j u v) (ne : j ≠ i) (h : ι → ℝ) :
    Partial j (V h i u) (V h i v) := by
  intro x t
  unfold line
  let s := localCoord (h i) (x i)
  have d (k : ℝ) := partial_data ne a h x k t
  have d₁ := (d (-1)).const_mul ((1-s)^3)
  have d₂ := (d 0).const_mul (4-6*s^2+3*s^3)
  have d₃ := (d 1).const_mul (4-6*(1-s)^2+3*(1-s)^3)
  have d₄ := (d 2).const_mul (s^3)
  simpa only [V,liftRow,line,update_of_ne ne.symm,interpolate,value,s] using!
    ((((d₁.fun_add d₂).fun_add d₃).fun_add d₄).div_const 6)

theorem Partial.off_G (a : Partial j u v) (ne : j ≠ i) (h : ι → ℝ) :
    Partial j (G h i u) (G h i v) := by
  intro x t
  unfold line
  let s := localCoord (h i) (x i)
  have d (k : ℝ) := partial_data ne a h x k t
  have d₁ := ((d 0).fun_sub (d (-1))).const_mul ((1-s)^2/2)
  have d₂ := ((d 1).fun_sub (d 0)).const_mul (1/2+s-s^2)
  have d₃ := ((d 2).fun_sub (d 1)).const_mul (s^2/2)
  simpa only [G,liftRow,line,update_of_ne ne.symm,gradient,NonLocalLib.Kernel.CubicSpline.slope,s]
    using! (((d₁.fun_add d₂).fun_add d₃).div_const (h i))

theorem V_sub (h : ι → ℝ) (i : ι) (u v : ScalarMap ι) :
    V h i (u-v) = V h i u - V h i v := by
  funext x
  simp only [V,liftRow,interpolate,value,data,line,Pi.sub_apply]
  ring

theorem V_comm (ne : j ≠ i) (h : ι → ℝ) (u : ScalarMap ι) :
    V h j (V h i u) = V h i (V h j u) := by
  funext x
  simp only [V,liftRow,interpolate,value,data,line,update_of_ne ne,update_of_ne ne.symm,
    update_comm ne]
  ring

#print axioms Partial.off_V
#print axioms Partial.off_G

end NonLocalLib.Application.S12.Interpolation
