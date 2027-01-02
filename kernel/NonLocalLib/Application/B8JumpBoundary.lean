module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import NonLocalLib.Kernel.JumpFormSupport
public import NonLocalLib.Kernel.JumpFormClosure
public import NonLocalLib.Application.B8JumpKernel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# B8 · integrating the endpoint singularities
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.B8.Jump

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.JumpForm

variable {l r x y α c T : ℝ}

def density (l r α c x : ℝ) := c/α*(x-l)^(-α)+c/α*(r-x)^(-α)

def scale (α c : ℝ) := 4*c/(α*(1-α))

theorem scale_pos (hc : 0 < c) (ha : 0 < α) (ha' : α < 1) :
    0 < scale α c := div_pos (by positivity) (mul_pos ha (sub_pos.mpr ha'))

theorem profile (ha : α < 1) (hl : l < r) (c : ℝ) :
    IntegrableOn (density l r α c) (Ioo l r) ∧
      ∫ x in Ioo l r, density l r α c x = scale α c*(r-l)^(1-α)/2 := by
  have hh : -1 < -α := by linarith
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r-l) hh
  have h₁ : IntervalIntegrable (fun x => (x-l)^(-α)) volume l r := by
    simpa using hi.comp_sub_right l
  have h₂ : IntervalIntegrable (fun x => (r-x)^(-α)) volume l r := by
    simpa using (hi.comp_sub_left r).symm
  have he : IntervalIntegrable (density l r α c) volume l r :=
    (h₁.const_mul (c/α)).add (h₂.const_mul (c/α))
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le hl.le).mp he).mono_set
    Ioo_subset_Ioc_self,?_⟩
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hl.le]
  unfold density scale
  rw [intervalIntegral.integral_add (h₁.const_mul _) (h₂.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun x => x^(-α)),
    intervalIntegral.integral_comp_sub_left (fun x => x^(-α)),sub_self,sub_self,
    integral_rpow (.inl hh),show -α+1 = 1-α by ring,Real.zero_rpow (sub_pos.mpr ha).ne']
  rw [div_mul_eq_div_div]
  ring

end NonLocalLib.Application.B8.Jump
