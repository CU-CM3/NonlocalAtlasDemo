module

public import NonLocalLib.Kernel.ReflectedLoad
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Data for the fixed-ratio constant-element example

Tao, Tian and Du (2017), Eq. (27) and §5.4, p. 296.
The local target has zero slopes at both ends. Its forcing
is −u″. We use the box profile in the normalized convention
of the continuum development.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N3.Figure

open MeasureTheory Set Filter Topology Function
open NonLocalLib.Kernel NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Isotropic NonLocalLib.Kernel.ReflectedLoad
open scoped Classical

local notation "J" => Ioo (0 : ℝ) 1
local notation "μ" => volume.restrict J

def target (x : ℝ) := x^2*(1-x)^2
def slope (x : ℝ) := 2*x-6*x^2+4*x^3
def force (x : ℝ) := -2+12*x-12*x^2
def box (t : ℝ) : ℝ := if t ≤ 1 then 3/2 else 0

theorem target_deriv (x : ℝ) : HasDerivAt target (slope x) x := by
  convert ((hasDerivAt_id' x).pow 2).mul (((hasDerivAt_id' x).const_sub 1).pow 2)
    using 1
  · rfl
  · norm_num [slope]; ring

theorem slope_deriv (x : ℝ) : HasDerivAt slope (-force x) x := by
  have d := hasDerivAt_id' x
  convert ((d.const_mul 2).sub ((d.pow 2).const_mul 6)).add ((d.pow 3).const_mul 4)
    using 1
  · funext y
    simp [slope]
  · norm_num [force]; ring

theorem endpoints : slope 0 = 0 ∧ slope 1 = 0 := by norm_num [slope]

theorem box_profile : Profile ℝ box := by
  have e : (fun t : ℝ => box ‖t‖ * ‖t‖^2) =
      (Icc (-1:ℝ) 1).indicator (fun t => 3/2*t^2) := by
    funext t
    simp [box, Real.norm_eq_abs, abs_le, sq_abs, Set.indicator,ite_mul]
  refine ⟨?_,fun t _ => ?_,fun t ht => by simp [box,not_le.mpr ht],?_,?_⟩
  · exact Measurable.ite (measurableSet_le measurable_id measurable_const)
      measurable_const measurable_const
  · unfold box
    split <;> norm_num
  · rw [e]
    exact IntegrableOn.integrable_indicator
      ((show Continuous (fun t : ℝ => 3/2*t^2) by fun_prop).integrableOn_Icc)
      measurableSet_Icc
  · rw [e,integral_indicator measurableSet_Icc, integral_const_mul,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
      integral_pow,Module.finrank_self]
    norm_num

theorem force_mem : MemLp force 2 μ := by
  have h : Continuous force := by unfold force; fun_prop
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (h.continuousOn : ContinuousOn force (Icc 0 1))
  refine MemLp.of_bound h.aestronglyMeasurable B ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hB x (Ioo_subset_Icc_self hx)

#print axioms box_profile

end NonLocalLib.Application.N3.Figure
