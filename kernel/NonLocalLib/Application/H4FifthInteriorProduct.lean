module

public import NonLocalLib.Application.H4FifthInteriorFubini
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Spatial integrability of the time derivative and of its fractional integral
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real
namespace Unique
variable {D : Type*} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D]
    [CompactSpace D] {ν : Measure D} [IsFiniteMeasure ν]
    {u d : ℝ × D → ℝ} {β t a : ℝ} {ψ : C(D,ℝ)}



namespace Interior

variable (h : Interior ν β u d)
include h

theorem product_deriv (ψ : C(D,ℝ)) (ht : 0 < t) :
    Integrable (fun z => ψ z * d (t,z)) ν := by
  obtain ⟨M,_,hb⟩ := h.growth
  have hi := (test_int ν ψ).norm.mul_const (M*t^(β-1))
  have hm : Measurable (fun z => ψ z * d (t,z)) :=
    ψ.continuous.measurable.mul (h.measurable.comp (measurable_const.prodMk measurable_id))
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards [hb] with z hz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hz t ht) (norm_nonneg _)

theorem product_caputo (hβ : β ∈ Ioo (0:ℝ) 1) (ψ : C(D,ℝ)) (ht : 0 < t) :
    Integrable (fun z => ψ z * conv (kernel β) (fun r => d (r,z)) t) ν := by
  have hi := (h.integrable hβ ψ ht).integral_prod_left
  simp only [conv,intervalIntegral.integral_of_le ht.le,integral_Ioc_eq_integral_Ioo]
  simp_rw [integral_const_mul (ψ _)] at hi
  exact hi

#print axioms product_deriv
#print axioms product_caputo

end Interior
end Unique

end NonLocalLib.Application.H4.Fifth
