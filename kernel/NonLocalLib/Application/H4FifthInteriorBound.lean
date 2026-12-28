module

public import NonLocalLib.Application.H4FifthInterior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Laplace integrability of the projected interior derivative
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

theorem test_good (hβ : 0 < β) (ψ : C(D,ℝ)) : Good (testValue ν ψ d) := by
  obtain ⟨M,hM,hb⟩ := h.growth
  intro a ha
  let N := (∫ z, ‖ψ z‖ ∂ν)*M
  have hm : Measurable (weighted a (testValue ν ψ d)) :=
    (measurable_const.mul measurable_id).exp.smul (test_meas h.measurable ψ)
  apply ((power_integral hβ ha).mul_const N).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hh : ‖testValue ν ψ d s‖ ≤ N*s^(β-1) := by
    have he : N*s^(β-1) = ∫ z, ‖ψ z‖*(M*s^(β-1)) ∂ν := by
      rw [integral_mul_const]
      unfold N
      ring
    rw [he]
    refine norm_integral_le_of_norm_le ((test_int ν ψ).norm.mul_const _) ?_
    filter_upwards [hb] with z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hz _ hs) (norm_nonneg _)
  change ‖weighted a (testValue ν ψ d) s‖ ≤ s^(β-1) * exp (-(a*s)) * N
  rw [weighted,norm_smul,Real.norm_of_nonneg (exp_pos _).le,neg_mul]
  exact (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans_eq (by ring)

theorem time (hβ : β ∈ Ioo (0:ℝ) 1) (ψ : C(D,ℝ)) :
    Time (testValue ν ψ u) (testValue ν ψ d) :=
  ⟨h.curve ψ,h.test_good hβ.1 ψ,fun _ => h.test_derivative hβ.2 ψ⟩

#print axioms time

end Interior
end Unique

end NonLocalLib.Application.H4.Fifth
