module

public import NonLocalLib.Application.A7FifthLogScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Pointwise limit on every nonzero rescaled ray

The quotient of the loss and the expansion scale gives the log
coefficient. The time scaling contributes the factor one half.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup
namespace NonLocalLib.Application.A7.Fifth

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {U : Set X} {J : X → ℝ}
open Real Topology Module NonLocalLib.Kernel.Convolution
open scoped FourierTransform RealInnerProductSpace ComplexConjugate
variable {a A b r t : ℝ} {x ξ : X}

variable {c : ℝ}

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem log_heat_eq (c : ℝ) (ht : 1 < t) (ξ : X) :
    logHeat c * log t * ‖(scale t)⁻¹ • ξ‖ ^ (2:ℝ) * t =
      c / 2 * (2*π * ‖ξ‖) ^ 2 := by
  have hp : 0 < t := zero_lt_one.trans ht
  have hl := log_pos ht
  rw [scaled_norm ht,logHeat,coefficientInCycles,Real.rpow_two,Real.rpow_two,
    div_pow,scale,Real.sq_sqrt (mul_pos hp hl).le]
  field_simp

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem shape_limit (ξ : X) :
    Tendsto (fun t => shape ‖(scale t)⁻¹ • ξ‖ * t) atTop
      (𝓝 ((2*π * ‖ξ‖) ^ 2 / 2)) := by
  have hh := (A7Limits.rescale (2*π * ‖ξ‖)).neg
  rw [← neg_div,neg_neg] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  rw [scaled_norm ht,shape,← mul_div_assoc,scale]
  ring

theorem logExpansion.scaled (g : logExpansion J c) (hx : ξ ≠ 0) :
    Tendsto (fun t => loss J ((scale t)⁻¹ • ξ) * t) atTop
      (𝓝 (c / 2 * (2*π * ‖ξ‖) ^ 2)) := by
  have hh : Tendsto (fun t => (scale t)⁻¹ • ξ) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨to_zero ξ,?_⟩
    filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
    exact smul_ne_zero (inv_ne_zero (scale_pos ht).ne') hx
  have hd := (g.cycles.comp hh).mul (shape_limit ξ)
  rw [show c * ((2*π * ‖ξ‖)^2 / 2) = c/2 * (2*π * ‖ξ‖)^2 by ring] at hd
  refine hd.congr' ?_
  have h0 := ((to_zero ξ).norm.const_mul (2*π))
  rw [norm_zero,mul_zero] at h0
  filter_upwards [eventually_gt_atTop (1:ℝ),h0.eventually (gt_mem_nhds zero_lt_one)] with t ht h
  have hn : 0 < 2*π*‖(scale t)⁻¹ • ξ‖ :=
    mul_pos (by positivity) (norm_pos_iff.mpr (smul_ne_zero (inv_ne_zero (scale_pos ht).ne') hx))
  have hp : 0 < shape ‖(scale t)⁻¹ • ξ‖ :=
    mul_pos (sq_pos_of_pos hn) (neg_pos.mpr (log_neg hn h))
  simp only [Function.comp_apply]
  rw [← mul_assoc,div_mul_cancel₀ _ hp.ne']

#print axioms logExpansion.scaled

end NonLocalLib.Application.A7.Fifth
