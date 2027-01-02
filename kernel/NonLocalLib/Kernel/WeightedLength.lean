module

public import NonLocalLib.Kernel.WeightedDirectionLimit
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fréchet derivative of weighted total length in L²

Two supporting inequalities trap the full increment between inner
products at the old and new states. Cauchy–Schwarz and continuity of
the selected supporting vector give a uniform little-o remainder.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.WeightedDirection

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem derivative_of_support {F : E → ℝ} {G : E → E} {y : E}
    (h : ∀ u v, ⟪G u,v-u⟫ ≤ F v - F u) (hc : ContinuousAt G y) :
    HasFDerivAt F (innerSL ℝ (G y)) y := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  have ht : Tendsto (fun z : E => G (y+z)) (𝓝 0) (𝓝 (G y)) :=
    hc.tendsto.comp (by simpa using (show Tendsto (fun z : E => z) (𝓝 0) (𝓝 0) from tendsto_id).const_add y)
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp ht).eventually_lt_const hε] with z hz
  have h₁ := h y (y+z)
  have h₂ := h (y+z) y
  rw [add_sub_cancel_left] at h₁
  rw [show y - (y+z) = -z by abel,inner_neg_right] at h₂
  rw [innerSL_apply_apply,Real.norm_of_nonneg (sub_nonneg.mpr h₁)]
  have hs := real_inner_le_norm (G (y+z) - G y) z
  rw [inner_sub_left] at hs
  exact le_trans (by linarith only [h₂,hs] :
    F (y+z) - F y - ⟪G y,z⟫ ≤ ‖G (y+z) - G y‖ * ‖z‖)
    (mul_le_mul_of_nonneg_right hz.le (norm_nonneg _))

end

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem total_derivative (q : Lp ℝ 2 μ) (Y : Lp E 2 μ)
    (hq : ∀ᵐ x ∂μ, 0 ≤ q x) (hv : ∀ᵐ x ∂μ, Y x ≠ 0) :
    HasFDerivAt (total q) (innerSL ℝ (vector q Y)) Y :=
  derivative_of_support (fun y => subgradient q y hq) (vector_continuous q hv)

#print axioms derivative_of_support
#print axioms total_derivative

end NonLocalLib.Kernel.WeightedDirection
