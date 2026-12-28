module

public import NonLocalLib.Kernel.CrackTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Vanishing radial mass gives zero potential on every state -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.FractureScale
open MeasureTheory Filter Topology Set Metric NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondScale

open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {U A : Set (Body d)} {w : Body d → ℝ}
variable {f J : ℝ → ℝ} {a b ε M c K R C : ℝ}


theorem zero_weight [NeZero d] (hj : Measurable J) (hJ : ∀ r ∈ Ico (0:ℝ) 1, J r ∈ Icc 0 K)
    (hz : radialMass d J ≤ 0) :
    ∀ᵐ ξ ∂volume.restrict (ball (0:Body d) 1), J ‖ξ‖ * ‖ξ‖ = 0 := by
  have hi : IntegrableOn (fun x : (Body d) => J ‖x‖ * ‖x‖) (ball (0:(Body d)) 1) := by
    apply (integrableOn_const (μ := volume) (C := K) measure_ball_lt_top.ne).mono'
      (((hj.comp measurable_id.norm).mul measurable_id.norm).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [mem_ball,dist_zero_right] at hx
    have ht := hJ _ ⟨norm_nonneg x,hx⟩
    change ‖J ‖x‖ * ‖x‖‖ ≤ K
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ht.1 (norm_nonneg _))]
    exact (mul_le_of_le_one_right ht.1 hx.le).trans ht.2
  have hp : 0 ≤ᵐ[volume.restrict (ball (0:(Body d)) 1)] (fun x => J ‖x‖ * ‖x‖) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [mem_ball,dist_zero_right] at hx
    exact mul_nonneg (hJ _ ⟨norm_nonneg _,hx⟩).1 (norm_nonneg _)
  have he (x : (Body d)) :
      quotient J ‖x‖ * ‖x‖^2 =
      (ball (0:(Body d)) 1).indicator (fun y => J ‖y‖ * ‖y‖) x := by
    by_cases hx : ‖x‖ < 1
    · simp [quotient,Set.indicator,hx]
      by_cases h : x = 0
      · simp [h]
      have hn := norm_pos_iff.mpr h
      field_simp
    · simp [quotient,Set.indicator,hx]
  have hh := quotient_trace d J
  simp_rw [he,integral_indicator measurableSet_ball] at hh
  have ht : (∫ ξ in ball (0:Body d) 1, J ‖ξ‖ * ‖ξ‖) = 0 :=
    le_antisymm (hh.trans_le (mul_nonpos_of_nonneg_of_nonpos (by positivity) hz))
      (integral_nonneg_of_ae hp)
  exact (integral_eq_zero_iff_of_nonneg_ae hp hi).mp ht

theorem zero_potential [NeZero d] (hj : Measurable J)
    (hJ : ∀ r ∈ Ico (0:ℝ) 1, J r ∈ Icc 0 K) (hz : radialMass d J ≤ 0)
    (h₀ : f 0 = 0) (ε : ℝ) (w : Body d → ℝ) :
    (transverse d).potential U 1 J f ε w = 0 := by
  rw [Projection.potential]
  refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
  refine .of_forall fun x => ?_
  refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
  filter_upwards [zero_weight hj hJ hz] with ξ hξ
  rcases mul_eq_zero.mp hξ with h|h
  · simp [h]
  simp [h,h₀]

#print axioms zero_weight
#print axioms zero_potential
end NonLocalLib.Kernel.FractureScale
