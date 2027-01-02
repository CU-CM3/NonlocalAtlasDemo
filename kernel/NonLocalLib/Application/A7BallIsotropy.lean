module

public import NonLocalLib.Application.A7BallMoments
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · The trace formula for radial weights on the five-ball
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Threshold

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Application.A7.Fifth
open RadialMoment Jump.Square
open Real Module

open BondHistory

theorem weighted_axis {w : Space → ℝ} (hw : Radial w) (hi : Integrable w μ)
    (hz : w 0 = 0) (v : Space) :
    5*(∫ x, w x*⟪v,axis x⟫^2 ∂μ) = (∫ x, w x ∂μ)*q v := by
  let f := Ω.indicator w
  have hr : Radial f := by
    intro x y h
    simp only [f,Ω,Set.indicator,mem_ball,dist_zero_right,hw x y h,h]
  have hf := (integrable_indicator_iff opened.measurableSet).mpr hi
  have h₀ : f 0 = 0 := (indicator_of_mem origin w).trans hz
  have hh := isotropic (EuclideanSpace.basisFun (Fin 5) ℝ) hr hf h₀ v
  rw [← integral_indicator opened.measurableSet,← integral_indicator opened.measurableSet]
  have he : Ω.indicator (fun x => w x * ⟪v,axis x⟫^2) =
      fun x => f x * ⟪v,axis x⟫^2 := by
    ext x
    by_cases hx : x ∈ Ω <;> simp [f,hx]
  rw [he,q]
  norm_num at hh
  exact hh

theorem isotropy {w : Space → ℝ} (hw : Radial w)
    (hi : Integrable (fun x => q x*w x) μ) (v : Space) :
    (∫ x, ⟪v,x⟫^2 * w x ∂μ) = q v/5 * ∫ x, q x*w x ∂μ := by
  have hr : Radial (fun x => q x*w x) := by
    intro x y he
    simp only [q,hw x y he,he]
  have he := weighted_axis hr hi (by simp [q]) v
  have heq (x : Space) : ⟪v,x⟫^2 * w x = q x*w x*⟪v,axis x⟫^2 := by
    have h : ⟪v,x⟫ = ‖x‖ * ⟪v,axis x⟫ := by rw [← real_inner_smul_right,axis_cancel]
    rw [h,q]
    ring
  simp_rw [heq]
  linarith

theorem radial_q : Radial q := by intro x y h; rw [q,q,h]

end NonLocalLib.Application.A7.Threshold
