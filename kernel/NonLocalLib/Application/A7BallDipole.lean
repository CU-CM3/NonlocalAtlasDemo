module

public import NonLocalLib.Application.A7BallSchur
public import NonLocalLib.Application.A7ThresholdVector
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · Duality for the two weighted vector moments
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Threshold

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Application.A7.Fifth
open RadialMoment Jump.Square
open Real Module

variable {f g : Space → ℝ}

def vector (g f : Space → ℝ) := ∫ x, (g x*f x) • x ∂μ

theorem vector_pair (hf : MemLp f 2 μ) (hg : Continuous g) (v : Space) :
    ⟪v,vector g f⟫ = ∫ x, (g x*⟪v,x⟫)*f x ∂μ := by
  have hi : Integrable (fun x => (g x*f x) • x) μ := by
    have hh := weight_mem hf hg
    refine (mem_one hh).norm.mono' (hh.aestronglyMeasurable.smul
      (aestronglyMeasurable_id)) ?_
    filter_upwards [inside] with x hx
    rw [norm_smul]
    rw [Ω,mem_ball,dist_zero_right] at hx
    exact mul_le_of_le_one_right (norm_nonneg _) hx.le
  rw [vector,← integral_inner hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [real_inner_smul_right]
  ring

theorem square_pair (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x*g x ∂μ)^2 ≤ (∫ x, f x^2 ∂μ) * (∫ x, g x^2 ∂μ) := by
  have hs (z : Space → ℝ) (hz : MemLp z 2 μ) :
      (∫ x, z x^2 ∂μ) = ‖hz.toLp z‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hz.coeFn_toLp] with x hx
    rw [Real.inner_apply,hx,sq]
  have he : (∫ x, f x*g x ∂μ) = ⟪hf.toLp _,hg.toLp _⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
    rw [Real.inner_apply,hx,hy]
  rw [he,hs f hf,hs g hg,← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _

theorem weighted_trace (hg : Continuous g) (hr : Radial g) (v : Space) :
    (∫ x, ((g x*⟪v,x⟫)*(1/q x))^2 ∂μ) = q v/5 * ∫ x, g x^2*(1/q x) ∂μ := by
  let w := fun x => g x^2/q x^2
  have hw : Radial w := by intro x y h; unfold w; rw [radial_q x y h,hr x y h]
  have he : (fun x => q x*w x) = fun x => g x^2*(1/q x) := by
    funext x
    unfold w
    by_cases hx : q x = 0
    · simp [hx]
    field_simp
  have hi : Integrable (fun x => q x*w x) μ := by
    rw [he]
    exact weight_int inv_int (hg.pow 2)
  have h := isotropy hw hi v
  rw [he] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards with x
  unfold w
  ring

end NonLocalLib.Application.A7.Threshold
