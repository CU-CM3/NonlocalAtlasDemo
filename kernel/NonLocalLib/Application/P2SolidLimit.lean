module

public import NonLocalLib.Application.P2SolidIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P2 · The second-order limit of the three-dimensional energy (104)
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Solid
open MeasureTheory Filter Topology Set NonLocalLib.Kernel.EdgeKernel
open NonLocalLib.Application.P2Isotropy
open scoped RealInnerProductSpace

variable {δ k α μ : ℝ} {w : ℝ → ℝ} {Y : Vec3 → Vec3}

open NonLocalLib.Application.N2.Elastic
open NonLocalLib.Kernel.RadialDerivative
open Module

local notation "β₃" => stdOrthonormalBasis ℝ Vec3
local notation "p₃" => BallProfile.normalized Vec3 (δ := 1) zero_lt_one le_rfl
local notation "ν₃" => momentLaw Vec3 (BallProfile.profile Vec3 1)


variable (L : Vec3 →L[ℝ] Vec3)

theorem residual_limit (h : Influence δ w) (ht : ∑ i, coeff L i i = 0) :
    Tendsto (fun t => ∫ z, shearResidual δ w L t z ∂ν₃) (𝓝[≠] 0)
      (𝓝 (∫ z, (stretch (coeff L) z)^2 ∂ν₃)) := by
  let := moment_finite p₃
  have hθ := (dilation_limit L h).div_const 3
  rw [ht, zero_div] at hθ
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (‖L‖ + 1)^2)
  · exact Eventually.of_forall fun t => (residual_meas L t δ w).aestronglyMeasurable
  · filter_upwards [hθ.eventually (Metric.ball_mem_nhds (0:ℝ) zero_lt_one)] with t hx
    rw [dist_zero_right,Real.norm_eq_abs] at hx
    exact Eventually.of_forall (residual_bound L t 1 hx.le)
  · exact integrable_const _
  · refine Eventually.of_forall fun z => ?_
    simpa only [shearResidual,sub_zero] using ((rate_limit L z).sub hθ).pow 2

theorem quadratic_amplitude (δ k α : ℝ) (w : ℝ → ℝ) {t : ℝ} (ht : t ≠ 0) :
    energy δ k α w (motion L t) / t^2 =
      k * (dilation δ w (motion L t) / t)^2 / 2 +
        α / 2 * (mass δ w / 3 * ∫ z, shearResidual δ w L t z ∂ν₃) := by
  have hr (r : ℝ) (hr : 0 < r) (z : Vec3) :
      shearResidual δ w L t (r • z) = shearResidual δ w L t z := by
    unfold shearResidual
    rw [rate_scale L t r hr]
  unfold NonLocalLib.Application.P2Isotropy.energy
  simp_rw [dev_formula L t δ w ht]
  rw [integral_mul_const, reweight _ _ _ hr]
  field_simp

theorem shear_limit (h : Influence δ w) (k α : ℝ)
    (hs : ∀ i j, coeff L i j = coeff L j i) (ht : ∑ i, coeff L i i = 0) :
    Tendsto (fun t => energy δ k α w (motion L t) / t^2) (𝓝[≠] 0)
      (𝓝 (α * mass δ w / 15 * shearNorm (coeff L))) := by
  have hd := dilation_limit L h
  rw [ht] at hd
  have hr := residual_limit L h ht
  rw [shear_second _ hs ht] at hr
  have lim := (((hd.pow 2).const_mul k).div_const 2).add
    ((hr.const_mul (mass δ w / 3)).const_mul (α / 2))
  rw [show k * (0:ℝ)^2 / 2 + α / 2 * (mass δ w / 3 * (2 / 5 * shearNorm (coeff L))) =
    α * mass δ w / 15 * shearNorm (coeff L) by ring] at lim
  exact lim.congr' (eventually_mem_nhdsWithin.mono fun _ ht =>
    (quadratic_amplitude L δ k α w ht).symm)

#print axioms shear_limit

end NonLocalLib.Application.P2.Solid
