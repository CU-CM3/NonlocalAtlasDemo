module

public import NonLocalLib.Application.P2SolidStrain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P2 · Admissibility of homogeneous deformations and first variation of dilation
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


variable (L : Vec3 →L[ℝ] Vec3) (t : ℝ)

/-- The average dilation quotient is over a fixed, finite measure. -/
theorem ratio_dilation (h : Influence δ w) :
    dilation δ w (motion L t) / t = ∫ z, rate L t z ∂ν₃ := by
  rw [dilation, mul_div_assoc, ← integral_div]
  have e : (fun x => contribution w (motion L t) x / t) =
      fun x => w ‖x‖ * ‖x‖ ^ 2 * rate L t x := by
    funext x
    by_cases hx : x = 0
    · simp [hx, contribution]
    have hn := norm_ne_zero_iff.mpr hx
    unfold contribution rate
    rw [← mul_div_assoc,← mul_div_assoc]
    field_simp
  rw [e,reweight _ _ _ (rate_scale L t)]
  have hp := h.pos
  field_simp

theorem dilation_limit (h : Influence δ w) :
    Tendsto (fun t => dilation δ w (motion L t) / t) (𝓝[≠] 0)
      (𝓝 (∑ i, coeff L i i)) := by
  let := moment_finite p₃
  simp_rw [ratio_dilation L _ h]
  rw [← stretch_average p₃]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖L‖)
  · exact Eventually.of_forall fun t => (rate_meas L t).aestronglyMeasurable
  · exact Eventually.of_forall fun t => Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs] using rate_bound L t z
  · exact integrable_const _
  · exact Eventually.of_forall (rate_limit L)

def shearResidual (δ : ℝ) (w : ℝ → ℝ) (L : Vec3 →L[ℝ] Vec3)
    (t : ℝ) (z : Vec3) : ℝ :=
  (rate L t z - dilation δ w (motion L t) / t / 3)^2

theorem residual_bound (C : ℝ) (hc : |dilation δ w (motion L t) / t / 3| ≤ C)
    (z : Vec3) : ‖shearResidual δ w L t z‖ ≤ (‖L‖ + C)^2 := by
  rw [shearResidual, Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
    (add_le_add (rate_bound L t z) hc)) _

theorem residual_meas (δ : ℝ) (w : ℝ → ℝ) :
    Measurable (shearResidual δ w L t) :=
  ((rate_meas L t).sub measurable_const).pow_const _

theorem dev_formula (δ : ℝ) (w : ℝ → ℝ) (ht : t ≠ 0) (z : Vec3) :
    w ‖z‖ * deviation δ w (motion L t) z ^ 2 =
      w ‖z‖ * ‖z‖ ^ 2 * shearResidual δ w L t z * t ^ 2 := by
  by_cases hz : z = 0
  · simp [deviation, motion, hz]
  have hn := norm_ne_zero_iff.mpr hz
  unfold deviation shearResidual rate
  field_simp

theorem motion_admissible (h : Influence δ w) :
    Admissible δ w (motion L t) := by
  by_cases ht : t = 0
  · have h0 : contribution w (motion L 0) = fun _ => 0 := by ext; simp [contribution,motion]
    simp [ht,Admissible,h0,motion,deviation,dilation]
  constructor
  · have hi := h.finite.mul_bdd (rate_meas L t).aestronglyMeasurable
      (c := ‖L‖) (Eventually.of_forall fun z => by
        simpa only [Real.norm_eq_abs] using rate_bound L t z)
    apply (hi.mul_const t).congr
    filter_upwards with z
    by_cases hz : z = 0
    · simp [hz, contribution]
    have hn := norm_ne_zero_iff.mpr hz
    unfold contribution rate
    field_simp
  · have hi := h.finite.mul_bdd (residual_meas L t δ w).aestronglyMeasurable
      (Eventually.of_forall (residual_bound L t _ (le_refl _)))
    simp_rw [dev_formula L t δ w ht]
    exact hi.mul_const _

#print axioms motion_admissible
#print axioms dilation_limit

end NonLocalLib.Application.P2.Solid
