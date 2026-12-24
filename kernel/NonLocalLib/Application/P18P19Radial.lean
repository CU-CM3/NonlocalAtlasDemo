module

public import NonLocalLib.Application.P18P19BondFlow
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Set NonLocalLib.Application.P18P19.BondFlow
open scoped NNReal RealInnerProductSpace

/-!
# P18 and P19 · Radial influence measures

The strain acts on physical offsets z. The scalar normalization absorbs
the factor in front of the physical bond integral. In dimensions at
least two, the inverse-length moment needed by the flow is finite.
-/

namespace NonLocalLib.Application.P18P19.BondFlow

structure Radial where
  ε : ℝ
  radius : 0 < ε
  factor : ℝ
  scale : 0 < factor
  J : ℝ → ℝ
  meas : Measurable J
  upper : ℝ
  magnitude : ∀ r ∈ Icc (0 : ℝ) 1, J r ∈ Icc 0 upper

namespace Radial

variable (k : Radial) (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

def density (z : X) := ENNReal.ofReal (k.factor * k.J (‖z‖ / k.ε))

def measure := (volume.restrict (Metric.ball (0 : X) k.ε)).withDensity (k.density X)

omit [FiniteDimensional ℝ X] [InnerProductSpace ℝ X] in
theorem measurable : Measurable (k.density X) :=
  (measurable_const.mul (k.meas.comp (measurable_norm.div_const _))).ennreal_ofReal

theorem moment (dim : 2 ≤ Module.finrank ℝ X) :
    Integrable (fun z => ‖z‖⁻¹) (k.measure X) := by
  unfold measure
  rw [integrable_withDensity_iff_integrable_smul' (k.measurable X)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integrableOn_ball_of_norm_le_rpow (le_trans (by decide : 1 ≤ 2) dim)
    (C := k.factor * k.upper) (α := 1) (by exact_mod_cast (show 1 < Module.finrank ℝ X by omega))
  · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have b := k.magnitude (‖z‖ / k.ε)
      ⟨div_nonneg (norm_nonneg _) k.radius.le, (div_le_one k.radius).mpr hz.le⟩
    rw [density, ENNReal.toReal_ofReal (mul_nonneg k.scale.le b.1), smul_eq_mul,
      Real.norm_of_nonneg (mul_nonneg (mul_nonneg k.scale.le b.1)
        (inv_nonneg.mpr (norm_nonneg _))), Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b.2 k.scale.le)
      (inv_nonneg.mpr (norm_nonneg _))
  · exact (((k.measurable X).ennreal_toReal).mul measurable_norm.inv).aestronglyMeasurable

theorem sfinite : SFinite (k.measure X) := by
  unfold measure density
  infer_instance

theorem neg (f : X → ℝ) :
    (∫ z, f (-z) ∂k.measure X) = ∫ z, f z ∂k.measure X := by
  have flip (g : X → ℝ) : (∫ z, g (-z)) = ∫ z, g z := by
    simpa [abs_pow] using Measure.integral_comp_smul volume g (-1 : ℝ)
  have ht : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : X) k.ε), k.density X z < ⊤ :=
    .of_forall fun _ => ENNReal.ofReal_lt_top
  unfold measure
  rw [integral_withDensity_eq_integral_toReal_smul (k.measurable X) ht,
    integral_withDensity_eq_integral_toReal_smul (k.measurable X) ht,
    ← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
    ← flip ((Metric.ball (0 : X) k.ε).indicator
      (fun z => (k.density X z).toReal • f z))]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  simp [indicator, Metric.mem_ball, density]

end Radial

end NonLocalLib.Application.P18P19.BondFlow

end
