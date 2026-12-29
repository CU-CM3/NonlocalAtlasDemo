module
public import NonLocalLib.Kernel.PrimitiveBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A singular cumulative function contributes no volume derivative
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {μ ν : Measure ℝ} {w f g : ℝ → ℝ} {a b t : ℝ}

theorem variation_slope (hg : Integrable g μ) (h : a < b) :
    ‖slope (cumulative μ g) a b‖ ≤ ((variationMass μ g) (Icc a b) / volume (Icc a b)).toReal := by
  rw [slope_def_field,norm_div,Real.norm_eq_abs (b-a),abs_of_pos (sub_pos.mpr h),
    ENNReal.toReal_div,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr h.le)]
  exact div_le_div_of_nonneg_right (variation_bound hg h.le) (sub_nonneg.mpr h.le)

theorem diff_singular (hg : Integrable g μ) (hs : μ ⟂ₘ (volume : Measure ℝ)) :
    ∀ᵐ x ∂volume, HasDerivAt (cumulative μ g) 0 x := by
  let ν := variationMass μ g
  let : IsFiniteMeasure ν := finite_variation hg
  have hν : ν ⟂ₘ (volume : Measure ℝ) :=
    hs.mono_ac (withDensity_absolutelyContinuous _ _) Measure.AbsolutelyContinuous.rfl
  filter_upwards [VitaliFamily.ae_tendsto_rnDeriv
    (IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1) ν,
    (Measure.rnDeriv_eq_zero _ _).mpr hν] with x hx hz
  rw [show ν.rnDeriv volume x = 0 from hz] at hx
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hx
  rw [ENNReal.toReal_zero] at ht
  rw [hasDerivAt_iff_tendsto_slope,tendsto_zero_iff_norm_tendsto_zero,
    ← nhdsLT_sup_nhdsGT,tendsto_sup]
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (ht.comp (Real.tendsto_Icc_vitaliFamily_left x)) (Eventually.of_forall fun _ => norm_nonneg _)
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_comm]
    exact variation_slope hg hy
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ht.comp (Real.tendsto_Icc_vitaliFamily_right x)) (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact variation_slope hg hy

#print axioms variation_slope
#print axioms diff_singular

end NonLocalLib.Kernel.Slicing
