module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Weighted bond fractions from an energy budget

The second measure can already contain a radial weight, the Jacobian,
and a normalization constant. No Lebesgue density is required.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

noncomputable section

namespace NonLocalLib.Kernel.ProcessZone

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {A : Set (X × Y)} {E : X → Y → ℝ≥0∞}

/-- Mass of active bonds at a center. -/
def active (ν : Measure Y) (A : Set (X × Y)) (x : X) : ℝ≥0∞ :=
  ν (Prod.mk x ⁻¹' A)

theorem measurable_active [SFinite ν] (hA : MeasurableSet A) :
    Measurable (active ν A) :=
  measurable_measure_prodMk_left hA

/-- A pointwise energy floor on the damaged bonds gives an integrated
bound on the weighted fraction, without an integrability assumption
on the ambient space. -/
theorem active_budget (hA : MeasurableSet A) {c B : ℝ} (hc : 0 < c)
    (he : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, (x, y) ∈ A → ENNReal.ofReal c ≤ E x y)
    (hb : (∫⁻ x, ∫⁻ y, E x y ∂ν ∂μ) ≤ ENNReal.ofReal B) :
    (∫⁻ x, active ν A x ∂μ) ≤ ENNReal.ofReal (B / c) := by
  rw [ENNReal.ofReal_div_of_pos hc, ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.mpr hc).ne') (Or.inl ENNReal.ofReal_ne_top),
    mul_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (lintegral_mono_ae ?_) hb
  filter_upwards [he] with x hx
  unfold active
  rw [← setLIntegral_const]
  refine le_trans (lintegral_mono_ae ?_) (setLIntegral_le_lintegral _ _)
  filter_upwards [ae_restrict_of_ae hx, ae_restrict_mem (measurable_prodMk_left hA)]
    with y hy ha
  exact hy ha

/-- The non-strict version includes saturated cells at threshold one. -/
theorem area {p : X → ℝ≥0∞} {B θ : ℝ} (hp : AEMeasurable p μ)
    (hb : (∫⁻ x, p x ∂μ) ≤ ENNReal.ofReal B) (hθ : 0 < θ) :
    μ {x | ENNReal.ofReal θ ≤ p x} ≤ ENNReal.ofReal (B / θ) := by
  rw [ENNReal.ofReal_div_of_pos hθ]
  exact (meas_ge_le_lintegral_div hp (ENNReal.ofReal_pos.mpr hθ).ne'
    ENNReal.ofReal_ne_top).trans (ENNReal.div_le_div_right hb _)

end NonLocalLib.Kernel.ProcessZone
