module

public import NonLocalLib.Kernel.Angular
import Mathlib.Tactic.Ring

/-!
# Comparing radial averages of a degree-zero observable

Separate radius and direction on the punctured space. Cross multiplication
allows either radial weight to vanish. In applications both radial factors
are integrable and the observable is bounded.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Module Set

namespace NonLocalLib.Kernel.Angular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem separate (v : ℝ → ℝ) (g : E → ℝ)
    (hg : ∀ r : ℝ, 0 < r → ∀ z, g (r • z) = g z) :
    (∫ z, v ‖z‖ * g z ∂μ) =
      (∫ e : sphere (0 : E) 1, g e.val ∂μ.toSphere) *
      ∫ t : Ioi (0 : ℝ), v t.val ∂Measure.volumeIoiPow (finrank ℝ E - 1) := by
  let p := homeomorphUnitSphereProd E
  let f := fun z : sphere (0 : E) 1 × Ioi (0 : ℝ) =>
    v ‖(p.symm z).val‖ * g (p.symm z).val
  have change := μ.measurePreserving_homeomorphUnitSphereProd
  calc
    _ = ∫ z : ({0}ᶜ : Set E), f (p z) ∂μ.comap (↑) := by
      simp only [f, Homeomorph.symm_apply_apply]
      rw [integral_subtype_comap (measurableSet_singleton _).compl
        (fun z => v ‖z‖ * g z), restrict_compl_singleton]
    _ = ∫ z, f z ∂μ.toSphere.prod (Measure.volumeIoiPow (finrank ℝ E - 1)) :=
      change.integral_comp (Homeomorph.measurableEmbedding _) f
    _ = _ := by
      rw [← integral_prod_mul]
      apply integral_congr_ae
      filter_upwards with z
      have ht := mem_Ioi.mp z.2.prop
      simp only [f, p, homeomorphUnitSphereProd_symm_apply_coe, norm_smul,
        Real.norm_of_nonneg ht.le, mem_sphere_zero_iff_norm.mp z.1.prop, mul_one, hg _ ht,
        mul_comm]

/-- Radial reweighting preserves the normalized angular integral. -/
theorem radial_ratio (v w : ℝ → ℝ) (g : E → ℝ)
    (hg : ∀ r : ℝ, 0 < r → ∀ z, g (r • z) = g z) :
    (∫ z, v ‖z‖ * g z ∂μ) * (∫ z, w ‖z‖ ∂μ) =
    (∫ z, w ‖z‖ * g z ∂μ) * (∫ z, v ‖z‖ ∂μ) := by
  have one (u : ℝ → ℝ) := separate μ u (fun _ => 1) (fun _ _ _ => rfl)
  simp only [mul_one] at one
  rw [separate μ v g hg, separate μ w g hg, one v, one w]
  ring

#print axioms radial_ratio

end NonLocalLib.Kernel.Angular
