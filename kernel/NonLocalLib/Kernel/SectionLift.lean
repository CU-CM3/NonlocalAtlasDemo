module
public import NonLocalLib.Kernel.SectionField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Borel disintegration from a weak derivative and the SBV profiles of almost every slice
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit (Test)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
variable {D : Set E} {v φ : E → ℝ}

theorem split_open_integrable (he : ‖e‖ = 1) (ho : IsOpen D) (hv : IntegrableOn v D) :
    Integrable (fun z : Screen e => ∫ t in chord D e z, v (point e z t)) volume := by
  have hi := (split_integrable he (hv.integrable_indicator ho.measurableSet)).integral_prod_right
  apply hi.congr
  filter_upwards with z
  rw [chord,← integral_indicator (ho.preimage (isometry_point he z).continuous).measurableSet]
  rfl

theorem SectionField.test (h : SectionField D v e)
    (he : ‖e‖ = 1) (ho : IsOpen D) (hv : IntegrableOn v D)
    (hd : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (ht : tsupport φ ⊆ D) :
    Integrable (fun z => h.reading z φ) volume ∧
      -(∫ x in D, v x * fderiv ℝ φ x e) = ∫ z, h.reading z φ := by
  have hi : IntegrableOn (fun x => v x * fderiv ℝ φ x e) D :=
    integrable_times_test hv ((hd.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (hc.fderiv_apply ℝ e)
  have hs : (fun z : Screen e => -(∫ t in chord D e z, v (point e z t) *
      fderiv ℝ φ (point e z t) e)) =ᵐ[volume] (fun z => h.reading z φ) := by
    filter_upwards [h.law] with z hz
    exact (congrArg Neg.neg (hz.1.parts (screenTest he hd hc ht z))).trans (neg_neg _)
  refine ⟨(split_open_integrable he ho hi).neg.congr hs,?_⟩
  rw [split_open_work he ho hi,← integral_neg]
  exact integral_congr_ae hs

theorem SectionField.localize (h : SectionField D v e) {L : (E → ℝ) → ℝ}
    (he : ‖e‖ = 1) (ho : IsOpen D) (hv : IntegrableOn v D) (hL : Passes D L)
    (hl : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ D →
      L φ = -(∫ x in D, v x * fderiv ℝ φ x e))
    {A : Set E} (hA : MeasurableSet A) :
    Integrable (fun z => h.reading z (window D A)) volume ∧
      L (window D A) = ∫ z, h.reading z (window D A) := by
  apply hL.family (h.passes he) h.finite (fun _ hi => h.bound hi) _ (mask_borel ho hA)
  intro φ hd hc ht _
  rw [hl φ hd hc ht]
  exact h.test he ho hv hd hc ht

#print axioms split_open_integrable
#print axioms SectionField.test
#print axioms SectionField.localize

end NonLocalLib.Kernel.Slicing
