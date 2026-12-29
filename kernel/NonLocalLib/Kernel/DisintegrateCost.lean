module
public import NonLocalLib.Kernel.ScreenLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite directional majorants without a joint measurability assumption on the cost
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.SliceLimit
variable {d k : ℕ} {q n : Body d} {C K : ℝ} {W : ℝ → ℝ}
variable {J : Set (Body d)} {N b : Body d → Body d}

variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι} {e : ι → Body d}
variable {F : ι × Body d → ℝ≥0∞} {c : ℝ≥0∞}

theorem slab_finite (he : Measurable e) {H : ι × Body d → ℝ≥0∞} (hm : Measurable H)
    (hh : (∫⁻ p, H p ∂lineMeasure μ e) < ∞) :
    ∀ᵐ i ∂μ, (∫⁻ y in slab (e i), H (i,y)) < ∞ := by
  let G := (baseSet e).indicator H
  have hg : Measurable G := hm.indicator (base_meas he)
  rw [lineMeasure,← lintegral_indicator (base_meas he),lintegral_prod _ hg.aemeasurable] at hh
  have hx := ae_lt_top hg.lintegral_prod_right' hh.ne
  filter_upwards [hx] with i hi
  rw [← lintegral_indicator (slab_meas _)]
  exact hi

theorem separate_cost (he : Measurable e) (hc : c < ∞)
    {P : ι × Body d → Prop} (hp : ∀ᵐ p ∂lineMeasure μ e, P p)
    (hf : UpperBound (lineMeasure μ e) F c) :
    ∀ᵐ i ∂μ, ∃ H : Body d → ℝ≥0∞, Measurable H ∧ (∫⁻ y in slab (e i), H y) < ∞ ∧
      ∀ᵐ y ∂volume.restrict (slab (e i)), P (i,y) ∧ F (i,y) ≤ H y := by
  obtain ⟨H,hm,ha,hh⟩ := hf
  have h := hp.and ha
  rw [lineMeasure,ae_restrict_iff' (base_meas he)] at h
  filter_upwards [slab_finite he hm (hh.trans_lt hc),Measure.ae_ae_of_ae_prod h] with i hi ht
  exact ⟨fun y => H (i,y),hm.comp (measurable_const.prodMk measurable_id),hi,
    (ae_restrict_iff' (slab_meas _)).mpr ht⟩

#print axioms slab_finite
#print axioms separate_cost

end NonLocalLib.Kernel.Slicing
