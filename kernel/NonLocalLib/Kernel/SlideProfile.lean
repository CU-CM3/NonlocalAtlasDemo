module
public import NonLocalLib.Kernel.SpecialAtom
public import NonLocalLib.Kernel.ScaleSpecial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Changing the origin of a local primitive leaves its total variation unchanged
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {U S : Set ℝ} {w f g : ℝ → ℝ} {t : ℝ}

def slide (a x : ℝ) := x+a

theorem slide_count (a : ℝ) (hs : MeasurableSet S) :
    MeasurePreserving (slide a) (Measure.count.restrict (slide a ⁻¹' S))
      (Measure.count.restrict S) := by
  have hh : MeasurePreserving (slide a) Measure.count Measure.count := by
    refine ⟨measurable_id.add_const _,?_⟩
    ext T ht
    let L := MeasurableEquiv.addRight a
    change Measure.map (⇑L) _ _ = _
    rw [Measure.map_apply L.measurable ht,← Measure.count_injective_image L.injective,
      L.image_preimage]
  exact hh.restrict_preimage hs

theorem slide_primitive {μ ν : Measure ℝ} {a : ℝ} (h : MeasurePreserving (slide a) μ ν)
    (f : ℝ → ℝ) (t : ℝ) :
    cumulative μ (f ∘ slide a) t = cumulative ν f (slide a t) := by
  have he : slide a ⁻¹' Iio (slide a t) = Iio t := by
    ext y
    exact add_lt_add_iff_right a
  have hh := h.restrict_preimage (measurableSet_Iio (a:=slide a t))
  rw [he] at hh
  exact hh.integral_comp (MeasurableEquiv.addRight a).measurableEmbedding f

theorem SpecialLine.translate (h : SpecialLine U S w f g) (a : ℝ) :
    SpecialLine (slide a ⁻¹' U) (slide a ⁻¹' S) (w ∘ slide a) (f ∘ slide a) (g ∘ slide a) := by
  have hm : MeasurePreserving (slide a) MeasureTheory.volume MeasureTheory.volume :=
    measurePreserving_add_right _ a
  have hc := slide_count a h.countable.measurableSet
  let L := MeasurableEquiv.addRight a
  refine ⟨h.domain.preimage (continuous_id.add continuous_const),
    (hm.integrableOn_comp_preimage L.measurableEmbedding).mpr h.integrable,
    h.countable.preimage L.injective,fun _ hx => h.inside hx,
    hm.integrable_comp_of_integrable h.volume,fun _ hx => h.supported _ hx,
    hc.integrable_comp_of_integrable h.surface,?_⟩
  intro x hx
  obtain ⟨c,hc'⟩ := h.primitive _ hx
  have ht : Tendsto (slide a) (𝓝 x ⊓ ae MeasureTheory.volume)
      (𝓝 (slide a x) ⊓ ae MeasureTheory.volume) :=
    (show Continuous (slide a) from continuous_id.add continuous_const).continuousAt.tendsto.inf
      hm.quasiMeasurePreserving.tendsto_ae
  refine ⟨c,?_⟩
  filter_upwards [ht.eventually hc'] with t hq
  rw [slide_primitive hm,slide_primitive hc]
  exact hq

theorem slide_variation (a : ℝ) (hs : MeasurableSet S) (f g : ℝ → ℝ) :
    lineVariation (slide a ⁻¹' S) (f ∘ slide a) (g ∘ slide a) = lineVariation S f g := by
  have hm : MeasurePreserving (slide a) volume volume :=
    measurePreserving_add_right _ a
  exact congrArg₂ (· + ·)
    (hm.integral_comp (MeasurableEquiv.addRight a).measurableEmbedding (fun x => ‖f x‖))
    ((slide_count a hs).integral_comp (MeasurableEquiv.addRight a).measurableEmbedding
      (fun x => ‖g x‖))

#print axioms slide_count
#print axioms slide_primitive
#print axioms SpecialLine.translate
#print axioms slide_variation

end NonLocalLib.Kernel.Slicing
