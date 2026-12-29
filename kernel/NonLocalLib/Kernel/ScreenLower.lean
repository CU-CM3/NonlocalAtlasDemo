module
public import NonLocalLib.Kernel.SlabFrame
public import NonLocalLib.Kernel.MassLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A lower bound over perpendicular sections from a measurable majorant on unit slabs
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

theorem line_ae (he : Measurable e) (hu : ∀ i, ‖e i‖ = 1)
    {P : ι × Body d → Prop} (hp : ∀ᵐ p ∂lineMeasure μ e, P p) :
    ∀ᵐ i ∂μ, ∀ᵐ z : Screen (e i) ∂volume,
      ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), P (i,point (e i) z t) := by
  rw [lineMeasure,ae_restrict_iff' (base_meas he)] at hp
  filter_upwards [Measure.ae_ae_of_ae_prod hp] with i hi
  exact slab_ae (hu i) ((ae_restrict_iff' (slab_meas _)).mpr hi)

theorem slab_decompose (he : Measurable e) (hF : Measurable F) :
    (∫⁻ p, F p ∂lineMeasure μ e) = ∫⁻ i, ∫⁻ y in slab (e i), F (i,y) ∂volume ∂μ := by
  rw [lineMeasure,← lintegral_indicator (base_meas he),
    lintegral_prod _ (hF.indicator (base_meas he)).aemeasurable]
  apply lintegral_congr
  intro i
  rw [← lintegral_indicator (slab_meas _)]
  rfl

theorem screen_lower (he : Measurable e) (hu : ∀ i, ‖e i‖ = 1)
    (hF : UpperBound (lineMeasure μ e) F c)
    {G : (i : ι) → Screen (e i) → ℝ≥0∞}
    (hG : ∀ᵐ i ∂μ, ∀ᵐ z : Screen (e i) ∂volume,
      ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), G i z ≤ F (i,point (e i) z t)) :
    (∫⁻ i, ∫⁻ z, G i z ∂volume ∂μ) ≤ c := by
  obtain ⟨H,hm,hb,hc⟩ := hF
  rw [slab_decompose he hm] at hc
  refine le_trans (lintegral_mono_ae ?_) hc
  filter_upwards [hG,line_ae he hu hb] with i hi ha
  refine slab_lower (hu i) (F:=fun y => H (i,y))
    (hm.comp (measurable_const.prodMk measurable_id)) ?_
  filter_upwards [hi,ha] with z hz ht
  filter_upwards [hz,ht] with t h1 h2
  exact h1.trans h2

#print axioms line_ae
#print axioms slab_decompose
#print axioms screen_lower

end NonLocalLib.Kernel.Slicing
