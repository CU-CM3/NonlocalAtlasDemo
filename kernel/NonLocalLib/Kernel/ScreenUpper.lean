module
public import NonLocalLib.Kernel.ScreenLower
public import NonLocalLib.Kernel.BulkSwap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper integration over normal sections without assuming measurable choices
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.SliceLimit
variable {d : ℕ} {ι : Type*} [MeasurableSpace ι] {μ : Measure ι} {e : ι → Body d}
variable {F : ι × Body d → ℝ≥0∞}

/-- Compare on each perpendicular section. The integrated function need not
come with a jointly measurable selection of derivative or jump data. -/
theorem screen_upper (he : Measurable e) (hu : ∀ i, ‖e i‖ = 1)
    {G : (i : ι) → Screen (e i) → ℝ≥0∞}
    (hG : ∀ᵐ i ∂μ, ∀ᵐ z : Screen (e i) ∂volume,
      ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), F (i,point (e i) z t) ≤ G i z) :
    (∫⁻ p, F p ∂lineMeasure μ e) ≤ ∫⁻ i, ∫⁻ z, G i z ∂volume ∂μ := by
  obtain ⟨H,hm,hH,hx⟩ := exists_measurable_le_lintegral_eq (lineMeasure μ e) F
  rw [hx,slab_decompose he hm]
  apply lintegral_mono_ae
  filter_upwards [hG] with i hi
  rw [slab_average (hu i) (F := fun y => H (i,y))
    (hm.comp (measurable_const.prodMk measurable_id))]
  apply lintegral_mono_ae
  filter_upwards [hi] with z hz
  have h := lintegral_mono_ae (hz.mono fun t ht => (hH (i,point (e i) z t)).trans ht)
  simpa only [setLIntegral_const,Real.volume_Ioo,sub_zero,ENNReal.ofReal_one,mul_one] using h

theorem bulk_measurable {X : Type*} [MeasurableSpace X] {D : Set (Body d)}
    {u : Body d → X} (h : AEMeasurable u (volume.restrict D))
    (he : Measurable e) {g : Body d × X → ℝ} (hg : Measurable g) :
    Measurable (fun i => bulkMass D (fun y => g (e i,u y))) := by
  have hm : Measurable (fun p : ι × Body d => ENNReal.ofReal (g (e p.1,h.mk u p.2) ^ 2)) :=
    ((hg.comp ((he.comp measurable_fst).prodMk (h.measurable_mk.comp measurable_snd))).pow_const
      2).ennreal_ofReal
  have eq : (fun i => bulkMass D (fun y => g (e i,u y))) =
      (fun i => ∫⁻ y in D, ENNReal.ofReal (g (e i,h.mk u y) ^ 2)) := by
    ext i
    apply lintegral_congr_ae
    filter_upwards [h.ae_eq_mk] with y hy
    rw [hy]
  rw [eq]
  exact hm.lintegral_prod_right'

#print axioms screen_upper
#print axioms bulk_measurable

end NonLocalLib.Kernel.Slicing
