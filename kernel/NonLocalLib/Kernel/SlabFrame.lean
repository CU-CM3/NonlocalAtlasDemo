module
public import NonLocalLib.Kernel.SliceIncidence
public import NonLocalLib.Kernel.SliceMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unit slabs are intervals times the perpendicular space
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.SliceLimit
variable {d k : ℕ} {q n : Body d} {C K : ℝ} {W : ℝ → ℝ}
variable {J : Set (Body d)} {N b : Body d → Body d}

variable {e : Body d}

theorem slab_frame (he : ‖e‖ = 1) :
    MeasurePreserving (frame he)
      ((volume.restrict (Ioo (0:ℝ) 1)).prod volume) (volume.restrict (slab e)) := by
  have h := (frame_volume he).restrict_preimage (slab_meas e)
  have hs : frame he ⁻¹' slab e = (Ioo (0:ℝ) 1) ×ˢ (univ : Set (Screen e)) := by
    ext ⟨t,z⟩
    simp only [mem_preimage,frame_apply,slab,mem_ofPred_eq,
      mem_prod,mem_univ,and_true]
    rw [real_inner_comm,height he]
  rw [Measure.restrict_prod_eq_prod_univ,← hs]
  exact h

theorem slab_ae (he : ‖e‖ = 1) {P : Body d → Prop}
    (hp : ∀ᵐ y ∂volume.restrict (slab e), P y) :
    ∀ᵐ z : Screen e ∂volume, ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), P (point e z t) := by
  have h := (slab_frame he).comp Measure.measurePreserving_swap
  have ht := h.quasiMeasurePreserving.tendsto_ae.eventually hp
  simpa only [Function.comp_apply,Prod.swap_prod_mk,frame_apply] using Measure.ae_ae_of_ae_prod ht

theorem slab_average (he : ‖e‖ = 1) {F : Body d → ℝ≥0∞} (hm : Measurable F) :
    (∫⁻ y in slab e, F y) =
      ∫⁻ z : Screen e, ∫⁻ t in Ioo (0:ℝ) 1, F (point e z t) := by
  rw [← (slab_frame he).lintegral_comp' hm.aemeasurable,
    lintegral_prod_symm (fun p => F (frame he p)) (hm.comp (frame he).measurable).aemeasurable]
  simp only [frame_apply]

theorem slab_lower (he : ‖e‖ = 1) {F : Body d → ℝ≥0∞} (hm : Measurable F)
    {G : Screen e → ℝ≥0∞}
    (hb : ∀ᵐ z : Screen e ∂volume, ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), G z ≤ F (point e z t)) :
    (∫⁻ z, G z) ≤ ∫⁻ y in slab e, F y := by
  rw [slab_average he hm]
  refine lintegral_mono_ae (hb.mono fun z hz => ?_)
  have hh := lintegral_mono_ae hz
  simpa only [setLIntegral_const,Real.volume_Ioo,sub_zero,ENNReal.ofReal_one,mul_one] using hh

#print axioms slab_frame
#print axioms slab_ae
#print axioms slab_average
#print axioms slab_lower

end NonLocalLib.Kernel.Slicing
