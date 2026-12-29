module
public import NonLocalLib.Kernel.DirectionalCarrier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections with summable jump atoms have a volume-null Borel carrier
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
open NonLocalLib.Kernel.SliceLimit (jumps)
variable {J A : Set E}

theorem zero_volume_of_countable_sections (he : ‖e‖ = 1) (hj : MeasurableSet J)
    (hc : ∀ᵐ z : Screen e ∂volume, (chord J e z).Countable) : volume J = 0 := by
  rw [← (frame_volume he).measure_preimage_emb (frame he).measurableEmbedding J,
    Measure.prod_apply_symm (hj.preimage (frame he).measurable)]
  apply (lintegral_congr_ae _).trans lintegral_zero
  filter_upwards [hc] with z hz
  have hp : (fun t => (t,z)) ⁻¹' (frame he ⁻¹' J) = chord J e z := by
    ext t
    simp only [mem_preimage,frame_apply,chord]
  rw [hp,hz.measure_zero volume]

/-- For a single direction a null carrier can be constructed without
invoking any ambient rectifiability or structure theorem. -/
theorem SectionField.carrier (h : SectionField D v e) (ho : IsOpen D)
    (he : ‖e‖ = 1) (hv : IntegrableOn v D) :
    ∃ J : Set E, MeasurableSet J ∧ J ⊆ D ∧ volume J = 0 ∧
      ∀ᵐ z : Screen e ∂volume, chord J e z = jumps (chord D e z) (v ∘ point e z) := by
  let u := hv.1.mk v
  let T := carrierFor D u he
  have hm : MeasurableSet T := carrier_measurable ho hv.1.stronglyMeasurable_mk.measurable he
  have hh := h.exact_chords ho he hv.1.ae_eq_mk
  refine ⟨T,hm,inter_subset_left,zero_volume_of_countable_sections he hm ?_,hh⟩
  filter_upwards [h.law,hh] with z hz ht
  rw [ht]
  apply hz.1.countable.mono
  intro t hq
  by_contra hn
  exact (hz.1.atom_iff.mp hq) (indicator_of_notMem hn _)

#print axioms zero_volume_of_countable_sections
#print axioms SectionField.carrier

end NonLocalLib.Kernel.Slicing
