module
public import NonLocalLib.Kernel.BorelSides
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A Borel carrier with exactly the true jump sections in a chosen direction
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit (leftSide rightSide leftSide_ne rightSide_ne jumps)
variable {w f g : ℝ → ℝ} {t l r : ℝ} {P : ℝ → Prop}

variable {U S : Set ℝ} {W : ℝ → ℝ}

theorem SpecialLine.detect (h : SpecialLine U S w f g)
    (he : ∀ᵐ s ∂MeasureTheory.volume, s ∈ U → w s = W s) (ht : t ∈ U) :
    separated W t ↔ t ∈ jumps U w := by
  obtain ⟨a,ha,hb⟩ := h.traces ht
  have hg : ∀ᶠ s in 𝓝 t ⊓ ae (MeasureTheory.volume : Measure ℝ), w s = W s := by
    filter_upwards [Eventually.filter_mono inf_le_left (h.domain.mem_nhds ht),
      he.filter_mono inf_le_right] with _ hx hu
    exact hu hx
  have hl := ha.congr' (hg.filter_mono (inf_le_inf nhdsWithin_le_nhds le_rfl))
  have hr := hb.congr' (hg.filter_mono (inf_le_inf nhdsWithin_le_nhds le_rfl))
  rw [separated_iff hl hr,h.atom_iff]
  simp

open NonLocalLib.Kernel.SliceLimit (Test)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
variable {D : Set E} {v φ : E → ℝ}

def carrierFor (D : Set E) (v : E → ℝ) (he : ‖e‖ = 1) :=
  D ∩ {x | separated (v ∘ point e ((frame he).symm x).2) ((frame he).symm x).1}

theorem carrier_measurable (ho : IsOpen D) (hv : Measurable v) (he : ‖e‖ = 1) :
    MeasurableSet (carrierFor D v he) := by
  apply ho.measurableSet.inter
  apply separated_set (V:=fun x => v ∘ point e ((frame he).symm x).2)
    (frame he).symm.measurable.fst
  have hg : Measurable (fun p : E × ℝ => (p.2, ((frame he).symm p.1).2)) :=
    measurable_snd.prodMk ((frame he).symm.measurable.comp measurable_fst).snd
  simpa only [Function.comp_def,frame_apply] using hv.comp ((frame he).measurable.comp hg)

theorem carrier_chord (D : Set E) (v : E → ℝ) (he : ‖e‖ = 1) (z : Screen e) (s : ℝ) :
    s ∈ chord (carrierFor D v he) e z ↔
      s ∈ chord D e z ∧ separated (v ∘ point e z) s := by
  have ht : (frame he).symm (point e z s) = (s,z) := by rw [← frame_apply he]; simp
  simp only [chord,carrierFor,mem_preimage,mem_inter_iff,mem_ofPred_eq,ht]

theorem SectionField.exact_chords (h : SectionField D v e) (ho : IsOpen D)
    (he : ‖e‖ = 1) (hv : v =ᵐ[volume.restrict D] φ) :
    ∀ᵐ z : Screen e ∂volume, chord (carrierFor D φ he) e z =
      jumps (chord D e z) (v ∘ point e z) := by
  have hx := (ae_restrict_iff' ho.measurableSet).mp hv
  have hg := ((frame_volume he).comp Measure.measurePreserving_swap).quasiMeasurePreserving.ae hx
  have hh : ∀ᵐ z : Screen e ∂volume, ∀ᵐ t : ℝ ∂volume, t ∈ chord D e z →
      (v ∘ point e z) t = (φ ∘ point e z) t := by
    simpa only [Function.comp_apply,Prod.swap_prod_mk,frame_apply,chord,mem_preimage] using
      Measure.ae_ae_of_ae_prod hg
  filter_upwards [h.law,hh] with z hz ht
  ext s
  rw [carrier_chord]
  by_cases hs : s ∈ chord D e z
  · rw [and_iff_right hs,hz.1.detect ht hs]
  exact iff_of_false (fun hh => hs hh.1) (fun hh => hs hh.1)

#print axioms SpecialLine.detect
#print axioms carrier_measurable
#print axioms carrier_chord
#print axioms SectionField.exact_chords

end NonLocalLib.Kernel.Slicing
