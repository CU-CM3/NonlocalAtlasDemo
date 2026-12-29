module
public import NonLocalLib.Kernel.PossibleAtoms
public import NonLocalLib.Kernel.SlideProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The sectional upper estimate is independent of the choice of origin
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {U S : Set ℝ} {w f g : ℝ → ℝ} {a b : ℝ}

theorem SpecialLine.translated_cost (h : SpecialLine U S w f g)
    (hs : S.Finite) (hf : MemLp f 2 MeasureTheory.volume)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℝ) :
    griffith (slide t ⁻¹' U) a b (w ∘ slide t) ≤
      ENNReal.ofReal a * (∫⁻ x, ENNReal.ofReal (f x ^ 2)) +
      ENNReal.ofReal b * Measure.count S := by
  let L := MeasurableEquiv.addRight t
  have hp : MeasurePreserving (slide t) MeasureTheory.volume MeasureTheory.volume :=
    measurePreserving_add_right _ t
  have hh := ((h.translate t).possible_cost (hs.preimage L.injective.injOn)
    (hf.comp_measurePreserving hp) ha hb).2
  have hc : Measure.count (slide t ⁻¹' S) = Measure.count S := by
    change Measure.count (⇑L ⁻¹' S) = _
    rw [← Measure.count_injective_image L.injective,L.image_preimage]
  have hi := hp.lintegral_comp_emb L.measurableEmbedding (fun x => ENNReal.ofReal (f x ^ 2))
  rw [hc] at hh
  rw [← hi]
  exact hh

#print axioms SpecialLine.translated_cost

end NonLocalLib.Kernel.Slicing
