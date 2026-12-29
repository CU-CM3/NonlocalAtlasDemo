module
public import NonLocalLib.Kernel.SlabProfiles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplying the density and all atoms of a scalar special section by a constant
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {a b t : ℝ} {v : E → ℝ} {G : Screen e → ℝ} {z : Screen e}

open NonLocalLib.Kernel.SliceLimit

theorem SpecialLine.multiple {U S : Set ℝ} {w f g : ℝ → ℝ}
    (h : SpecialLine U S w f g) (c : ℝ) :
    SpecialLine U S (fun t => w t * c) (fun t => f t * c) (fun t => g t * c) := by
  refine ⟨h.domain,h.integrable.mul_const c,h.countable,h.inside,h.volume.mul_const c,
    fun t ht => by rw [h.supported t ht,zero_mul],h.surface.mul_const c,?_⟩
  intro x hx
  obtain ⟨l,hl⟩ := h.primitive x hx
  refine ⟨l*c,?_⟩
  filter_upwards [hl] with t ht
  rw [ht]
  simp only [cumulative,integral_mul_const,add_mul]

theorem SectionVariation.multiple (h : SectionVariation D v e) (c : ℝ) :
    SectionVariation D (fun y => v y * c) e := by
  obtain ⟨F,hF,hs⟩ := h
  refine ⟨_,hF.mul_const ‖c‖,?_⟩
  filter_upwards [hs] with z hz
  obtain ⟨S,f,g,h1,h2⟩ := hz
  refine ⟨_,_,_,h1.multiple c,?_⟩
  simpa only [lineVariation,norm_mul,integral_mul_const,add_mul] using
    mul_le_mul_of_nonneg_right h2 (norm_nonneg c)

#print axioms SpecialLine.multiple
#print axioms SectionVariation.multiple

end NonLocalLib.Kernel.Slicing
