module
public import NonLocalLib.Kernel.OrientedCover
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disjoint enumeration of countably many tangent pieces with one normal field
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

variable {ι : Type*} [Countable ι] [Nonempty ι] {k : ℕ} {N : E → E}

omit [FiniteDimensional ℝ E] in
theorem disjoint_tangent (hJ : MeasurableSet J) (hN : Measurable N)
    (C : ι → Set E) (ht : ∀ i, Tangent (C i) N)
    (hs : (⋃ i, C i) ⊆ J) (h0 : surface k E (J \ ⋃ i, C i) = 0) : Oriented k J N := by
  obtain ⟨g,hg⟩ := exists_surjective_nat ι
  let f := C ∘ g
  have he : (⋃ n, disjointed f n) = ⋃ i, C i := by
    rw [iUnion_disjointed]
    exact hg.iUnion_comp C
  refine ⟨hJ,hN,disjointed f,?_,disjoint_disjointed f,?_,?_⟩
  · exact fun i => (ht (g i)).restrict (disjointed_subset f i)
      (MeasurableSet.disjointed (f:=f) (fun j => (ht (g j)).borel) i)
  · rw [he]; exact hs
  · rw [he]; exact h0

#print axioms disjoint_tangent

end NonLocalLib.Kernel.Slicing
