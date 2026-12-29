module
public import NonLocalLib.Kernel.PlaneOwnership
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From shared geometric facets to cancellation for the boundary integral
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing.Walls
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}

variable {ι σ : Type*} [Fintype σ] [LinearOrder σ] {K : Set E} {C : ι → Set E}

theorem edge_free (W : Walls K σ) (i : σ) :
    W.owned i =ᵐ[area (W.normal i) (W.offset i)] W.face i := by
  have h : ∀ᵐ x ∂area (W.normal i) (W.offset i), ∀ j : {j // j < i},
      x ∉ W.plane j.val := by
    refine ae_all_iff.mpr fun j => ae_iff.mpr ?_
    simp only [not_not,ofPred_mem_eq]
    exact edge_null (W.unit i) (W.uniquePlanes i j.val j.property.ne')
  filter_upwards [h] with x hx
  exact ⟨fun h => h.1,fun h => ⟨h,mem_iInter.mpr hx⟩⟩

/-- The matching is stated for full geometric facets. No assertion
about area-null intersections is required of the input. -/
structure Matching (W : ∀ i, Walls (C i) σ) where
  mate : Equiv.Perm (ι × σ)
  twice : Function.Involutive mate
  pair : ∀ a, mate a ≠ a →
    let b := mate a
    (W b.1).normal b.2 = -(W a.1).normal a.2 ∧
    (W b.1).offset b.2 = -(W a.1).offset a.2 ∧
    (W a.1).face a.2 = (W b.1).face b.2

variable {W : ∀ i, Walls (C i) σ} (M : Matching W)

def Matching.interfaces : Interfaces (fun i => (W i).faces) where
  mate := M.mate
  twice := M.twice
  matchFace a ha := by
    obtain ⟨hn,hl,hj⟩ := M.pair a ha
    refine ⟨hn,hl,?_⟩
    have ht := (W (M.mate a).1).edge_free (M.mate a).2
    rw [hn,hl,reverse_area ((W a.1).unit a.2),← hj] at ht
    exact ((W a.1).edge_free a.2).trans ht.symm

#print axioms edge_free

end NonLocalLib.Kernel.Slicing.Walls
