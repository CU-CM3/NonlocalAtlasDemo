module
public import NonLocalLib.Kernel.VisibleHole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finitely many compact convex holes in a bounded open convex body
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open scoped Pointwise
open Module NonLocalLib.Kernel.Slicing
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U D G : Set E} {x y : E} {s r B : ℝ}

/-- The removed sets may overlap or meet the outer boundary. Each has
nonempty interior. The resulting body need not be connected. -/
theorem perforated_body (ho : IsOpen U) (hc : Convex ℝ U) (hb : Bornology.IsBounded U)
    (holes : Finset (Set E))
    (hh : ∀ D ∈ holes, Convex ℝ D ∧ IsCompact D ∧ (interior D).Nonempty) :
    IsOpen (U \ ⋃ D ∈ holes, D) ∧ includesDensityOne (U \ ⋃ D ∈ holes, D) ∧
      ∃ B, ThinLayer (U \ ⋃ D ∈ holes, D) B := by
  classical
  induction holes using Finset.induction_on with
  | empty =>
    simpa using
      And.intro ho (And.intro (convex_visible hc ho) (convex_thin ho hc hb))
  | insert D L _ ih =>
    have he : (U \ ⋃ F ∈ insert D L, F) = (U \ ⋃ F ∈ L, F) \ D := by
      ext z
      simp only [Set.mem_sdiff,mem_iUnion,Finset.mem_insert]
      aesop
    rw [he]
    obtain ⟨hO,hi,B,hB⟩ := ih (fun F hF => hh F (Finset.mem_insert_of_mem hF))
    obtain ⟨hD,hK,x,hx⟩ := hh D (Finset.mem_insert_self _ _)
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    have hu := (closedBall_subset_ball (half_lt_self hr)).trans hs
    exact ⟨hO.sdiff hK.isClosed,visible_remove hi hD hu (half_pos hr),
      hB.remove (hb.subset sdiff_subset) hD hK.isClosed hK.isBounded hu (half_pos hr)⟩

#print axioms perforated_body

end NonLocalLib.Kernel.SliceLimit
