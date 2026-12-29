module
public import NonLocalLib.Kernel.LineCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disjoint measurable localization of a hereditary property
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
open Module
variable {k : ℕ}
variable {n : E} {J T : Set E} {N : E → E} {A : ℝ}

/-- Choose disjoint pieces subordinate to an open cover, also for the empty set. -/
theorem borel_partition {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {S : Set X} {P : Set X → Prop}
    (hm : MeasurableSet S) (h0 : P ∅) (hs : ∀ {U V}, U ⊆ V → P V → P U)
    (hp : ∀ x ∈ S, ∃ U, IsOpen U ∧ x ∈ U ∧ P (U ∩ S)) :
    ∃ C : ℕ → Set X, (∀ i, MeasurableSet (C i)) ∧ Pairwise (Function.onFun Disjoint C) ∧
      (∀ i, P (C i)) ∧ ⋃ i, C i = S := by
  classical
  by_cases h : S.Nonempty
  · choose U ho hx hP using (fun x : S => hp x x.property)
    obtain ⟨t,ht,he⟩ := TopologicalSpace.isOpen_iUnion_countable U ho
    have hall : S ⊆ ⋃ i ∈ t, U i := he.symm ▸ fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hx ⟨x,h⟩⟩
    obtain ⟨x,hx⟩ := h
    obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp (hall hx)
    obtain ⟨u,rfl⟩ := ht.exists_eq_range ⟨i,hi⟩
    let C i := U (u i) ∩ S
    refine ⟨disjointed C,MeasurableSet.disjointed (fun i => (ho (u i)).measurableSet.inter hm),
      disjoint_disjointed C,fun i => hs (disjointed_subset C i) (hP (u i)),?_⟩
    rw [iUnion_disjointed]
    apply Subset.antisymm (iUnion_subset fun i => inter_subset_right)
    intro y hy
    obtain ⟨_,⟨j,rfl⟩,hjy⟩ := mem_iUnion₂.mp (hall hy)
    exact mem_iUnion.mpr ⟨j,hjy,hy⟩
  rw [not_nonempty_iff_eq_empty.mp h]
  exact ⟨fun _ => ∅,fun _ => MeasurableSet.empty,fun _ _ _ => disjoint_empty _,
    fun _ => h0,by simp⟩

#print axioms borel_partition

end NonLocalLib.Kernel.Slicing
