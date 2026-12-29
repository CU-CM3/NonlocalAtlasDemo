module
public import NonLocalLib.Kernel.SurfaceArea
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Countable surface covers up to a set of zero area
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

/-- A Borel set covered up to a null set by countably many charts with
tangent planes. Charts need not be disjoint and orientations are local. -/
structure Covered (k : ℕ) (J : Set E) : Prop where
  borel : MeasurableSet J
  cover : ∃ C : ℕ → Set E, ∃ n : ℕ → E → E,
    (∀ i, Tangent (C i) (n i)) ∧ surface k E (J \ ⋃ i, C i) = 0

omit [FiniteDimensional ℝ E] in
theorem Covered.restrict (h : Covered k J) (hs : T ⊆ J) (hm : MeasurableSet T) :
    Covered k T := by
  obtain ⟨C,n,hc,ht⟩ := h.cover
  exact ⟨hm,C,n,hc,measure_mono_null (sdiff_subset_sdiff_left hs) ht⟩

omit [FiniteDimensional ℝ E] in
theorem Covered.disjoint (h : Covered k J) :
    ∃ C : ℕ → Set E, ∃ n : ℕ → E → E, (∀ i, Tangent (C i) (n i)) ∧
      Pairwise (Function.onFun Disjoint C) ∧ (⋃ i, C i) ⊆ J ∧
      surface k E (J \ ⋃ i, C i) = 0 := by
  obtain ⟨C,n,hc,ht⟩ := h.cover
  let T i := J ∩ C i
  have hm : ∀ i, MeasurableSet (T i) := fun i => h.borel.inter (hc i).borel
  refine ⟨disjointed T,n,fun i => (hc i).restrict
    ((disjointed_subset T i).trans inter_subset_right) (MeasurableSet.disjointed hm i),
    disjoint_disjointed T,?_,?_⟩
  · rw [iUnion_disjointed]
    exact iUnion_subset fun _ => inter_subset_left
  rw [iUnion_disjointed,show (⋃ i, T i) = J ∩ ⋃ i, C i from (inter_iUnion _ _).symm,
    inter_comm,sdiff_inter_self_eq_sdiff]
  exact ht

theorem Covered.sfinite (h : Covered k J) (hd : finrank ℝ E = k+1) :
    SFinite ((surface k E).restrict J) := by
  obtain ⟨C,n,hc,hp,hs,h0⟩ := h.disjoint
  let : ∀ i, SFinite ((surface k E).restrict (C i)) := fun i => (hc i).sfinite hd
  have heq : J =ᵐ[surface k E] ⋃ i, C i := by
    have hn : ∀ᵐ x ∂surface k E, x ∉ J \ ⋃ i, C i := by
      rw [ae_iff]
      simpa only [not_not,ofPred_mem_eq] using h0
    filter_upwards [hn] with x hx
    exact ⟨fun h => Classical.byContradiction fun h' => hx ⟨h,h'⟩,fun h => hs h⟩
  rw [Measure.restrict_congr_set heq,Measure.restrict_iUnion hp fun i => (hc i).borel]
  infer_instance

#print axioms Covered.restrict
#print axioms Covered.disjoint
#print axioms Covered.sfinite

end NonLocalLib.Kernel.Slicing
