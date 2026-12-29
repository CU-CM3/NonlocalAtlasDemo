module
public import NonLocalLib.Kernel.VectorDetection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disjoint tangent charts with a chosen unit normal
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

/-- A measurable normal, with orientation fixed separately on each smooth
piece. Reversing both the normal and the signed density on a piece has
no effect on the measure it represents. -/
structure Oriented (k : ℕ) (J : Set E) (N : E → E) : Prop where
  borel : MeasurableSet J
  normal : Measurable N
  pieces : ∃ C : ℕ → Set E, (∀ i, Tangent (C i) N) ∧
    Pairwise (Function.onFun Disjoint C) ∧ (⋃ i, C i) ⊆ J ∧ surface k E (J \ ⋃ i, C i) = 0

omit [FiniteDimensional ℝ E] in
theorem Oriented.covered (h : Oriented k J N) : Covered k J := by
  obtain ⟨C,hc,_,_,h0⟩ := h.pieces
  exact ⟨h.borel,C,fun _ => N,hc,h0⟩

omit [FiniteDimensional ℝ E] in
theorem Oriented.restrict (h : Oriented k J N) (hs : T ⊆ J) (hm : MeasurableSet T) :
    Oriented k T N := by
  obtain ⟨C,hc,hp,_,h0⟩ := h.pieces
  refine ⟨hm,h.normal,fun i => T ∩ C i,
    fun i => (hc i).restrict inter_subset_right (hm.inter (hc i).borel),
    fun i j hij => (hp hij).mono inter_subset_right inter_subset_right,
    iUnion_subset fun i => inter_subset_left,?_⟩
  rw [← inter_iUnion,inter_comm,sdiff_inter_self_eq_sdiff]
  exact measure_mono_null (sdiff_subset_sdiff_left hs) h0

theorem Oriented.coarea (h : Oriented k J N) (hd : finrank ℝ E = k+1) (he : ‖e‖ = 1) :
    total e J = weighted k e N J := by
  obtain ⟨C,hc,hp,hs,h0⟩ := h.pieces
  have hsum := (Covered.add_counts hd (n:=fun _ => N) hc hp hs h0 he).2
  have heq : J =ᵐ[surface k E] ⋃ i, C i := by
    have hn : ∀ᵐ x ∂surface k E, x ∉ J \ ⋃ i, C i := by
      rw [ae_iff]
      simpa only [not_not,ofPred_mem_eq] using h0
    filter_upwards [hn] with x hx
    exact ⟨fun h => Classical.byContradiction fun h' => hx ⟨h,h'⟩,fun h => hs h⟩
  rw [hsum,weighted,Measure.restrict_congr_set heq,lintegral_iUnion (fun i => (hc i).borel) hp]
  exact tsum_congr fun i => ((hc i).coarea hd he).2

#print axioms Oriented.covered
#print axioms Oriented.restrict
#print axioms Oriented.coarea

end NonLocalLib.Kernel.Slicing
