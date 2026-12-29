module
public import NonLocalLib.Kernel.OrientedCover
public import NonLocalLib.Kernel.LevelChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Assembling a chosen orientation from unoriented charts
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

omit [FiniteDimensional ℝ E] in
theorem Oriented.of_cover (hJ : MeasurableSet J) (hN : Measurable N) {C : ℕ → Set E}
    (hc : ∀ i, Tangent (C i) N) (h0 : surface k E (J \ ⋃ i, C i) = 0) :
    Oriented k J N := by
  let T i := J ∩ C i
  have hm : ∀ i, MeasurableSet (T i) := fun i => hJ.inter (hc i).borel
  refine ⟨hJ,hN,disjointed T,fun i => (hc i).restrict
    ((disjointed_subset T i).trans inter_subset_right) (MeasurableSet.disjointed hm i),
    disjoint_disjointed T,?_,?_⟩
  · rw [iUnion_disjointed]
    exact iUnion_subset fun _ => inter_subset_left
  rw [iUnion_disjointed,show (⋃ i, T i) = J ∩ ⋃ i, C i from (inter_iUnion _ _).symm,
    inter_comm,sdiff_inter_self_eq_sdiff]
  exact h0

omit [FiniteDimensional ℝ E] in
theorem Tangent.oriented (h : Tangent J N) (hm : Measurable N) (k : ℕ) :
    Oriented k J N := by
  apply Oriented.of_cover h.borel hm (C:=fun _ => J) (fun _ => h)
  rw [iUnion_const,sdiff_self,measure_empty]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem Tangent.flip (h : Tangent J N) : Tangent J (fun x => -N x) := by
  refine ⟨h.borel, fun x hx => (norm_neg _).trans (h.unit x hx), h.cont.neg,?_⟩
  intro x hx δ hδ
  obtain ⟨U,hU,hu,hs⟩ := h.flat x hx δ hδ
  exact ⟨U,hU,hu,fun y hy z hz => by rw [inner_neg_left,abs_neg]; exact hs y hy z hz⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem Tangent.rename (h : Tangent J N) {M : E → E} (hm : EqOn M N J) : Tangent J M := by
  refine ⟨h.borel, fun x hx => by rw [hm hx,h.unit x hx], h.cont.congr hm,?_⟩
  intro x hx δ hδ
  rw [hm hx]
  exact h.flat x hx δ hδ

#print axioms Oriented.of_cover
#print axioms Tangent.oriented
#print axioms Tangent.flip
#print axioms Tangent.rename

end NonLocalLib.Kernel.Slicing
