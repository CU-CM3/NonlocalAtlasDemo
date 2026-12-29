module
public import NonLocalLib.Kernel.ChartOrientation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A measurable choice of normal from countably many overlapping pieces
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

theorem Covered.orient (h : Covered k J) : ∃ N : E → E, Oriented k J N := by
  obtain ⟨C,F,hc,hp,hs,h0⟩ := h.disjoint
  let N := fun x => ∑' i, (C i).indicator (F i) x
  have hm : Measurable N :=
    Measurable.tsum (fun i => (hc i).measurable_normal)
  refine ⟨N,h.borel,hm,C,?_,hp,hs,h0⟩
  intro i
  apply (hc i).rename
  intro x hx
  unfold N
  rw [tsum_eq_single i,indicator_of_mem hx]
  intro j hj
  exact indicator_of_notMem (show x ∉ C j from (disjoint_left.mp (hp hj.symm)) hx) _

omit [FiniteDimensional ℝ E] in
theorem Oriented.unit_ae (h : Oriented k J N) :
    ∀ᵐ x ∂(surface k E).restrict J, ‖N x‖ = 1 := by
  obtain ⟨C,hc,_,_,hz⟩ := h.pieces
  rw [ae_restrict_iff' h.borel,ae_iff]
  apply measure_mono_null _ hz
  intro x hx
  classical
  exact ⟨(not_imp.mp hx).1,fun hh => by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hh
    exact (not_imp.mp hx).2 ((hc i).unit x hi)⟩

#print axioms Covered.orient
#print axioms Oriented.unit_ae

end NonLocalLib.Kernel.Slicing
