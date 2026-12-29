module
public import NonLocalLib.Kernel.Orientation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two signs of the normal on countably many regular patches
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

theorem Oriented.of_unoriented (hJ : MeasurableSet J) (hN : Measurable N)
    {C : ℕ → Set E} {F : ℕ → E → E} (hc : ∀ i, Tangent (C i) (F i))
    (hm : ∀ i, Measurable (F i))
    (h0 : ∀ᵐ x ∂surface k E, x ∈ J → ∃ i, x ∈ C i ∧ (N x = F i x ∨ N x = -F i x)) :
    Oriented k J N := by
  let U (i : ℕ) := C i ∩ {x | N x = F i x}
  let V (i : ℕ) := C i ∩ {x | N x = -F i x}
  let A (i : ℕ) := if i % 2 = 0 then U (i/2) else V (i/2)
  have ht : ∀ i, Tangent (A i) N := by
    intro i
    unfold A
    split
    · exact ((hc _).restrict inter_subset_left
        ((hc _).borel.inter (measurableSet_eq_fun hN (hm _)))).rename fun _ h => h.2
    exact ((hc _).flip.restrict inter_subset_left
      ((hc _).borel.inter (measurableSet_eq_fun hN (hm _).neg))).rename fun _ h => h.2
  refine .of_cover hJ hN ht ?_
  have hz : ∀ᵐ x ∂surface k E, x ∉ J \ ⋃ i, A i := by
    filter_upwards [h0] with x hx ha
    obtain ⟨i,hi,hp|hp⟩ := hx ha.1
    · apply ha.2
      refine mem_iUnion.mpr ⟨2*i,?_⟩
      rw [show A (2*i) = U i by
        unfold A; rw [ite_eq_left (by omega), show 2*i/2 = i by omega]]
      exact ⟨hi,hp⟩
    apply ha.2
    refine mem_iUnion.mpr ⟨2*i+1,?_⟩
    rw [show A (2*i+1) = V i by
      unfold A; rw [ite_eq_right (by omega),show (2*i+1)/2 = i by omega]]
    exact ⟨hi,hp⟩
  rw [ae_iff] at hz
  simpa only [not_not,ofPred_mem_eq] using hz

#print axioms Oriented.of_unoriented

end NonLocalLib.Kernel.Slicing
