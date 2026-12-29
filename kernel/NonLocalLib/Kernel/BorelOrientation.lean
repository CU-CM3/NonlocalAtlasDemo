module
public import NonLocalLib.Kernel.CapError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fix a measurable orientation of a line by its first nonzero test
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module TopologicalSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

def orientedSide (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Set E :=
  {n | ∃ i : ℕ, 0 < ⟪n,denseSeq E i⟫ ∧ ∀ j < i, ⟪n,denseSeq E j⟫ = 0}

theorem measurable_orientedSide (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    MeasurableSet (orientedSide E) := by
  have hm (i : ℕ) : Measurable fun n : E => ⟪n,denseSeq E i⟫ :=
    (continuous_id.inner continuous_const).measurable
  simp only [orientedSide,ofPred_exists,ofPred_and,ofPred_forall]
  exact MeasurableSet.iUnion fun i => (measurableSet_lt measurable_const (hm i)).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (hm j) measurable_const)

omit [MeasurableSpace E] [BorelSpace E] in
theorem unit_orientation (hn : ‖n‖ = 1) :
    n ∈ orientedSide E ∨ -n ∈ orientedSide E := by
  classical
  have h : ∃ i : ℕ, ⟪n,denseSeq E i⟫ ≠ 0 := by
    by_contra! hh
    have he : (fun x : E => ⟪n,x⟫) = (fun _ : E => (0:ℝ)) :=
      (denseRange_denseSeq E).equalizer (continuous_const.inner continuous_id)
        continuous_const (funext hh)
    have hz : ⟪n,n⟫ = 0 := congrFun he n
    rw [real_inner_self_eq_norm_sq,hn] at hz
    norm_num at hz
  have hl := Nat.find_spec h
  have h0 : ∀ j < Nat.find h, ⟪n,denseSeq E j⟫ = 0 :=
    fun j hj => not_not.mp (Nat.find_min h hj)
  rcases hl.lt_or_gt with ht | ht
  · right
    exact ⟨_,by rw [inner_neg_left]; exact neg_pos.mpr ht,fun j hj => by
      rw [inner_neg_left,h0 j hj,neg_zero]⟩
  exact Or.inl ⟨_,ht,h0⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem unique_orientation (hn : n ∈ orientedSide E) : -n ∉ orientedSide E := by
  rintro ⟨j,hj,hz⟩
  obtain ⟨i,hi,he⟩ := hn
  rw [inner_neg_left] at hj
  rcases lt_trichotomy i j with h | h | h
  · have hi' := hz i h
    rw [inner_neg_left] at hi'
    linarith
  · subst j; linarith
  · rw [he j h,neg_zero] at hj
    exact lt_irrefl _ hj

#print axioms measurable_orientedSide
#print axioms unit_orientation
#print axioms unique_orientation

end NonLocalLib.Kernel.Slicing
