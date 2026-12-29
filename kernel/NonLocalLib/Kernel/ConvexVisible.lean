module
public import NonLocalLib.Kernel.ObstacleThin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Density at the outer boundary of a convex body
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

theorem convex_visible (hc : Convex ℝ U) (ho : IsOpen U) :
    includesDensityOne U := by
  intro x hx
  by_contra hn
  obtain ⟨r,hh,hr⟩ := ((hx (1/4) (by norm_num)).and self_mem_nhdsWithin).exists
  have hr' : 0 < r := hr
  let A := U ∩ closedBall x r
  let F := (x+x) +ᵥ ((-1:ℝ) • A)
  have hA : MeasurableSet A := ho.measurableSet.inter measurableSet_closedBall
  have hi : A ⊆ closedBall x r := inter_subset_right
  have hF : F ⊆ closedBall x r := by
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    dsimp only
    rw [vadd_eq_add,neg_one_smul,mem_closedBall,dist_eq_norm,
      show x+x + -z - x = x-z by abel,← dist_eq_norm,dist_comm]
    exact hz.2
  have hd : Disjoint A F := by
    apply disjoint_left.mpr
    rintro _ h ⟨_,⟨z,hz,rfl⟩,rfl⟩
    have hm := hc.midpoint_mem hz.1 h.1
    dsimp only at hm
    rw [midpoint_eq_smul_add,vadd_eq_add,neg_one_smul,show z+(x+x + -z) = x+x by abel,
      ← two_smul ℝ,invOf_smul_smul] at hm
    exact hn hm
  have hv : volume.real F = volume.real A := by
    unfold Measure.real F
    rw [measure_vadd,Measure.addHaar_smul,abs_pow,abs_neg,abs_one,one_pow,
      ENNReal.ofReal_one,one_mul]
  have hl := measureReal_mono (μ := volume) (union_subset hi hF) measure_closedBall_lt_top.ne
  rw [measureReal_union' hd hA
    (ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hi))
    (ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hF)),hv] at hl
  have hp : 0 < volume.real (closedBall x r) := by
    rw [Measure.addHaar_real_closedBall volume x hr'.le]
    exact mul_pos (pow_pos hr' _) (unit_ball_positive E)
  change (1-1/4) * volume.real (closedBall x r) ≤ volume.real A at hh
  linarith

#print axioms convex_visible

end NonLocalLib.Kernel.SliceLimit
