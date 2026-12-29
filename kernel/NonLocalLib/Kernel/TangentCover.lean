module
public import NonLocalLib.Kernel.TransverseCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A countable partition into pieces of finite area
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

/-- Local finiteness follows from projecting onto the nearby tangent plane. -/
theorem Tangent.locally_finite (h : Tangent J N) (hd : finrank ℝ E = k+1)
    (x : E) (hx : x ∈ J) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ surface k E (U ∩ J) < ∞ := by
  have hn := h.unit x hx
  have ht : |⟪N x,N x⟫| = 1 := by simp [hn]
  have hz : ⟪N x,N x⟫ ≠ 0 := by simp [hn]
  obtain ⟨U,ho,hu,hg⟩ := h.flat x hx (1/2) (by norm_num)
  let V := (U ∩ ball x 1) ∩ J
  have hp : narrow V (N x) (N x) 2 := by
    intro y hy z hz
    rw [ht,mul_one,show (1:ℝ)-1/2 = 1/2 by norm_num]
    exact hg y ⟨hy.1.1,hy.2⟩ z ⟨hz.1.1,hz.2⟩
  have hc := (comparison_area hd hn hn hz one_lt_two hp).2
  rw [ht,ENNReal.ofReal_one,one_mul] at hc
  refine ⟨U ∩ ball x 1,ho.inter isOpen_ball,⟨hu,mem_ball_self zero_lt_one⟩,hc.trans_lt ?_⟩
  have hh : volume (screenMap (N x) '' V) < ∞ := by
    exact (measure_mono (image_mono (show V ⊆ closedBall x 1 from
      fun _ hy => ball_subset_closedBall hy.1.2))).trans_lt
      ((isCompact_closedBall _ _).image (screenMap (N x)).continuous).measure_lt_top
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hh

theorem Tangent.finite_pieces (h : Tangent J N) (hd : finrank ℝ E = k+1) :
    ∃ C : ℕ → Set E, (∀ i, MeasurableSet (C i)) ∧ Pairwise (Function.onFun Disjoint C) ∧
      (∀ i, surface k E (C i) < ∞) ∧ ⋃ i, C i = J :=
  borel_partition (P:=fun T => surface k E T < ∞) h.borel (by simp)
    (fun hsub hp => (measure_mono hsub).trans_lt hp) (h.locally_finite hd)

#print axioms Tangent.locally_finite
#print axioms Tangent.finite_pieces

end NonLocalLib.Kernel.Slicing
