module

public import NonLocalLib.Kernel.SliceGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Cell integrals and the norm of a step function -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable (P : Grid A B)

theorem Grid.length : 0 < P.stop - A := sub_pos.mpr (P.lt.trans_le P.right)

theorem Grid.split {f : ℝ → ℝ} (hf : IntervalIntegrable f volume A P.stop) :
    (∫ x in A..P.stop, f x) = ∑ i ∈ Finset.range P.N, ∫ x in P.t i..P.t (i+1), f x := by
  have h : ∀ k < P.N, IntervalIntegrable f volume (P.t k) (P.t (k+1)) := by
    intro i hi
    exact hf.mono_set (by
      rw [uIcc_of_le (P.strict.monotone (Nat.le_succ i)),uIcc_of_le (P.lt.le.trans P.right)]
      exact Icc_subset_Icc (P.left _) (P.bounded i hi))
  rw [intervalIntegral.sum_integral_adjacent_intervals h,P.zero]
  rfl

theorem Grid.constant (i : ℕ) (v : ℝ) :
    (∫ _ in P.t i..P.t (i+1), v) = P.h*v := by
  rw [intervalIntegral.integral_const,smul_eq_mul,P.succ,add_sub_cancel_left]

def Grid.piece (v : ℕ → ℝ) (x : ℝ) :=
  ∑ i ∈ Finset.range P.N, (P.cell i).indicator (fun _ => v i) x

theorem Grid.on_cell (v : ℕ → ℝ) {i : ℕ} (hi : i < P.N) {x : ℝ} (hx : x ∈ P.cell i) :
    P.piece v x = v i := by
  unfold piece
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi),indicator_of_mem hx]
  intro j _ hj
  exact indicator_of_notMem (Set.disjoint_right.mp (P.separate hj) hx) _

theorem Grid.outside (v : ℕ → ℝ) {x : ℝ} (hx : x ∉ Ioc A P.stop) :
    P.piece v x = 0 := by
  exact Finset.sum_eq_zero fun _ hi =>
    indicator_of_notMem (fun h => hx (P.in_box (mem_range.mp hi) h)) _

theorem Grid.mem (v : ℕ → ℝ) : MemLp (P.piece v) 2 := by
  unfold Grid.piece
  refine memLp_finsetSum (f := fun i => (P.cell i).indicator (fun _ => v i)) _ fun i _ => ?_
  exact (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr (memLp_const _)

theorem Grid.const_cell (v : ℕ → ℝ) {f : ℝ → ℝ} {i : ℕ} (hi : i < P.N) :
    (∫ x in P.t i..P.t (i+1), f (P.piece v x)) = P.h * f (v i) := by
  rw [← P.constant i (f _)]
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le (P.strict.monotone (Nat.le_succ i))]
  exact Eventually.of_forall fun _ hx => congrArg f (P.on_cell v hi hx)

theorem Grid.square (v : ℕ → ℝ) :
    (∫ x, (P.piece v x)^2) = ∑ i ∈ Finset.range P.N, P.h * (v i)^2 := by
  have hi := (P.mem v).integrable_sq
  have hz : (∫ x, (P.piece v x)^2) = ∫ x in A..P.stop, (P.piece v x)^2 := by
    rw [intervalIntegral.integral_of_le (P.lt.le.trans P.right)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [P.outside v hx]; norm_num)).symm
  rw [hz,P.split hi.intervalIntegrable]
  exact Finset.sum_congr rfl fun i hv => P.const_cell v (f := fun r => r^2) (mem_range.mp hv)

#print axioms Grid.split
#print axioms Grid.on_cell
#print axioms Grid.mem
#print axioms Grid.square
end NonLocalLib.Kernel.SliceLimit
