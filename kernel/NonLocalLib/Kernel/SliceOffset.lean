module

public import NonLocalLib.Kernel.SlicePiece
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # A common offset for the energy and fidelity estimates -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable (P : Grid A B)

/-- Moving the evaluation point inside every cell by the same amount
recovers the integral exactly on averaging. -/
theorem Grid.average {f : ℝ → ℝ} (hf : IntervalIntegrable f volume A P.stop) :
    IntervalIntegrable (fun r => ∑ i ∈ Finset.range P.N, f (P.t i+r)) volume 0 P.h ∧
    (∫ r in (0:ℝ)..P.h, ∑ i ∈ Finset.range P.N, f (P.t i+r)) = ∫ x in A..P.stop, f x := by
  have h (i : ℕ) (hi : i ∈ Finset.range P.N) :
      IntervalIntegrable (fun r => f (P.t i+r)) volume 0 P.h := by
    have h₁ : IntervalIntegrable f volume (P.t i) (P.t (i+1)) :=
      hf.mono_set (by
        rw [uIcc_of_le (P.strict.monotone (Nat.le_succ i)),uIcc_of_le (P.lt.le.trans P.right)]
        exact Icc_subset_Icc (P.left _) (P.bounded i (mem_range.mp hi)))
    simpa only [P.succ,sub_self,add_sub_cancel_left] using h₁.comp_add_left (P.t i)
  constructor
  · have e : (fun r => ∑ i ∈ Finset.range P.N, f (P.t i+r)) =
        ∑ i ∈ Finset.range P.N, fun r => f (P.t i+r) := by ext; simp
    rw [e]
    exact IntervalIntegrable.sum _ h
  · rw [intervalIntegral.integral_finsetSum h,P.split hf]
    exact Finset.sum_congr rfl fun i _ => by
      rw [intervalIntegral.integral_comp_add_left,add_zero,P.succ]

theorem Grid.select {f : ℝ → ℝ} (hf : IntervalIntegrable f volume A P.stop) {K : ℝ}
    (hc : (∫ x in A..P.stop, f x) < K) :
    ∃ r ∈ Icc 0 P.h, P.h * (∑ i ∈ Finset.range P.N, f (P.t i+r)) < K := by
  by_contra! ht
  have hi := intervalIntegral.integral_mono_on P.pos.le (intervalIntegrable_const
    (c := K/P.h)) (P.average hf).1 (fun r hr => (div_le_iff₀' P.pos).mpr (ht r hr))
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_div_cancel₀ _ P.pos.ne',
    (P.average hf).2] at hi
  exact hc.not_ge hi

theorem Grid.contains {i : ℕ} (hi : i < P.N) {r : ℝ} (hr : r ∈ Icc 0 P.h) :
    P.t i + r ∈ Icc A (B+1) := by
  constructor
  · exact (P.left i).trans (le_add_of_nonneg_right hr.1)
  · exact (add_le_add_right hr.2 _).trans
      ((P.succ i) ▸ ((P.bounded i hi).trans P.end_le))

theorem Grid.volume : (P.N:ℝ)*P.h ≤ B+1-A := by linarith [P.cap]

#print axioms Grid.average
#print axioms Grid.select
#print axioms Grid.contains
#print axioms Grid.volume
end NonLocalLib.Kernel.SliceLimit
