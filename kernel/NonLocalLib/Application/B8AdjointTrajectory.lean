module

public import NonLocalLib.Application.B7FlowTrace
public import NonLocalLib.Application.B7FlowEvolution
public import NonLocalLib.Kernel.JumpBilinear
public import NonLocalLib.Kernel.JumpFormSupport
public import NonLocalLib.Kernel.JumpFormClosure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# B8 · interpreting the time primitive in the ambient Hilbert space
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.B8.Adjoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.B7.Flow
open ContinuousLinearMap

variable {H Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {T : ℝ}

open NonLocalLib.Kernel

def track (x : H) (v : Paths T H) (t : ℝ) := x + past v t

omit [CompleteSpace H] in
theorem start (x : H) (v : Paths T H) : track x v 0 = x := by
  rw [track,past_zero,add_zero]

omit [CompleteSpace H] in
theorem trajectory (ht : 0 < T) (x : H) (v : Paths T H) :
    Ascending.Path T (track x v) v := by
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr (path_int v),?_⟩
  intro t h
  rw [start,track,past_interval _ h.1,intervalIntegral.integral_of_le h.1,
    intervalIntegral.integral_of_le h.1]
  unfold clock
  rw [Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right h.2)]

omit [CompleteSpace H] in
theorem continuous (ht : 0 < T) (x : H) (v : Paths T H) :
    ContinuousOn (track x v) (Icc 0 T) := by
  have h := (trajectory ht x v).translate ht.le (h := 0) (by simp) (by simp)
  simpa only [add_zero,uIcc_of_le ht.le] using h.continuousOn

omit [CompleteSpace H] in
theorem top (ht : 0 < T) (x : H) (v : Paths T H) :
    MemLp (track x v) ∞ (clock T) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuous ht x v)
  have ha : AEStronglyMeasurable (track x v) (clock T) :=
    aestronglyMeasurable_const.add (past_mem v).aestronglyMeasurable
  apply memLp_top_of_bound ha C
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
  exact hC t (Ioc_subset_Icc_self ht')

end NonLocalLib.Application.B8.Adjoint
