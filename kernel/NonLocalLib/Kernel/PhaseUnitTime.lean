module

public import NonLocalLib.Kernel.PhasePointwise
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The unit time interval

This normalization gives the same scalar when testing spatial and
space-time constants against the constant one.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.ConservedPhase

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

instance time_probability : IsProbabilityMeasure (time 1) where
  measure_univ := by simp [time,Real.volume_Icc]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem distinct {r s : ℝ} (h : r ≠ s) :
    ¬ ((fun _ : ℝ => Const μ r) =ᵐ[time 1] fun _ => Const μ s) :=
  fun he => h (const_inj.mp he.exists.choose_spec)

theorem constant_diff (μ : Measure X) [IsProbabilityMeasure μ] (r s : ℝ) :
    ‖Const μ r - Const μ s‖ = |r-s| := by
  rw [show Const μ r - Const μ s = Const μ (r-s) by
    rw [const_smul μ r,const_smul μ s,const_smul μ (r-s),sub_smul],const_norm]

theorem const_at_zero (μ : Measure X) [IsProbabilityMeasure μ] : Const μ 0 = 0 := by
  rw [const_smul,zero_smul]

end NonLocalLib.Kernel.ConservedPhase
