module

public import NonLocalLib.Application.C9RotationHolder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded dual tests on increasing sets of finite measure
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Rotation
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Dirichlet
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}


def region (U : Field n) (k : ℕ) := closedBall (0 : X) k ∩ {x | ‖U x‖ ≤ k}

theorem region_meas (U : Field n) (k : ℕ) : MeasurableSet (region U k) :=
  measurableSet_closedBall.inter (measurableSet_le (Lp.stronglyMeasurable U).measurable.norm
    measurable_const)

def trim (U : Field n) (k : ℕ) := (region U k).indicator U

theorem trim_meas (U : Field n) (k : ℕ) : Measurable (trim U k) :=
  (Lp.stronglyMeasurable U).measurable.indicator (region_meas _ _)

theorem trim_mem (U : Field n) (k : ℕ) (p : ℝ≥0∞) : MemLp (trim U k) p volume := by
  apply (memLp_indicator_const p (region_meas U k).nullMeasurableSet (k:ℝ)
    (Or.inr ((measure_mono Set.inter_subset_left).trans_lt
      (isCompact_closedBall (0:X) k).measure_lt_top).ne)).mono
      (trim_meas U k).aestronglyMeasurable
  filter_upwards with x
  unfold trim
  by_cases hx : x ∈ region U k
  · rw [indicator_of_mem hx,indicator_of_mem hx,Real.norm_of_nonneg (Nat.cast_nonneg k)]
    exact hx.2
  rw [indicator_of_notMem hx,indicator_of_notMem hx]

theorem trim_lim (U : Field n) (x : X) : Tendsto (fun k => trim U k x) atTop (𝓝 (U x)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖U x‖)] with k hx hu
  exact (indicator_of_mem (show x ∈ region U k from ⟨by simpa only [mem_closedBall,dist_zero_right]
    using hx,hu⟩) _).symm

theorem trim_dp (hr : 1 < r) (U : Field n) (k : ℕ) (p : ℝ≥0∞) :
    MemLp (fun x => dualPower r (trim U k x)) p volume := by
  apply (memLp_indicator_const p (region_meas U k).nullMeasurableSet ((k:ℝ)^(r-1))
    (Or.inr ((measure_mono Set.inter_subset_left).trans_lt
      (isCompact_closedBall (0:X) k).measure_lt_top).ne)).mono
      ((dp_meas r).comp (trim_meas U k)).aestronglyMeasurable
  filter_upwards with x
  rw [Function.comp_apply,dp_norm hr,trim]
  by_cases hx : x ∈ region U k
  · rw [indicator_of_mem hx,indicator_of_mem hx,Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) hx.2 (sub_nonneg.mpr hr.le)
  rw [indicator_of_notMem hx,indicator_of_notMem hx,norm_zero,
    Real.zero_rpow (sub_pos.mpr hr).ne']

theorem trim_dot (hr : 1 < r) (U : Field n) (k : ℕ) (x : X) :
    U x * dualPower r (trim U k x) = ‖trim U k x‖ ^ r := by
  by_cases hx : x ∈ region U k
  · rw [trim,indicator_of_mem hx,dp_dot hr]
  simp [trim,hx,dualPower,Real.zero_rpow (show r ≠ 0 by linarith),polarity]

end NonLocalLib.Application.C9.Rotation
