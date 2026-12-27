module

public import NonLocalLib.Application.B7FlowOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Energy of a stopped primitive
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B7.Flow
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open ContinuousLinearMap

variable {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ}


def stopped (u : Paths T V) (t : ℝ) : Paths T V :=
  ((Lp.memLp u).indicator (measurableSet_Iic (a := t)).nullMeasurableSet).toLp _

omit [CompleteSpace V] [InnerProductSpace ℝ V] in
theorem stopped_ae (u : Paths T V) (t : ℝ) :
    ⇑(stopped u t) =ᵐ[clock T] (Iic t).indicator (⇑u) :=
  MemLp.coeFn_toLp _

omit [CompleteSpace V] in
theorem stopped_total (u : Paths T V) (t : ℝ) : total (stopped u t) = past u t :=
  (integral_congr_ae (stopped_ae u t)).trans (integral_indicator measurableSet_Iic)

omit [CompleteSpace V] in
theorem stopped_past (u : Paths T V) {r t : ℝ} (hr : r ≤ t) :
    past (stopped u t) r = past u r := by
  rw [past,past, integral_congr_ae (ae_restrict_of_ae (stopped_ae u t)),
    setIntegral_indicator measurableSet_Iic,inter_eq_left.mpr (Iic_subset_Iic.mpr hr)]

theorem norm_past (u : Paths T V) (t : ℝ) :
    ‖past u t‖^2 = 2 * ∫ r in Iic t, ⟪past u r,u r⟫ ∂clock T := by
  rw [← stopped_total,← past_pair,real_inner_comm,L2.inner_def,← integral_indicator measurableSet_Iic]
  congr 1
  apply integral_congr_ae
  filter_upwards [stopped_ae u t,left_ae (stopped u t)] with r hu hr
  rw [hu,hr]
  by_cases h : r ∈ Iic t
  · rw [indicator_of_mem h,indicator_of_mem h,stopped_past u h]
  rw [indicator_of_notMem h,indicator_of_notMem h,inner_zero_right]

theorem norm_primitive (u : Paths T V) (x : V) (t : ℝ) :
    ‖x+past u t‖^2 = ‖x‖^2 + 2 * ∫ r in Iic t, ⟪x+past u r,u r⟫ ∂clock T := by
  have hi : Integrable (fun r => ⟪past u r,u r⟫) (clock T) := by
    apply (L2.integrable_inner (𝕜 := ℝ) (left u) u).congr
    filter_upwards [left_ae u] with r hr
    rw [hr]
  simp_rw [inner_add_left]
  rw [integral_add ((path_int u).const_inner (𝕜 := ℝ) x).integrableOn hi.integrableOn,
    integral_inner (path_int u).integrableOn,norm_add_sq_real,norm_past]
  unfold past
  ring

end NonLocalLib.Application.B7.Flow
