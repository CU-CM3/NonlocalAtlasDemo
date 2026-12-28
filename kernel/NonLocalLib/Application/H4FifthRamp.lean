module

public import NonLocalLib.Application.H4FifthStable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Ramps for nonnegative scalar laws
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : Ω → ℝ} {Y : Ω' → ℝ} {a t : ℝ}

namespace Law

def ramp (n : ℕ) (t : ℝ) := min 1 (max 0 ((n:ℝ)*t))

theorem cont (n : ℕ) : Continuous (ramp n) := by unfold ramp; fun_prop

theorem norm (n : ℕ) (t : ℝ) : ‖ramp n t‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (show 0 ≤ ramp n t from le_min zero_le_one (le_max_left _ _))]
  exact min_le_left _ _

theorem zero (n : ℕ) (ht : t ≤ 0) : ramp n t = 0 := by
  rw [ramp,max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht),
    min_eq_right zero_le_one]

def window (P : Measure Ω) (X : Ω → ℝ) (n : ℕ) (t : ℝ) :=
  ∫ ω, ramp n (t-X ω) ∂P

theorem smooth (P : Measure Ω) [IsProbabilityMeasure P] (hm : Measurable X) (n : ℕ) :
    Curve (window P X n) := by
  refine ⟨continuous_iff_continuousAt.mpr (fun t => ?_),1,zero_le_one,fun t => ?_⟩
  · refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
      (Eventually.of_forall fun y => ((cont n).measurable.comp
        ((measurable_const (a:=y)).sub hm)).aestronglyMeasurable)
      (Eventually.of_forall fun _ => Eventually.of_forall fun _ => norm _ _)
      (integrable_const _) (Eventually.of_forall fun ω => ?_)
    exact ((cont n).comp (continuous_id.sub continuous_const)).continuousAt
  simpa [window] using norm_integral_le_of_norm_le_const
    (μ:=P) (f:=fun ω => ramp n (t-X ω)) (Eventually.of_forall fun _ => norm _ _)

theorem limit (hm : Measurable X) (t : ℝ) :
    Tendsto (fun n => window P X n t) atTop (𝓝 (P.real {ω | X ω < t})) := by
  have h := tendsto_integral_of_dominated_convergence (μ:=P)
    (F:=fun n ω => ramp n (t-X ω))
    (f:=({ω | X ω < t} : Set Ω).indicator (fun _ => (1:ℝ))) (fun _ => (1:ℝ))
    (fun n => ((cont n).measurable.comp (measurable_const.sub hm)).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun ω => norm _ _)
  have he : MeasurableSet {ω | X ω < t} := measurableSet_lt hm measurable_const
  simp only [integral_indicator he,setIntegral_const,smul_eq_mul,mul_one] at h
  apply h
  filter_upwards with ω
  by_cases ht : X ω < t
  · rw [indicator_of_mem ht]
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (1/(t-X ω)))] with n hn
    exact (min_eq_left (le_trans ((div_le_iff₀ (sub_pos.mpr ht)).mp hn) (le_max_right _ _))).symm
  rw [indicator_of_notMem ht]
  exact tendsto_const_nhds.congr (fun n => (zero n (sub_nonpos.mpr (le_of_not_gt ht))).symm)

#print axioms limit

end Law

end NonLocalLib.Application.H4.Fifth
