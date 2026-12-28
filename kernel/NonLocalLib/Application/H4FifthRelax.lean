module

public import NonLocalLib.Application.H4FifthEigen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Positive decreasing relaxation with the exact Laplace transform
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {β a t : ℝ}
open Real
namespace Modes
variable {μ : ℕ → ℝ} {a b : ℕ → ℝ}

variable {c s : ℝ}

theorem relax_pos {P : Measure Ω} {U : Ω → ℝ → ℝ} (c t : ℝ) :
    0 ≤ relax P U c t := integral_nonneg (fun _ => (exp_pos _).le)

theorem relax_int (H : Stable P U β) (hc : 0 ≤ c) (t : ℝ) :
    Integrable (fun ω => exp (-c * inverse (U ω) t)) P := by
  apply (integrable_const (1:ℝ)).mono' ((measurable_const.mul
    (H.meas t)).exp.aestronglyMeasurable)
  filter_upwards with ω
  rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) ((H.clock.paths ω).inverse_nonneg _)

theorem relax_antitone (H : Stable P U β) (hc : 0 ≤ c) : Antitone (relax P U c) := by
  intro t r ht
  apply integral_mono (relax_int H hc r) (relax_int H hc t)
  intro ω
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    ((H.clock.paths ω).inverse_monotone ht) (neg_nonpos.mpr hc))

theorem relax_le (H : Stable P U β) (hc : 0 ≤ c) (t : ℝ) : relax P U c t ≤ 1 := by
  have hi := integral_mono (relax_int H hc t) (integrable_const 1) (fun ω =>
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hc) ((H.clock.paths ω).inverse_nonneg _)))
  simpa only [relax,integral_const,probReal_univ,one_smul] using hi

def expOrbit (c r : ℝ) := exp (-c * max 0 r)

theorem exp_curve (hc : 0 ≤ c) : Curve (expOrbit c) := by
  refine ⟨by unfold expOrbit; fun_prop,1,zero_le_one,fun r => ?_⟩
  rw [expOrbit,Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (le_max_left _ _)

omit [IsProbabilityMeasure P] in
theorem relax_mix (H : Stable P U β) (c : ℝ) : relax P U c = mix P U (expOrbit c) := by
  funext t
  apply integral_congr_ae
  filter_upwards with ω
  rw [expOrbit,max_eq_right ((H.clock.paths ω).inverse_nonneg _)]

theorem relax_curve (H : Stable P U β) (hc : 0 ≤ c) : Curve (relax P U c) :=
  (relax_mix H c).symm ▸ curve H.clock (exp_curve hc)

theorem exp_lap (hc : 0 ≤ c) (hs : 0 < s) : lap s (expOrbit c) = 1/(s+c) := by
  have h : lap s (expOrbit c) = lap (s+c) (fun _ => (1:ℝ)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    rw [weighted,weighted,expOrbit,max_eq_right (le_of_lt hr),smul_eq_mul,smul_eq_mul,
      mul_one,← exp_add]
    congr 1
    ring
  rw [h,lap_const (add_pos_of_pos_of_nonneg hs hc),smul_eq_mul,mul_one]

theorem relax_lap (H : Stable P U β) (hc : 0 ≤ c) (hs : 0 < s) :
    lap s (relax P U c) = s^(β-1)/(s^β+c) := by
  rw [relax_mix H,H.transform (exp_curve hc) hs,exp_lap hc (Real.rpow_pos_of_pos hs _),
    smul_eq_mul,mul_one_div]

#print axioms relax_lap

end Modes

end NonLocalLib.Application.H4.Fifth
