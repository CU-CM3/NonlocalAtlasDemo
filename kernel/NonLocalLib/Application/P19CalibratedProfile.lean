module
public import NonLocalLib.Application.P19CohesiveLaw
public import NonLocalLib.Kernel.AreaCalibration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · A bounded influence and its matching differentiable bond profile
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.Calibration
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Application.P19Slicing NonLocalLib.Application.P18P19.BondFlow
variable {a b s t : ℝ} {d k : ℕ}
open NonLocalLib.Kernel.Slicing

def cutoff (r : ℝ) := if r < 1 then (1:ℝ) else 0

theorem cutoff_meas : Measurable cutoff :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

theorem cutoff_range (r : ℝ) : cutoff r ∈ Icc (0:ℝ) 1 := by
  unfold cutoff
  split <;> simp

theorem cutoff_pos (d : ℕ) : 0 < ballInfluence d cutoff := by
  have h : ballInfluence d cutoff = volume.real (ball (0:Body d) 1) := by
    have hc : ballInfluence d cutoff = ∫ _ : Body d in ball 0 1, (1:ℝ) := by
      apply setIntegral_congr_fun measurableSet_ball
      intro x hx
      exact ite_eq_left (show ‖x‖ < 1 by simpa using hx)
    rw [hc,setIntegral_const,smul_eq_mul,mul_one]
  rw [h]
  exact omega_pos d

theorem material (ha : 0 < a) (hb : 0 < b) :
    Material cutoff (law a b) 1 a b :=
  ⟨zero_le_one,cutoff_meas,fun t _ => (cutoff_range t).2,fun t _ => (cutoff_range t).1,
    law_concave a hb,fun _ => law_pos ha hb,(law_smooth a b).continuous.continuousOn,
    ha,law_initial a hb,law_plateau ha hb⟩

theorem slope_bound (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) : |slope a b t| ≤ a := by
  unfold slope
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right ha.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

def profile (ha : 0 < a) (hb : 0 < b) : Profile :=
  Profile.ofSquare (law a b) (slope a b) a ha.le (law_zero a b)
    (fun x hx => hx.eq_or_lt.elim (fun h => by rw [← h,law_zero]) (fun h => (law_pos ha hb h).le))
    (fun t _ => law_deriv a hb t) (by unfold slope; fun_prop) (fun _ => slope_bound ha hb)

#print axioms cutoff_meas
#print axioms cutoff_range
#print axioms cutoff_pos
#print axioms material
#print axioms slope_bound

end NonLocalLib.Application.P19.Calibration
