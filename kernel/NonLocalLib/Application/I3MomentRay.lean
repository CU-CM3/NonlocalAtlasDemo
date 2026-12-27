module

public import NonLocalLib.Application.I3MomentTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Differentiate the inverse powers along an observation ray
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I3.Moment
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace FourierTransform
open NonLocalLib.Kernel

variable {n : ℕ} {s a d r R B t : ℝ} {k : ℕ}
local notation "X" => Space n

variable {u g : Space n → ℝ} {w f : Space n → ℂ}
variable {x y v c : Space n} {Ω : Set (Space n)}

def ray (x v : X) (t : ℝ) := x+t • v

theorem ray_zero (x v : X) : ray x v 0 = x := by simp [ray]

theorem ray_lim (x v : X) : Tendsto (ray x v) (𝓝 0) (𝓝 x) := by
  have h : Continuous (ray x v) := by unfold ray;fun_prop
  simpa only [ray_zero] using h.tendsto 0

theorem ray_deriv (x v y : X) (t : ℝ) :
    HasDerivAt (fun q => y-ray x v q) (-v) t := by
  simpa [ray] using (((hasDerivAt_id' t).smul_const v).const_add x).const_sub y

theorem along_deriv (x v y : X) (t : ℝ) :
    HasDerivAt (fun q => ⟪y-ray x v q,v⟫) (-(‖v‖^2)) t := by
  simpa [inner_neg_left,real_inner_self_eq_norm_sq] using
    (ray_deriv x v y t).inner ℝ (hasDerivAt_const t v)

theorem radial_deriv (d : ℝ) (h : y ≠ ray x v t) :
    HasDerivAt (fun q => ‖y-ray x v q‖^(-d))
      (d * ⟪y-ray x v t,v⟫ * ‖y-ray x v t‖^(-(d+2))) t := by
  have hh := (norm_pos_iff.mpr (sub_ne_zero.mpr h))
  have e (a : X) (b : ℝ) : (‖a‖^2)^b = ‖a‖^((2:ℝ)*b) := by
    rw [← rpow_natCast_mul (norm_nonneg a)]
    simp
  have hr := (ray_deriv x v y t).norm_sq.rpow_const (p:=-d/2)
    (Or.inl (pow_ne_zero 2 hh.ne'))
  simp only [e,inner_neg_right,show (2:ℝ)*(-d/2) = -d by ring,
    show (2:ℝ)*(-d/2-1) = -(d+2) by ring] at hr
  convert hr using 1
  ring

end NonLocalLib.Application.I3.Moment
