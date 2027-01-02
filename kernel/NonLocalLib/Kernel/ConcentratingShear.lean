module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A bounded displacement with simultaneous momentum and energy concentration

The open face z = 0 is outside the body. For every fixed z > 0 there is
no initial singularity, even for two-sided time. The displacement is at
most one. The singular limit occurs only after space integration.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.ConcentratingShear

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

def shift (t z : ℝ) := t^4 / (z+t^2)^2

def speed (t z : ℝ) := 4*z*t^3 / (z+t^2)^3

def accel (t z : ℝ) := 12*z*t^2*(z-t^2) / (z+t^2)^4

def energy (t z : ℝ) := speed t z ^ 2 / 2

def power (t z : ℝ) := speed t z * accel t z

variable {z : ℝ}

theorem shift_bounds (t : ℝ) (hz : 0 < z) : shift t z ∈ Icc (0:ℝ) 1 := by
  unfold shift
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  nlinarith [mul_nonneg hz.le (sq_nonneg t)]

theorem shift_deriv (t : ℝ) (hz : 0 < z) :
    HasDerivAt (fun s => shift s z) (speed t z) t := by
  have d := (hasDerivAt_id' t)
  have g := (d.pow 4).div (((d.pow 2).const_add z).pow 2)
    (by dsimp; positivity)
  convert g using 1
  · rfl
  unfold speed
  dsimp
  field_simp
  ring

theorem speed_deriv (t : ℝ) (hz : 0 < z) :
    HasDerivAt (fun s => speed s z) (accel t z) t := by
  have d := (hasDerivAt_id' t)
  have g := ((d.pow 3).const_mul (4*z)).div (((d.pow 2).const_add z).pow 3)
    (by dsimp; positivity)
  convert g using 1
  · rfl
  unfold accel
  dsimp
  field_simp
  ring

@[simp] theorem shift_zero (z : ℝ) : shift 0 z = 0 := by simp [shift]
@[simp] theorem speed_zero (z : ℝ) : speed 0 z = 0 := by simp [speed]
@[simp] theorem accel_zero (z : ℝ) : accel 0 z = 0 := by simp [accel]

/-- Every spatial slice admits a continuous extension to the closed slab. -/
theorem continuous_slices (t : ℝ) :
    ContinuousOn (shift t) (Icc 0 1) ∧ ContinuousOn (speed t) (Icc 0 1) ∧
    ContinuousOn (accel t) (Icc 0 1) := by
  by_cases ht : t = 0
  · subst t
    simp only [show shift 0 = fun _ => 0 from funext shift_zero,
      show speed 0 = fun _ => 0 from funext speed_zero,
      show accel 0 = fun _ => 0 from funext accel_zero, continuousOn_const, and_self]
  have hp : ∀ z ∈ Icc (0:ℝ) 1, 0 < z + t^2 :=
    fun _ hz => add_pos_of_nonneg_of_pos hz.1 (sq_pos_of_ne_zero ht)
  unfold shift speed accel
  exact ⟨continuousOn_const.div (by fun_prop) (fun z hz => pow_ne_zero _ (hp z hz).ne'),
    ContinuousOn.div (by fun_prop) (by fun_prop) (fun z hz => pow_ne_zero _ (hp z hz).ne'),
    ContinuousOn.div (by fun_prop) (by fun_prop) (fun z hz => pow_ne_zero _ (hp z hz).ne')⟩

theorem continuous_quadratic (t : ℝ) :
    ContinuousOn (energy t) (Icc 0 1) ∧ ContinuousOn (power t) (Icc 0 1) :=
  let s := (continuous_slices t).2
  ⟨(s.1.pow 2).div_const _, s.1.mul s.2⟩

end NonLocalLib.Kernel.ConcentratingShear
