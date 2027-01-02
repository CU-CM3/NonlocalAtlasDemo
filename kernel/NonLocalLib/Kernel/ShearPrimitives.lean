module

public import NonLocalLib.Kernel.ConcentratingShear
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Closed formulas for the three space integrals

In the variable w = z/(z+t²), the kinetic density with its Jacobian
is the fixed polynomial 8w²(1-w)².
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.ConcentratingShear

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

def profile (t z : ℝ) := z / (z+t^2)

def massPoly (w : ℝ) := 8 * (w^3/3 - w^4/2 + w^5/5)

def mass (t : ℝ) := massPoly (profile t 1)

def rate (t : ℝ) := -16*t^5 / (1+t^2)^6

def meanSpeed (t : ℝ) := 2*t / (1+t^2)^2

theorem massPoly_deriv (w : ℝ) :
    HasDerivAt massPoly (8*w^2*(1-w)^2) w := by
  have d := hasDerivAt_id' w
  have h := ((((d.pow 3).div_const 3).sub ((d.pow 4).div_const 2)).add
    ((d.pow 5).div_const 5)).const_mul 8
  convert h using 1
  · rfl
  dsimp
  ring

theorem profile_deriv {t z : ℝ} (h : 0 < z+t^2) :
    HasDerivAt (profile t) (t^2 / (z+t^2)^2) z := by
  have d := hasDerivAt_id' z
  convert d.div (d.add_const (t^2)) h.ne' using 1
  · rfl
  ring

theorem speed_primitive {t z : ℝ} (h : 0 < z+t^2) :
    HasDerivAt (fun r => 2*t*(profile t r)^2) (speed t z) z := by
  convert ((profile_deriv h).pow 2).const_mul (2*t) using 1
  unfold speed profile
  norm_num
  field_simp
  ring

theorem energy_primitive {t z : ℝ} (h : 0 < z+t^2) :
    HasDerivAt (fun r => massPoly (profile t r)) (energy t z) z := by
  convert (massPoly_deriv _).comp z (profile_deriv h) using 1
  · rfl
  unfold energy speed profile
  field_simp
  ring

theorem power_primitive {t z : ℝ} (h : 0 < z+t^2) :
    HasDerivAt (fun r => -16*r^3*t^5/(r+t^2)^6) (power t z) z := by
  have d := hasDerivAt_id' z
  have g := (((d.pow 3).const_mul (-16)).mul_const (t^5)).div
    ((d.add_const (t^2)).pow 6) (pow_ne_zero _ h.ne')
  convert g using 1
  unfold power speed accel
  dsimp
  field_simp
  ring

theorem mass_deriv (t : ℝ) : HasDerivAt mass (rate t) t := by
  have d := hasDerivAt_id' t
  have u := (hasDerivAt_const t (1:ℝ)).div ((d.pow 2).const_add 1)
    (by dsimp; positivity)
  convert (massPoly_deriv _).comp t u using 1
  · rfl
  unfold rate
  dsimp
  field_simp
  ring

theorem meanSpeed_deriv : HasDerivAt meanSpeed 2 0 := by
  have d := hasDerivAt_id' (0:ℝ)
  convert (d.const_mul 2).div (((d.pow 2).const_add 1).pow 2)
    (by norm_num) using 1
  · rfl
  norm_num

theorem mass_initial : mass 0 = 4/15 := by
  norm_num [mass,massPoly,profile]

end NonLocalLib.Kernel.ConcentratingShear
