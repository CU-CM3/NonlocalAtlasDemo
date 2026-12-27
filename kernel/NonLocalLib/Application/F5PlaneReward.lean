module

public import NonLocalLib.Application.F5PlaneRootContacts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A scale-independent lower bound on the integrated gain
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Planar
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {s α b r t R C A : ℝ} {x y z h v : H} {f g : H → ℝ}
local notation "vol" => (volume : Measure H)

variable {L : ℝ}

def reward (s L : ℝ) (w : H) : H → ℝ :=
  (ball w (‖w‖/16)).indicator (fun _ => L*‖w‖/2 * (2*‖w‖)^exponent H s)

def gain (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] (s : ℝ) :=
  (volume : Measure H).real (ball 0 1) / 16^Module.finrank ℝ H * ((2:ℝ)^exponent H s/2)

theorem gain_pos (s : ℝ) : 0 < gain H s := by
  have h : 0 < (vol).real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos vol 0 zero_lt_one).ne' measure_ball_lt_top.ne
  unfold gain
  positivity

theorem int_reward (s L : ℝ) (w : H) : Integrable (reward s L w) vol :=
  (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball

theorem gain_scale {n : ℕ} (hs : 0 < s) (hr : 0 < r) (hr' : r ≤ 1) :
    1 ≤ r^n*r*r^(-(n:ℝ)-1-s) := by
  calc
    1 = r^(0:ℝ) := (Real.rpow_zero _).symm
    _ ≤ r^((n:ℝ)+1+(-(n:ℝ)-1-s)) :=
      Real.rpow_le_rpow_of_exponent_ge hr hr' (by linarith)
    _ = _ := by rw [Real.rpow_add hr,Real.rpow_add hr,Real.rpow_natCast,Real.rpow_one]

theorem reward_integral (hs : 0 < s) (hL : 0 < L) (hx : 0 < ‖x‖) (hx' : ‖x‖ ≤ 1) :
    L*gain H s ≤ ∫ w, reward s L x w := by
  unfold reward gain Measure.real
  rw [integral_indicator_const _ measurableSet_ball,smul_eq_mul,Measure.real,
    (vol).addHaar_ball_of_pos x (by positivity : 0 < ‖x‖/16),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),div_pow,Real.mul_rpow (by norm_num) hx.le]
  have h := gain_scale (n:=Module.finrank ℝ H) hs hx hx'
  calc
    _ ≤ L*gain H s * (‖x‖^Module.finrank ℝ H * ‖x‖ * ‖x‖^exponent H s) :=
      le_mul_of_one_le_right (mul_pos hL (gain_pos _)).le h
    _ = _ := by unfold gain Measure.real; ring

end NonLocalLib.Application.F5.Planar
