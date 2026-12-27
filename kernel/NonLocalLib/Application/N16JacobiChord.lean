module

public import NonLocalLib.Application.N16JacobiBeta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The positive-part profile on a chord

Write t = 1 − ‖x‖² and b = −⟪x,ω⟫. The exponent p will equal s+j. The factor r^(−1−2s) includes the radial Jacobian.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Jacobi
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped Real RealInnerProductSpace
open NonLocalLib.Kernel

variable {s t a b c d w p q x y z r R δ ε : ℝ} {i j k m n : ℕ}

def posPow (p t : ℝ) := (max t 0)^p

theorem posPow_of_pos (p : ℝ) (ht : 0 < t) : posPow p t = t^p := by
  rw [posPow,max_eq_left ht.le]

theorem posPow_zero (hp : 0 < p) (ht : t ≤ 0) : posPow p t = 0 := by
  rw [posPow,max_eq_right ht,Real.zero_rpow hp.ne']

theorem posPow_nn (p t : ℝ) : 0 ≤ posPow p t :=
  Real.rpow_nonneg (le_max_right _ _) _

theorem posPow_le (hp : 0 < p) (ht : t ≤ w) (hw : 0 ≤ w) : posPow p t ≤ w^p :=
  Real.rpow_le_rpow (le_max_right _ _) (max_le ht hw) hp.le

theorem posPow_mul (p : ℝ) (ht : 0 ≤ t) (w : ℝ) :
    posPow p (t*w) = t^p * posPow p w := by
  rw [posPow,posPow,← Real.mul_rpow ht (le_max_right _ _),mul_max_of_nonneg _ _ ht,mul_zero]

theorem posPow_cont (hp : 0 < p) : Continuous (posPow p) :=
  (Real.continuous_rpow_const hp.le).comp (continuous_id.max continuous_const)

def height (t b r : ℝ) := t+2*b*r-r^2

theorem height_le (t b r : ℝ) : height t b r ≤ max t 0 + b^2 := by
  unfold height
  linarith only [sq_nonneg (r-b),le_max_left t 0]

def ray (s p t b r : ℝ) :=
  (posPow p t - posPow p (height t b r)) * r^(-(1+2*s))

theorem ray_cont (hp : 0 < p) (s t b : ℝ) : ContinuousOn (ray s p t b) (Ioi 0) := by
  have hc : Continuous (fun r => posPow p (height t b r)) :=
    (posPow_cont hp).comp (show Continuous (height t b) by unfold height;fun_prop)
  exact (continuous_const.sub hc).continuousOn.mul (continuousOn_id.rpow_const
    fun r hr => Or.inl (ne_of_gt hr))

end NonLocalLib.Application.N16.Jacobi
