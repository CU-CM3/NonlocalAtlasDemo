module

public import NonLocalLib.Application.F1EndpointCut
public import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Splitting a bond at its midpoint with the exact dilation power
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F1.Endpoint
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {d : ℕ} {p s q θ r a b c x y z t : ℝ} {k n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {X Y : E}

def mid (X Y : E) := AffineMap.homothety X (1/2:ℝ) Y

theorem mid_eval (X Y : E) : mid X Y = (1/2:ℝ) • (Y-X)+X := by
  simp [mid,AffineMap.homothety_apply]

theorem mid_swap (X Y : E) : mid X Y = mid Y X := by
  rw [mid_eval,mid_eval]
  module

theorem mid_dist (X Y : E) : ‖X-Y‖ = 2*‖X-mid X Y‖ := by
  rw [norm_sub_rev X (mid X Y),mid_eval,add_sub_cancel_right,norm_smul,
    Real.norm_eq_abs,abs_of_pos (by norm_num),norm_sub_rev Y X]
  ring

def factor (p a : ℝ) := ((2:ℝ)^p/2)/(2:ℝ)^a

theorem reduce_kernel (a t : ℝ) (X Y : E) :
    max ((‖X-Y‖^a)⁻¹-t/(2:ℝ)^a) 0 =
      max ((‖X-mid X Y‖^a)⁻¹-t) 0/(2:ℝ)^a := by
  rw [mid_dist,Real.mul_rpow (by norm_num) (by positivity),mul_inv,
    mul_comm ((2:ℝ)^a)⁻¹,← div_eq_mul_inv,← sub_div,
    ← max_div_div_right (by positivity)]
  simp

theorem bisect (hp : 1 ≤ p) (a t : ℝ) (f : E → ℝ) (X Y : E) :
    cut a p (t/(2:ℝ)^a) f X Y ≤
      factor p a * (cut a p t f X (mid X Y) + cut a p t f Y (mid Y X)) := by
  have h : ‖Y-mid Y X‖ = ‖X-mid X Y‖ := by
    linarith [mid_dist X Y,mid_dist Y X,norm_sub_rev X Y]
  rw [cut,cut,cut,reduce_kernel,h,mid_swap Y X,abs_sub_comm (f Y)]
  exact (mul_le_mul_of_nonneg_left (split hp (f X) (f (mid X Y)) (f Y))
    (by positivity)).trans_eq (by unfold factor;ring)

theorem total_factor (p s : ℝ) (d : ℕ) :
    factor p (weight d s p) * (2 * (2:ℝ)^d) = (2:ℝ)^(p*(1-s)) := by
  rw [factor,weight,Real.rpow_add (by norm_num),Real.rpow_natCast,
    show p*(1-s) = p-s*p by ring,Real.rpow_sub (by norm_num)]
  field_simp

end NonLocalLib.Application.F1.Endpoint
