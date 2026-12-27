module

public import NonLocalLib.Application.F1EndpointOrders
public import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A subtractive truncation of the fractional kernel
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F1.Endpoint
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {d : ℕ} {p s q θ r a b c x y z t : ℝ} {k n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] {f : E → ℝ} {X Y : E}

theorem average_power (hp : 1 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)^p ≤ (2:ℝ)^p/2*(x^p+y^p) := by
  have h := (convexOn_rpow hp).2 (show x ∈ Ici (0:ℝ) from hx)
    (show y ∈ Ici (0:ℝ) from hy) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show x+y = 2*(1/2*x+1/2*y) by ring,Real.mul_rpow (by norm_num) (by positivity)]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)

theorem split (hp : 1 ≤ p) (x y z : ℝ) :
    |x-z|^p ≤ (2:ℝ)^p/2*(|x-y|^p+|y-z|^p) :=
  (Real.rpow_le_rpow (abs_nonneg _) (abs_sub_le x y z) (zero_le_one.trans hp)).trans
    (average_power hp (abs_nonneg _) (abs_nonneg _))

def raw (a p : ℝ) (f : E → ℝ) (X Y : E) := (‖X-Y‖^a)⁻¹ * |f X-f Y|^p

def cut (a p t : ℝ) (f : E → ℝ) (X Y : E) :=
  max ((‖X-Y‖^a)⁻¹-t) 0 * |f X-f Y|^p

theorem cut_nn : 0 ≤ cut a p t f X Y :=
  mul_nonneg (le_max_right _ _) (by positivity)

theorem cut_le (ht : 0 ≤ t) : cut a p t f X Y ≤ raw a p f X Y :=
  mul_le_mul_of_nonneg_right (max_le (sub_le_self _ ht) (by positivity)) (by positivity)

theorem cut_symm (a p t : ℝ) (f : E → ℝ) (X Y : E) : cut a p t f X Y = cut a p t f Y X := by
  rw [cut,cut,norm_sub_rev,abs_sub_comm]

theorem cut_diff (hr : 0 < r) (ha : 1 ≤ a) :
    0 ≤ cut a p ((r^a)⁻¹/(2:ℝ)^a) f X Y - cut a p (r^a)⁻¹ f X Y := by
  have g := (Real.rpow_one 2).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) ha)
  have h := div_le_self (show 0 ≤ (r^a)⁻¹ by positivity) (show 1 ≤ (2:ℝ)^a by linarith)
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (max_le_max (sub_le_sub_left h _) le_rfl)
    (by positivity))

theorem cut_scale (hr : 0 < r) (hp : 0 < p) (ha : 1 ≤ a)
    (h : ‖X-Y‖ ≤ r) :
    (r^a)⁻¹/2 * |f X-f Y|^p ≤
      cut a p ((r^a)⁻¹/(2:ℝ)^a) f X Y - cut a p (r^a)⁻¹ f X Y := by
  by_cases e : X = Y
  · simp [e,cut,Real.zero_rpow hp.ne']
  have n := Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr e)) a
  have m := inv_anti₀ n (Real.rpow_le_rpow (norm_nonneg _) h (zero_le_one.trans ha))
  have g := (Real.rpow_one 2).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) ha)
  have l := div_le_div_of_nonneg_left (show 0 ≤ (r^a)⁻¹ by positivity) (by norm_num) g
  rw [cut,cut,← sub_mul,max_eq_left (sub_nonneg.mpr m)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith [le_max_left ((‖X-Y‖^a)⁻¹ - (r^a)⁻¹/(2:ℝ)^a) 0]

end NonLocalLib.Application.F1.Endpoint
