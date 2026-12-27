module

public import NonLocalLib.Application.F5PlaneOperator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Growth on expanding balls and a uniform bound after recentering
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Planar
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {H : Type*} [NormedAddCommGroup H]
    {s α b r t R C A : ℝ} {x y z h v : H} {f g : H → ℝ}

def AtScale (b C : ℝ) (f : H → ℝ) : Prop :=
  ∀ R : ℝ, 1 ≤ R → ∀ x, ‖x‖ ≤ R → |f x| ≤ C * R^b

def Scale (b : ℝ) (f : H → ℝ) : Prop := ∃ C > (0:ℝ), AtScale b C f

theorem gauge_one (α : ℝ) (x : H) : 1 ≤ gauge α x :=
  le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)

theorem gauge_pos (α : ℝ) (x : H) : 0 < gauge α x := zero_lt_one.trans_le (gauge_one α x)

theorem gauge_neg (α : ℝ) (x : H) : gauge α (-x) = gauge α x := by
  simp [gauge]

theorem Grows.scale (hf : Grows α f) (ha : 0 ≤ α) : Scale (1+α) f := by
  obtain ⟨K,hK,hf⟩ := hf
  refine ⟨2*K,by positivity,fun R hR x hx => (hf x).trans ?_⟩
  have u : 0 ≤ 1+α := by positivity
  have h := Real.rpow_le_rpow (norm_nonneg x) hx u
  have l := Real.one_le_rpow hR u
  unfold gauge
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add l h) hK.le]

theorem gauge_factor (hb : b ≤ 1+α) (z : H) :
    (max 1 ‖z‖)^b ≤ gauge α z := by
  apply (Real.rpow_le_rpow_of_exponent_le (le_max_left 1 ‖z‖) hb).trans
  rcases le_total ‖z‖ 1 with h|h
  · rw [max_eq_left h,Real.one_rpow]
    exact gauge_one _ _
  rw [max_eq_right h]
  exact le_add_of_nonneg_left zero_le_one

variable [InnerProductSpace ℝ H]

theorem AtScale.recenter (bound : AtScale b C f) (hc : 0 < C)
    (ha' : α ≤ 1) (hb : b ≤ 1+α)
    (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) (z : H) :
    |f (x+R • z)| ≤ (4*C*R^b)*gauge α z := by
  let m := max 1 ‖z‖
  have hm : 1 ≤ m := le_max_left _ _
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hl := mul_le_mul_of_nonneg_left hm hr.le
  have hu := mul_le_mul_of_nonneg_left (le_max_right 1 ‖z‖) hr.le
  have hh : ‖x+R • z‖ ≤ 2*R*m := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    unfold m at *
    linarith
  apply (bound (2*R*m) (by linarith) _ hh).trans
  have h2 : (2:ℝ)^b ≤ 4 := by
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by linarith : b ≤ 2)).trans
    norm_num
  have hm' : 0 ≤ m := zero_le_one.trans hm
  rw [Real.mul_rpow (by positivity) hm',Real.mul_rpow (by norm_num) hr.le]
  calc
    _ ≤ C*(4*R^b*gauge α z) := by
      gcongr
      exact gauge_factor hb z
    _ = _ := by ring

end NonLocalLib.Application.F5.Planar
