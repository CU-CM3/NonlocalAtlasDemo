module

public import NonLocalLib.Application.N16JacobiLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scaling the chord at a boundary point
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
variable {A B M C H L : ℝ} {F D : ℝ → ℝ}
variable {U V D₀ ρ : ℝ}

theorem ray_null (hp : 0 < p) (hb : b ≤ 0) (hr : 0 < r) :
    ray s p 0 b r = 0 := by
  have h : height 0 b r ≤ 0 := by unfold height;nlinarith
  rw [ray,posPow_zero hp le_rfl,posPow_zero hp h,sub_self,zero_mul]

theorem endpoint_factor (s : ℝ) (j : ℕ) (hB : 0 < B) :
    B * (B^2)^(s+(j:ℝ)) * B^(-(1+2*s)) = B^(2*j) := by
  rw [scale_sq _ hB,← Real.rpow_natCast B (2*j)]
  calc
    _ = B^(1 + 2*(s+(j:ℝ)) + -(1+2*s)) := by
      rw [Real.rpow_add hB,Real.rpow_add hB,Real.rpow_one]
    _ = _ := by push_cast;ring_nf

theorem endpoint_density (hs : 0 < s) (j : ℕ) (hb : 0 < b) (hr : r ∈ Ioc (0:ℝ) 1) :
    (2*b)*both s (s+j) 0 b (2*b*r) =
      -((2*b)^(2*j))*density ((j:ℝ)-s) (s+j+1) r := by
  let B := 2*b
  have hB : 0 < B := by unfold B;positivity
  have hp : 0 < s+(j:ℝ) := by positivity
  have hr' := hr.1
  have h : height 0 b (2*b*r) = B^2*(r*(1-r)) := by unfold height B; ring
  have hm : 0 ≤ r*(1-r) := mul_nonneg hr.1.le (sub_nonneg.mpr hr.2)
  rw [both,ray_null hp (neg_nonpos.mpr hb.le) (by positivity),add_zero,ray,posPow_zero hp le_rfl,
    zero_sub,h,posPow_mul _ (sq_nonneg _),posPow,max_eq_left hm,
    Real.mul_rpow hr.1.le (sub_nonneg.mpr hr.2),Real.mul_rpow hB.le hr.1.le,
    density,add_sub_cancel_right]
  have he : r^(s+(j:ℝ))*r^(-(1+2*s)) = r^((j:ℝ)-s-1) := by
    rw [← Real.rpow_add hr.1];ring_nf
  rw [← he,← endpoint_factor s j hB]
  unfold B
  ring

theorem endpoint_outside (hp : 0 < p) (hb : 0 < b) (hr : 1 < r) :
    both s p 0 b (2*b*r) = 0 := by
  have h : height 0 b (2*b*r) = (2*b)^2*r*(1-r) := by unfold height; ring
  have ha : height 0 b (2*b*r) ≤ 0 := by
    rw [h]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  rw [both,ray_null hp (neg_nonpos.mpr hb.le) (by positivity),add_zero,ray,posPow_zero hp le_rfl,
    posPow_zero hp ha,sub_self,zero_mul]

end NonLocalLib.Application.N16.Jacobi
