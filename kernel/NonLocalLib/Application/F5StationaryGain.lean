module

public import NonLocalLib.Application.F5StationaryMask
public import NonLocalLib.Application.F5StationaryCork
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, estimating the positive and negative contributions separately
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

def bump (z : X) (r c : ℝ) := shield z (c/8*r) (c/8*r)

theorem gain (hr : 0 < r) (hc : c ∈ Ioc (0:ℝ) 1) (hu : ‖e‖ = 1)
    (hz : z ∈ ball x (r/4)) (hh : c*r ≤ height x e z)
    (hy : y ∈ closedBall z (c/8*r+c/8*r)) :
    c*bump z r c y ≤ speed x r y * (2*height x e y/r) := by
  have hl := mul_le_of_le_one_left hr.le hc.2
  have h₁ := mem_closedBall.mp hy
  have ha : y ∈ closedBall x (r/2) :=
    mem_closedBall.mpr (by linarith [dist_triangle y z x,mem_ball.mp hz])
  rw [speed_in hr ha,one_mul]
  refine (mul_le_of_le_one_right hc.1.le (shield_le _ _ _ _)).trans ?_
  exact (le_div_iff₀ hr).mpr
    (by linarith [height_diff x z y hu,dist_comm z y,mul_pos hc.1 hr])

theorem cost (y : X) (hr : 0 < r) (hb : 0 < B) (hu : ‖e‖ = 1) :
    0 ≤ speed x r y * (2*height x e y/r) +
      (4*B*r)*speed x r y + 2*mask x e r B y := by
  by_cases hy : y ∈ closedBall x r
  · rcases le_total (height x e y) (-(2*B*r^2)) with hh|hh
    · rw [mask_one hr hb hh]
      have h : ‖y-x‖ ≤ r := by simpa [dist_eq_norm] using hy
      have hh' : -2 ≤ 2*height x e y/r := (le_div_iff₀ hr).mpr
        (by linarith [(abs_le.mp (height_bounds x y hu)).1])
      linarith [mul_le_mul_of_nonneg_left hh' (speed_nn x y r),
        mul_nonneg (show 0 ≤ 4*B*r by positivity) (speed_nn x y r)]
    have hh' : -(4*B*r) ≤ 2*height x e y/r := (le_div_iff₀ hr).mpr (by linarith)
    linarith [mul_le_mul_of_nonneg_left hh' (speed_nn x y r),mask_nn x e y r B]
  simp [speed_out hr hy,mask]

theorem trade (y : X) (hr : 0 < r) (hb : 0 < B)
    (hc : c ∈ Ioc (0:ℝ) 1) (hu : ‖e‖ = 1)
    (hz : z ∈ ball x (r/4)) (hh : c*r ≤ height x e z) :
    c*bump z r c y ≤ speed x r y * (2*height x e y/r) +
      (4*B*r)*speed x r y + 2*mask x e r B y := by
  by_cases hy : y ∈ closedBall z (c/8*r+c/8*r)
  · linarith [gain hr hc hu hz hh hy,mask_nn x e y r B,
      mul_nonneg (show 0 ≤ 4*B*r by positivity) (speed_nn x y r)]
  have hp : 0 < c/8*r := mul_pos (div_pos hc.1 (by norm_num)) hr
  rw [bump,shield_outer hp hp hy,mul_zero]
  exact cost y hr hb hu

#print axioms trade

end NonLocalLib.Application.F5.ClassicalArea
