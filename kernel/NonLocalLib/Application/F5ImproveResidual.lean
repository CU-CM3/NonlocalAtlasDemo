module

public import NonLocalLib.Application.F5ImproveSize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, integrating the quadratic translation error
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

def heightWeight (e x : X) := marked (axisHeight e) (radial x (1/4))

def residual (e x : X) := heightWeight e x - heightWeight e 0 + probe e x

theorem height_weight (e x : X) : WeightFn (heightWeight e x) :=
  mark_r (plane_smooth₁ e 0) x (by norm_num)

theorem residual_weight (e x : X) : WeightFn (residual e x) :=
  ((height_weight _ _).sub (height_weight _ _)).add (probe_weight _ _)

theorem residual_eq (e x y : X) :
    residual e x y = axisHeight e y * (radial 0 (1/4) (y-x) - radial 0 (1/4) y +
      fderiv ℝ (radial 0 (1/4)) y x) := by
  have h : radial 0 (1/4) (y-x) = radial x (1/4) y := by simp [radial,rarg]
  rw [h,residual,Pi.add_apply,Pi.sub_apply,heightWeight,heightWeight,marked,marked,probe]
  ring

theorem residual_out (e : X) (hn : ‖x‖ ≤ 1/16) (hy : y ∉ closedBall (0:X) (3/8)) :
    residual e x y = 0 := by
  have h₁ : y ∉ closedBall (0:X) (1/4) := fun h =>
    hy (closedBall_subset_closedBall (by norm_num) h)
  have h₂ : y ∉ closedBall x (1/4) := by
    intro h
    apply hy
    have hh := dist_triangle y x 0
    rw [dist_zero_right,dist_zero_right] at hh
    rw [mem_closedBall,dist_zero_right]
    linarith [mem_closedBall.mp h]
  have hr : (0:ℝ) < 1/4 := by norm_num
  rw [residual,Pi.add_apply,Pi.sub_apply,probe_out e x hy,heightWeight,heightWeight,marked,marked,
    radial_out hr h₁,radial_out hr h₂,mul_zero,sub_zero,add_zero]

theorem Approx.residual_bound (m : Approx b Ω E) (he : MeasurableSet E)
    (h₀ : (0:X) ∈ frontier E) (hu : ‖e‖ = 1) (hb : UnitBand E e ε)
    (hL : 0 < L) (hs : UniformSlope (radial (0:X) (1/4)) L) (hn : ‖x‖ ≤ 1/16)
    (harea : m.ratioArea 0 (3/4) ≤ 2*flatCost e) :
    |m.area (residual e x)| ≤ 8*(ε*(L*‖x‖^2))*flatCost e := by
  have hε := hb.nn h₀
  refine m.small_weight he (flat_positive hu) harea (residual_weight _ _)
    (fun _ hy => residual_out _ hn hy) (by positivity) ?_
  intro y hy hz
  rw [residual_eq,abs_mul]
  exact mul_le_mul (hb.inner hy hz) (hs.remainder
    (radial_weight 0 (by norm_num : (0:ℝ)<1/4)).smooth x y) (abs_nonneg _) hε

#print axioms Approx.residual_bound

end NonLocalLib.Application.F5.ClassicalArea
