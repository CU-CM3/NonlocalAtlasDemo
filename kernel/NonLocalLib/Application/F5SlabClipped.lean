module

public import NonLocalLib.Application.F5SlabScreen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, the cost of clipping a radial weight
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

def clipped (x e : X) (r δ : ℝ) := marked (screen x e (δ*r)) (radial x r)

theorem clipped_smooth (x e : X) (δ : ℝ) (hr : 0 < r) : ContDiff ℝ 1 (clipped x e r δ) :=
  (mark_r (screen_smooth _ _ _) x hr).smooth

theorem clipped_compact (x e : X) (δ : ℝ) (hr : 0 < r) :
    HasCompactSupport (clipped x e r δ) :=
  (radial_compact x hr).mul_left

theorem clipped_upper (x e y : X) (r δ : ℝ) : clipped x e r δ y ≤ radial x r y :=
  mul_le_of_le_one_left (radial_nn _ _ _) (screen_range _ _ _ _).2

theorem clipped_range (x e y : X) (r δ : ℝ) : clipped x e r δ y ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (screen_range _ _ _ _).1 (radial_nn _ _ _),
    (clipped_upper _ _ _ _ _).trans (radial_le _ _ _)⟩

theorem clipped_out (e : X) (δ : ℝ) (hr : 0 < r) (hy : y ∉ closedBall x r) :
    clipped x e r δ y = 0 := by rw [clipped,marked,radial_out hr hy,mul_zero]

theorem clipped_deriv (x e y v : X) (δ : ℝ) (hr : 0 < r) :
    fderiv ℝ (clipped x e r δ) y v =
      screen x e (δ*r) y * fderiv ℝ (radial x r) y v +
        incline x e (δ*r) y * ⟪e,v⟫ * radial x r y := by
  rw [clipped,product_deriv (screen_smooth _ _ _) (radial_weight x hr).smooth,screen_deriv]

theorem clipped_norm (hu : ‖e‖ = 1) (x y : X) (hd : 0 < δ) (hr : 0 < r) :
    ‖fderiv ℝ (clipped x e r δ) y‖ ≤ screen x e (δ*r) y * ‖fderiv ℝ (radial x r) y‖ +
        incline x e (δ*r) y * radial x r y := by
  have hh := (screen_range x e y (δ*r)).1
  have hi := incline_nn x e y (mul_pos hd hr)
  have hw := radial_nn x y r
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  rw [clipped_deriv _ _ _ _ _ hr,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Real.norm_of_nonneg hh,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((fderiv ℝ (radial x r) y).le_opNorm v) hh
  rw [norm_mul,norm_mul,Real.norm_of_nonneg hi,Real.norm_of_nonneg hw,Real.norm_eq_abs]
  have h := abs_real_inner_le_norm e v
  rw [hu,one_mul] at h
  linarith [mul_le_mul_of_nonneg_left h (mul_nonneg hi hw)]

#print axioms clipped_norm

end NonLocalLib.Application.F5.ClassicalArea
