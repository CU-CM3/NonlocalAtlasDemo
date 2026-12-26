module

public import NonLocalLib.Application.F4ContinueEnvelope
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, uniform quadratic remainder of a local C² test

Definition 2.1 is recovered from a uniform bound near the touching
point. The same constant works at the moving doubled-variable maxima.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Viscosity
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ} {u v w W k : Space n → ℝ} {K : Set (Space n → ℝ)} {a x : Space n}
  {r δ C : ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))

theorem taylor_disk (h : ContDiffAt ℝ 2 u x) :
    ∃ C > (0:ℝ), ∃ r > (0:ℝ), ∀ y, dist y x < r → ∀ z, ‖z‖ < r →
      |u (y+z)-u y-fderiv ℝ u y z| ≤ C*‖z‖^2 := by
  have h' : ContDiffAt ℝ 1 (fderiv ℝ u) x := h.fderiv_right (by norm_num)
  obtain ⟨L,S,hS,hL⟩ := h'.exists_lipschitzOnWith
  obtain ⟨R,hR,hr⟩ := Metric.eventually_nhds_iff.mp
    ((show ∀ᶠ a in 𝓝 x, a ∈ S from hS).and (h.eventually (by simp)))
  refine ⟨(L:ℝ)+1,by positivity,R/2,by positivity,fun y hy z hz => ?_⟩
  have hh (w : X) (hw : w ∈ closedBall y ‖z‖) : w ∈ S ∧ ContDiffAt ℝ 2 u w :=
    hr (by rw [mem_closedBall] at hw; linarith [dist_triangle w y x])
  have hy' := mem_closedBall_self (x:=y) (norm_nonneg z)
  have hzy : y+z ∈ closedBall y ‖z‖ := by simp
  have hder (w : X) (hw : w ∈ closedBall y ‖z‖) :
      ‖fderiv ℝ u w - fderiv ℝ u y‖ ≤ ((L:ℝ)+1)*‖z‖ := by
    rw [← dist_eq_norm]
    exact (hL.dist_le_mul _ (hh _ hw).1 _ (hh _ hy').1).trans
      (mul_le_mul (le_add_of_nonneg_right zero_le_one) (mem_closedBall.mp hw)
        dist_nonneg (by positivity))
  have h₁ := (convex_closedBall y ‖z‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun w hw => (hh w hw).2.differentiableAt (by norm_num)) hder hy' hzy
  simpa [Real.norm_eq_abs,sq,mul_assoc] using h₁

theorem quad_of_smooth (h : ContDiffAt ℝ 2 u x) : QuadAt u x := by
  obtain ⟨C,hC,r,hr,h⟩ := taylor_disk h
  exact ⟨_,C,hC,Eventually.mono (ball_mem_nhds (0:X) hr) fun z hz =>
    h x (by simpa) z (mem_ball_zero_iff.mp hz)⟩

theorem uniform_jump (h : ContDiffAt ℝ 2 u x) :
    ∃ C > (0:ℝ), ∃ r > (0:ℝ), ∀ y, dist y x < r → ∀ z, ‖z‖ < r →
      |jump u y z| ≤ C*‖z‖^2 := by
  obtain ⟨D,hD,r,hr,hh⟩ := taylor_disk h
  refine ⟨2*D,by positivity,r,hr,fun y hy z hz => ?_⟩
  have hp := abs_le.mp (hh y hy z hz)
  have hm := hh y hy (-z) (by simpa)
  rw [map_neg,norm_neg] at hm
  have hm' := abs_le.mp hm
  unfold jump
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def difference (u : X → ℝ) (a : X) := fun z => u (a+z)

theorem shifted_smooth (h : ContDiffAt ℝ 2 u a) :
    ContDiffAt ℝ 2 (difference u a) (0:X) :=
  (show ContDiffAt ℝ 2 u (a+0) by simpa).comp _ (contDiffAt_const.add contDiffAt_id)

theorem shifted_jump (u : X → ℝ) (a z : X) : jump (difference u a) 0 z = jump u a z := by
  simp [difference,jump]

theorem jump_sub (u v : X → ℝ) (x z : X) :
    jump (u-v) x z = jump u x z - jump v x z := by
  simp only [jump,Pi.sub_apply]
  ring

#print axioms uniform_jump

end NonLocalLib.Application.F4.Viscosity
