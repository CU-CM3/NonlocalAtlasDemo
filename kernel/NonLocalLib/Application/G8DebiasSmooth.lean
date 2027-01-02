module

public import NonLocalLib.Application.G7ConsistencyEvent
public import NonLocalLib.Application.G8DebiasWeightJet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · A third derivative estimate without extending the local test
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.Debias

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {x : Vec d} {v φ f γ : Vec d → ℝ} {h δ K : ℝ}
    {A L R T J U F D₁ : ℝ}

structure Smooth (φ : Vec d → ℝ) (x : Vec d) (h T J U : ℝ) : Prop where
  bounds : 0 ≤ T ∧ 0 ≤ J ∧ 0 ≤ U
  smooth : ContDiffOn ℝ 3 φ (ball x (2*h))
  first : ∀ y ∈ ball x (2*h), 2*‖D φ y‖ ≤ T
  second : ∀ y ∈ ball x (2*h), 2*‖H φ y‖ ≤ J
  third : ∀ y ∈ ball x (2*h), ∀ z : Vec d, ‖z‖ < 2 → ‖fderiv ℝ (directional φ z) y‖ ≤ U

theorem osc (hh : 0 < h) (hv : Smooth φ x h T J U)
    {y : Vec d} (hy : dist y x < 2*h) : |φ y-φ x| ≤ T*h := by
  have hd (z : Vec d) (hz : z ∈ ball x (2*h)) : DifferentiableAt ℝ φ z :=
    (hv.smooth.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
  have hf (z : Vec d) (hz : z ∈ ball x (2*h)) : ‖fderiv ℝ φ z‖ ≤ T/2 := by
    change ‖D φ z‖ ≤ _
    linarith [hv.first _ hz]
  have he := (convex_ball x (2*h)).norm_image_sub_le_of_norm_fderiv_le hd hf
    (mem_ball_self (by positivity)) (mem_ball.mpr hy)
  rw [dist_eq_norm] at hy
  rw [← Real.norm_eq_abs]
  exact he.trans (by nlinarith [hv.bounds.1])

theorem hessian_change (hh : 0 < h) (hv : Smooth φ x h T J U)
    {y : Vec d} (hy : y ∈ ball x (2*h)) :
    ∀ w : Vec d, ‖w‖ < 2 → |H φ y w w-H φ x w w| ≤ 2*(U*h) := by
  intro w hw
  have hd (z : Vec d) (hz : z ∈ ball x (2*h)) : DifferentiableAt ℝ (directional φ w) z := by
    have hf := hv.smooth.contDiffAt (isOpen_ball.mem_nhds hz)
    have he : ContDiffAt ℝ 2 (D φ) z := hf.fderiv_right (by norm_num)
    have ht : ContDiffAt ℝ 1 (H φ) z := he.fderiv_right (by norm_num)
    exact ((ht.differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const w)).clm_apply (differentiableAt_const w)
  have hf (z : Vec d) (hz : z ∈ ball x (2*h)) : ‖fderiv ℝ (directional φ w) z‖ ≤ U :=
    hv.third _ hz w hw
  have he := (convex_ball x (2*h)).norm_image_sub_le_of_norm_fderiv_le hd hf
    (mem_ball_self (by positivity)) hy
  rw [mem_ball,dist_eq_norm] at hy
  rw [Real.norm_eq_abs] at he
  unfold directional at he
  nlinarith [hv.bounds.2.2]

theorem test (hh : 0 < h) (hv : Smooth φ x h T J U) :
    Test x h φ (gradAt φ x) (hessAt φ x) T J U := by
  have hs : ContDiffOn ℝ 2 φ (ball x (2*h)) := hv.smooth.of_le (by norm_num)
  have hx : x ∈ ball x (2*h) := mem_ball_self (by positivity)
  refine ⟨hv.bounds,basis_bound (by linarith [hv.first _ hx,norm_nonneg (D φ x)]),
    hess_bound (by linarith [hv.second _ hx,norm_nonneg (H φ x)]),fun _ => osc hh hv,
    fun _ => second_order hh hs hv.second,?_⟩
  intro y hy
  obtain ⟨hz,he⟩ := displace hh hy
  obtain ⟨t,ht,ha⟩ := taylor hh hs hz
  have hb := hessian_change hh hv (segment hh hz (Ioo_subset_Icc_self ht)) _ hz
  let z := delta h x y
  change |H φ (x+t • z) z z - H φ x z z| ≤ 2*(U*h) at hb
  unfold z at hb
  rw [he] at ha
  rw [ha,lin_grad,quad_hess,add_sub_cancel_left]
  obtain ⟨ha',hb'⟩ := abs_le.mp hb
  have hc := sq_nonneg h
  exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_left ha' hc],
    by linarith [mul_le_mul_of_nonneg_left hb' hc]⟩

end NonLocalLib.Application.G8.Debias
