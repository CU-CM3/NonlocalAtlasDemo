module

public import NonLocalLib.Application.H7FifthLaplace

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · A uniform slit-plane denominator estimate
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open Real Filter Topology Set MeasureTheory
open scoped NNReal ENNReal
variable {α τ t s r p : ℝ} {x y z : ℂ} {μ : Measure ℝ}

theorem fixed_separation (hx : x ∈ Complex.slitPlane) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, 0 ≤ s → c ≤ ‖x+(s:ℂ)‖ := by
  rcases Complex.mem_slitPlane_iff.mp hx with h|h
  · refine ⟨x.re,h,?_⟩
    intro s hs
    refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm (x+(s:ℂ))))
    simpa using hs
  · refine ⟨|x.im|,abs_pos.mpr h,?_⟩
    intro s _
    simpa using Complex.abs_im_le_norm (x+(s:ℂ))

theorem local_separation (hx : x ∈ Complex.slitPlane) :
    ∃ c : ℝ, 0 < c ∧ ∃ D ∈ 𝓝 x, ∀ y ∈ D, ∀ s : ℝ, 0 ≤ s →
      1+s ≤ c*‖y+(s:ℂ)‖ := by
  obtain ⟨p,hp,h⟩ := fixed_separation hx
  refine ⟨2*(1+‖1-x‖/p),by positivity,Metric.ball x (p/2),
    Metric.ball_mem_nhds _ (half_pos hp),?_⟩
  intro y hy s hs
  rw [Metric.mem_ball,dist_eq_norm,norm_sub_rev] at hy
  have he := norm_sub_norm_le (x+(s:ℂ)) (y+(s:ℂ))
  rw [add_sub_add_right_eq_sub] at he
  have hq : ‖x+(s:ℂ)‖ ≤ 2 * ‖y+(s:ℂ)‖ := by linarith [h s hs]
  have hm := mul_le_mul_of_nonneg_left (h s hs) (div_nonneg (norm_nonneg (1-x)) hp.le)
  rw [div_mul_cancel₀ _ hp.ne'] at hm
  have ht := norm_add_le (1-x) (x+(s:ℂ))
  rw [← add_assoc,sub_add_cancel,← Complex.ofReal_one,← Complex.ofReal_add,
    Complex.norm_of_nonneg (by linarith : 0 ≤ 1+s),Complex.ofReal_one] at ht
  calc
    _ ≤ (1+‖1-x‖/p)*‖x+(s:ℂ)‖ := by rw [add_mul,one_mul]; linarith
    _ ≤ (1+‖1-x‖/p)*(2*‖y+(s:ℂ)‖) := mul_le_mul_of_nonneg_left hq (by positivity)
    _ = _ := by ring

theorem denom_pos (hc : 0 < p) (hs : 0 < s) (h : 1+s ≤ p*‖x+(s:ℂ)‖) :
    0 < ‖x+(s:ℂ)‖ :=
  pos_of_mul_pos_right ((by linarith : 0 < 1+s).trans_le h) hc.le

#print axioms local_separation

end NonLocalLib.Application.H7.Fifth
