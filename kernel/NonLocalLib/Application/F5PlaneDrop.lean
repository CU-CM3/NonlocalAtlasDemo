module

public import NonLocalLib.Application.F5PlaneRootContacts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict improvement by moving either variable separately
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Planar
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {s α b r t R C A : ℝ} {x y z h v : H} {f g : H → ℝ}
    {L : ℝ}

theorem High.same (h : High f L x y) (hz : ‖z‖ < 1/2) :
    second f x z - second f y z ≤ 128*‖z‖^2 := by
  have hz' : ‖-z‖ < 1/2 := by simpa only [norm_neg] using hz
  have m := h.peak z z hz hz
  have n := h.peak (-z) (-z) hz' hz'
  simp only [excess,add_sub_add_right_eq_sub,norm_add_sq_real,inner_neg_right,norm_neg] at m n
  unfold second
  rw [sub_eq_add_neg x,sub_eq_add_neg y]
  linarith

theorem High.apart_shift (h : High f L x y) (hz : ‖z‖ < 1/2) :
    second f x z - second f y z ≤ 128*‖z‖^2 +
      2*L*(Real.sqrt ‖x-y+z‖ + Real.sqrt ‖x-y-z‖ - 2*Real.sqrt ‖x-y‖) := by
  have hz' : ‖-z‖ < 1/2 := by simpa only [norm_neg] using hz
  have h₀ : ‖(0:H)‖ < 1/2 := by simp
  have p := h.peak z 0 hz h₀
  have q := h.peak (-z) 0 hz' h₀
  have r := h.peak 0 z h₀ hz
  have w := h.peak 0 (-z) h₀ hz'
  simp only [excess,add_zero,show x+z-y=x-y+z by abel,show x+ -z-y=x-y-z by abel,
    show x-(y+z)=x-y-z by abel,show x-(y+ -z)=x-y+z by abel,
    norm_add_sq_real,inner_neg_right,norm_neg] at p q r w
  unfold second
  rw [sub_eq_add_neg x z,sub_eq_add_neg y z]
  linarith

theorem High.drop (h : High f L x y) (hL : 0 < L) (hz : ‖z-(x-y)‖ < ‖x-y‖/16)
    (hl : ‖z‖ < 1/2) :
    second f x z - second f y z + L*‖x-y‖/2 ≤ 128*‖z‖^2 := by
  have hr : ‖x-y‖ ≤ Real.sqrt ‖x-y‖ := by
    nlinarith [Real.sq_sqrt h.apart.le,Real.sqrt_nonneg ‖x-y‖,h.close,h.apart]
  linarith [h.apart_shift hl,mul_le_mul_of_nonneg_left (near_drop hz) hL.le,
    mul_le_mul_of_nonneg_left hr hL.le]

omit [InnerProductSpace ℝ H] in
theorem High.zone (h : High f L x y) (hz : ‖z-(x-y)‖ < ‖x-y‖/16) :
    ‖x-y‖/2 < ‖z‖ ∧ ‖z‖ ≤ 2*‖x-y‖ ∧ ‖z‖ < 1/2 := by
  have p := norm_sub_norm_le z (x-y)
  have q := norm_sub_norm_le (x-y) z
  rw [norm_sub_rev (x-y) z] at q
  have := h.apart
  exact ⟨by linarith,by linarith,by linarith [h.close]⟩

end NonLocalLib.Application.F5.Planar
