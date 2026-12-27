module

public import NonLocalLib.Application.E5ParabolicWindows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise response beyond the outer ball
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Parabolic
open MeasureTheory Filter Topology Set Metric
open Module Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open E6Continue.Linear E6StepMoment
open E6MildTests E6Conservation E12Energy E5Tests
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {x y z : E}
    {a b e j s t h k d c p m w l A B C D L M K H α β δ κ θ ε q r R : ℝ}
    {u v f g φ ψ : E → ℝ}
local notation "dim" => finrank ℝ E
local notation "α₁" => exponent E 1

omit [μ.IsAddHaarMeasure] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E] in
theorem outside_kernel (hw : Cutoff μ c K R z φ) (hr : 0 < R) (hx : x ∉ ball z R)
    (v : E) :
    |radial α₁ v * second φ x v| ≤
      spread E * exterior z R x * (φ (x+v) + φ (x-v)) := by
  have ho := cutoff_zero hw (show x ∉ ball z (R/2) from
    fun hy => hx (ball_subset_ball (by linarith : R/2 ≤ R) hy))
  have h₁ : ∀ y ∈ ball z (R/2), dist y x = ‖v‖ →
      radial α₁ v ≤ spread E * exterior z R x := by
    intro y hy he
    have := far_point hr hx hy
    rw [radial,← dist_eq_norm,he] at this
    exact this
  have ht (y) (he : dist y x = ‖v‖) :
      radial α₁ v * φ y ≤ spread E * exterior z R x * φ y := by
    by_cases hy : y ∈ ball z (R/2)
    · exact mul_le_mul_of_nonneg_right (h₁ y hy he) (hw.range y).1
    rw [cutoff_zero hw hy,mul_zero,mul_zero]
  have hn : second φ x v ≤ 0 := by
    rw [second,ho]
    linarith [(hw.range (x+v)).1,(hw.range (x-v)).1]
  rw [abs_mul,abs_of_nonneg (rad_nn _ _),abs_of_nonpos hn,second,ho]
  have ha := ht (x+v) (by rw [dist_eq_norm,add_sub_cancel_left])
  have hb := ht (x-v) (by rw [dist_eq_norm,sub_sub_cancel_left,norm_neg])
  linarith only [ha,hb]

theorem outside (hw : Cutoff μ c K R z φ) (hr : 0 < R) (hc : 0 < c) (hx : x ∉ ball z R) :
    response μ c φ x ≤ 0 ∧
    |response μ c φ x| ≤ (2*c*spread E * (R^dim*vol μ)) * exterior z R x := by
  have ho := cutoff_zero hw (show x ∉ ball z (R/2) from
    fun hy => hx (ball_subset_ball (by linarith : R/2 ≤ R) hy))
  unfold response E6Conservation.image
  constructor
  · apply mul_nonpos_of_nonneg_of_nonpos hc.le
    apply integral_nonpos
    intro v
    apply mul_nonpos_of_nonneg_of_nonpos (rad_nn _ _)
    rw [second,ho]
    linarith [(hw.range (x+v)).1,(hw.range (x-v)).1]
  have hi := cutoff_int hw
  have hM := ((hi.comp_add_left x).add (hi.comp_sub_left x)).const_mul
    (spread E * exterior z R x)
  rw [abs_mul,abs_of_pos hc,← Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left
    (norm_integral_le_of_norm_le hM (Eventually.of_forall (fun y => by
      rw [Real.norm_eq_abs]
      exact outside_kernel hw hr hx y))) hc.le).trans
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add (hi.comp_add_left x) (hi.comp_sub_left x),
    integral_add_left_eq_self,integral_sub_left_eq_self]
  have he := exterior_nn z R x
  have hs := spread_pos E
  linarith only [mul_le_mul_of_nonneg_left (cut_mass hw hr).2
    (by positivity : 0 ≤ 2*c*spread E*exterior z R x)]

end NonLocalLib.Application.E5Parabolic
