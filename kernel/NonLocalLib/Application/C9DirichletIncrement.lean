module

public import NonLocalLib.Application.C9DirichletShift
public import NonLocalLib.Application.C9DirichletParseval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Translation error controlled by the actual gradient
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n


theorem phase_control (hs : 0 < s) (hl : s ≤ 1) (z ξ : X) :
    ‖twist z ξ - 1‖ ≤ (2+‖z‖)*order s ξ := by
  by_cases h : 2*π*‖ξ‖ ≤ 1
  · have ha : 2*π*‖ξ‖ ≤ order s ξ := by
      have hr : 0 ≤ 2*π*‖ξ‖ := by positivity
      unfold order
      rcases hr.eq_or_lt with he|he
      · rw [← he,zero_rpow hs.ne']
      simpa using Real.rpow_le_rpow_of_exponent_ge he h hl
    unfold twist
    rw [Real.fourierChar_apply,mul_comm _ Complex.I]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
    calc
      _ ≤ 2*π*(‖z‖*‖ξ‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z ξ) (by positivity)
      _ = ‖z‖*(2*π*‖ξ‖) := by ring
      _ ≤ _ := mul_le_mul (by linarith) ha (by positivity) (by positivity)
  have hu : 1 ≤ order s ξ := one_le_rpow (not_le.mp h).le hs.le
  refine (norm_sub_le _ _).trans ?_
  rw [twist,Circle.norm_coe,norm_one]
  exact (show 1+1 ≤ 2+‖z‖ by linarith [norm_nonneg z]).trans
    (le_mul_of_one_le_right (by positivity) hu)

theorem integrable_sq {V : Type*} [NormedAddCommGroup V]
    (u : Lp V 2 (volume : Measure X)) : Integrable (fun x => ‖u x‖^2) :=
  (Lp.memLp _).integrable_norm_pow (by norm_num)

theorem increment (hs : 0 < s) (hl : s ≤ 1) {u : Field n} {V : VectorField n}
    (hg : Gradient s u V) (z : X) :
    ‖shift z (embed n u)-embed n u‖^2 ≤ (2+‖z‖)^2 * ‖V‖^2 := by
  obtain ⟨hi,he⟩ := energy hs hg
  let U := embed n u
  let W := shift z U-U
  have hw : ‖W‖^2 = ∫ ξ, ‖wave n W ξ‖^2 := by
    rw [← sq_real]
    exact congrArg (·^2) ((Lp.fourierTransformₗᵢ X ℂ).norm_map W).symm
  change ‖W‖^2 ≤ _
  rw [hw,he,← integral_const_mul]
  apply integral_mono_ae (integrable_sq (wave n W)) (hi.const_mul _)
  filter_upwards [shift_wave z U,Lp.coeFn_sub (wave n (shift z U)) (wave n U)] with ξ h1 h2
  change ‖wave n (shift z U-U) ξ‖^2 ≤ _ * (order s ξ ^ 2 * ‖wave n U ξ‖^2)
  rw [map_sub,h2,Pi.sub_apply,h1,← sub_one_mul,norm_mul,← mul_assoc]
  simp only [mul_pow]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (norm_nonneg _) (phase_control hs hl z ξ) 2).trans_eq
      (mul_pow _ _ _)) (sq_nonneg _)

end NonLocalLib.Application.C9.Dirichlet
