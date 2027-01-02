module

public import NonLocalLib.Application.A7BallFive
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · Four radial moments and local integrability at the origin
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Threshold

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Application.A7.Fifth
open RadialMoment Jump.Square
open Real Module

theorem radial_moment (f : ℝ → ℝ) (m : ℕ)
    (hf : ∀ r : ℝ, 0 < r → r^4*f r = r^m) :
    (∫ x, f ‖x‖ ∂μ) = 5*V / ((m:ℝ)+1) := by
  let g := fun t : ℝ => if t < 1 then f t else 0
  have h : Ω.indicator (fun z : Space => f ‖z‖) = fun z => g ‖z‖ := by
    ext z
    simp [Ω,Set.indicator,g]
  rw [← integral_indicator opened.measurableSet,h,integral_fun_norm_addHaar volume g]
  have he : (∫ r in Ioi (0:ℝ), r^4*g r) = ((m:ℝ)+1)⁻¹ := by
    rw [← Slicing.unit_pow,← Ioi_inter_Iio,← setIntegral_indicator measurableSet_Iio]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    by_cases h : r < 1
    · rw [indicator_of_mem (show r ∈ Iio (1:ℝ) from h)]
      simpa [g,h] using hf r hr
    simp [g,Set.indicator,h]
  have hd : finrank ℝ Space = 5 := by simp [Space]
  rw [hd]
  simp only [smul_eq_mul,nsmul_eq_mul,show 5-1 = (4:ℕ) by rfl,he]
  rw [show volume.real (ball (0:Space) 1) = V from vol_eq]
  push_cast
  ring

theorem int_q : (∫ x, q x ∂μ) = 5*V/7 := by
  have hm := radial_moment (fun r => r^2) 6 (fun _ _ => by ring)
  norm_num [q] at hm ⊢
  exact hm

theorem int_q2 : (∫ x, (q x)^2 ∂μ) = 5*V/9 := by
  have hm := radial_moment (fun r => (r^2)^2) 8 (fun _ _ => by ring)
  norm_num [q] at hm ⊢
  exact hm

theorem int_inv : (∫ x, 1/q x ∂μ) = 5*V/3 := by
  have hm := radial_moment (fun r => 1/r^2) 2 (fun r hr => by field_simp)
  norm_num [q] at hm ⊢
  exact hm

theorem int_inv2 : (∫ x, 1/(q x)^2 ∂μ) = 5*V := by
  have hm := radial_moment (fun r => 1/(r^2)^2) 0 (fun r hr => by field_simp)
  norm_num [q] at hm ⊢
  exact hm

theorem inv_int : Integrable (fun x => 1/q x) μ :=
  Integrable.of_integral_ne_zero (by rw [int_inv]; have := vol_pos; positivity)

theorem inv2_int : Integrable (fun x => 1/(q x)^2) μ :=
  Integrable.of_integral_ne_zero (by rw [int_inv2]; have := vol_pos; positivity)

end NonLocalLib.Application.A7.Threshold
