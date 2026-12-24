module

public import NonLocalLib.Application.N9ProjectionScale
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# N9 · Low-frequency defects from normalized radial moments

Du and Tian, arXiv:1805.08261v2 (2019), pp. 10–16.
https://arxiv.org/pdf/1805.08261v2

All Taylor estimates are applied before radial and angular integration.
The same bounds cover dimensions two and three.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.N9.LocalLimit
open MeasureTheory Set Real Filter Topology NonLocalLib.Application.N9.FixedHorizon

variable {d : ℕ} {δ β ν η t a b : ℝ} {q g ω w : ℝ → ℝ}

lemma cosine_squeeze {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ t) :
    (1 - t^2 / 2) * (x^2 / 2) ≤ 1 - cos x ∧ 1 - cos x ≤ x^2 / 2 := by
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx ht 2) (sq_nonneg x)
  exact ⟨by nlinarith [cos_le_one_sub_sq_div_two_add_pow_four x,
    sq_nonneg (x ^ 2)], by linarith [one_sub_sq_div_two_le_cos (x := x)]⟩

lemma sine_squeeze {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ t) :
    (1 - t^2 / 2) * x ≤ sin x ∧ sin x ≤ x := by
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx ht 2) hx
  exact ⟨by linarith [sin_ge_sub_cube hx, pow_nonneg hx 3], sin_le hx⟩

lemma ray_squeeze (hq : Diffusion q 1) {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) (r : ℝ) :
    (1 - t^2/2) * (s^2 / 2 * (r^2 * q r)) ≤ ray q s r ∧
      ray q s r ≤ s^2 / 2 * (r^2 * q r) := by
  by_cases hr : r ∈ Ioc (0 : ℝ) 1
  · have hx := cosine_squeeze (mul_nonneg hs hr.1.le)
      ((mul_le_of_le_one_right hs hr.2).trans ht)
    unfold ray
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left hx.1 (hq.nonnegative r)],
      by linarith only [mul_le_mul_of_nonneg_left hx.2 (hq.nonnegative r)]⟩
  · simp [ray, hq.support _ hr]

lemma wave_squeeze (hg : Gradient (radial d w) β) {s : ℝ} (hs : 0 ≤ s)
    (ht : s ≤ t) (r : ℝ) :
    (1 - t^2/2) * (s * (r * radial d w r)) ≤ wave (radial d w) s r ∧
      wave (radial d w) s r ≤ s * (r * radial d w r) := by
  by_cases hr : r ∈ Ioo (0 : ℝ) 1
  · have hx := sine_squeeze (mul_nonneg hs hr.1.le)
      ((mul_le_of_le_one_right hs hr.2.le).trans ht)
    unfold wave
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left hx.1 (hg.nonnegative r)],
      by linarith only [mul_le_mul_of_nonneg_left hx.2 (hg.nonnegative r)]⟩
  · simp [wave, radial, hr]

lemma cosine_integral (hq : Diffusion q 1) {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    (1 - t^2/2) * (s^2 / 2 * (∫ r, r^2 * q r)) ≤ cosineDefect q s ∧
      cosineDefect q s ≤ s^2 / 2 * (∫ r, r^2 * q r) := by
  have h := hq.integrable.const_mul (s^2/2)
  have hi := ray_integrable hq s
  unfold cosineDefect
  simp_rw [← integral_const_mul]
  exact ⟨integral_mono (h.const_mul _) hi (fun r => (ray_squeeze hq hs ht r).1),
    integral_mono hi h (fun r => (ray_squeeze hq hs ht r).2)⟩

lemma sine_integral (hg : Gradient (radial d w) β) {s : ℝ}
    (hs : 0 ≤ s) (ht : s ≤ t) :
    (1 - t^2/2) * (s * (∫ r, r * radial d w r)) ≤ sineTransform (radial d w) s ∧
      sineTransform (radial d w) s ≤ s * (∫ r, r * radial d w r) := by
  have h := hg.moment.const_mul s
  have hi := wave_integrable hg s
  unfold sineTransform
  simp_rw [← integral_const_mul]
  exact ⟨integral_mono (h.const_mul _) hi (fun r => (wave_squeeze hg hs ht r).1),
    integral_mono hi h (fun r => (wave_squeeze hg hs ht r).2)⟩


lemma integrate_exact (d : ℕ) (C : ℝ) :
    integrateAngle d (fun φ => C * cos φ ^ 2) = C * (angular d * angularMoment d) := by
  unfold integrateAngle angularMoment
  have eq : (fun φ => weight d φ * (C * cos φ ^ 2)) =
      fun φ => C * (weight d φ * cos φ ^ 2) := by funext; ring
  rw [eq, integral_const_mul]
  ring

lemma enclose (d : ℕ) (C : ℝ) {F : ℝ → ℝ} (hF : Continuous F)
    (H : ∀ φ ∈ angles, (1 - t^2/2) * (C * cos φ ^ 2) ≤ F φ ∧ F φ ≤ C * cos φ ^ 2) :
    (1 - t^2/2) * (C * (angular d * angularMoment d)) ≤ integrateAngle d F ∧
      integrateAngle d F ≤ C * (angular d * angularMoment d) := by
  rw [← mul_assoc, ← integrate_exact, ← integrate_exact]
  refine ⟨integrateAngle_mono (by fun_prop) hF (fun φ hφ => ?_) d,
    integrateAngle_mono hF (by fun_prop) (fun φ hφ => (H _ hφ).2) d⟩
  rw [mul_assoc]
  exact (H _ hφ).1

lemma Data.diffusion_normalized (H : Data d ω w β) :
    (∫ r, r ^ 2 * radial d ω r) * (angular d * angularMoment d) = 2 := by
  apply mul_right_cancel₀ H.pos.ne'
  rw [mul_assoc, angular_area H.dimension, mul_comm]
  exact H.diffusion_mass

lemma Data.gradient_normalized (H : Data d ω w β) :
    (∫ r, r * radial d w r) * (angular d * angularMoment d) = 1 := by
  apply mul_right_cancel₀ H.pos.ne'
  rw [mul_assoc, angular_area H.dimension, mul_comm, one_mul]
  exact H.gradient_mass

lemma Data.diffusion_low (H : Data d ω w β) (ht : 0 ≤ t) :
    (1 - t^2/2) * t^2 ≤ unitDiff d (radial d ω) t ∧ unitDiff d (radial d ω) t ≤ t^2 := by
  let C := t^2 / 2 * (∫ r, r ^ 2 * radial d ω r)
  have e : C * (angular d * angularMoment d) = t^2 := by
    unfold C
    rw [mul_assoc, H.diffusion_normalized]
    ring
  unfold unitDiff
  have h := enclose (t := t) d C (cosineDefect_continuous H.diffusion t)
  rw [e] at h
  apply h
  intro φ hφ
  have hh := cosine_integral H.diffusion (mul_nonneg ht (angle_nonneg hφ).1)
    (mul_le_of_le_one_right ht (cos_le_one _))
  unfold C
  exact ⟨by linarith only [hh.1], by linarith only [hh.2]⟩

lemma Data.gradient_low (H : Data d ω w β) (ht : 0 ≤ t) :
    (1 - t^2/2) * t ≤ unitGrad d (radial d w) t ∧ unitGrad d (radial d w) t ≤ t := by
  let C := t * (∫ r, r * radial d w r)
  have e : C * (angular d * angularMoment d) = t := by
    unfold C
    rw [mul_assoc, H.gradient_normalized, mul_one]
  unfold unitGrad
  have h := enclose (t := t) d C (continuous_cos.mul (sineTransform_continuous H.gradient t))
  rw [e] at h
  apply h
  intro φ hφ
  have hp := (angle_nonneg hφ).1
  have hh := sine_integral H.gradient (mul_nonneg ht hp)
    (mul_le_of_le_one_right ht (cos_le_one _))
  simp only [C, Pi.mul_apply]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left hh.1 hp],
    by linarith only [mul_le_mul_of_nonneg_left hh.2 hp]⟩

#print axioms Data.diffusion_low
#print axioms Data.gradient_low

end NonLocalLib.Application.N9.LocalLimit
