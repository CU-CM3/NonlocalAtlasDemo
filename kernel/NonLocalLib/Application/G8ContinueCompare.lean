module

public import NonLocalLib.Application.G8ContinueScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Estimates stable under ordinary H¹ convergence
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {z : E} {r : ℝ}
open Real NonLocalLib.Kernel.Campanato
variable [Nontrivial E] {Ω : Set E} {u v γ : E → ℝ} {G H : E → E →L[ℝ] ℝ}
  {s a L R : ℝ}


omit [Nontrivial E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem mul_square {X : Type*} [NormedAddCommGroup X] {f : E → X}
    (h : MemLp f 2 (μ.restrict Ω)) (ha : 0 ≤ a) (hr : 0 < r) :
    IntegrableOn (fun x => shell a r x * ‖f x‖^2) Ω μ := by
  refine (h.norm.integrable_sq.const_mul ((r^a)⁻¹)).mono'
    ((shell_cont a hr).aestronglyMeasurable.mul (h.norm.aestronglyMeasurable.pow _))
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (shell_pos _ _ hr).le (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (shell_le x ha hr) (sq_nonneg _)

omit [Nontrivial E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem shell_integrable (h : MemLp u 2 (μ.restrict Ω)) (ha : 0 ≤ a) (hr : 0 < r) :
    IntegrableOn (fun x => shell a r x * u x^2) Ω μ := by
  simpa only [Real.norm_eq_abs,sq_abs] using mul_square h ha hr

omit [Nontrivial E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem mass_compare (h : MemLp u 2 (μ.restrict (ball 0 R)))
    (k : MemLp v 2 (μ.restrict (ball 0 R))) (ha : 0 ≤ a) (hr : 0 < r) :
    mass μ R a r u ≤ 2 * mass μ R a r v + 2 * (r^a)⁻¹ *
      (∫ x in ball 0 R, (u x - v x)^2 ∂μ) := by
  have hi := shell_integrable k ha hr
  have hj : IntegrableOn (fun x => (u x - v x)^2) (ball (0:E) R) μ :=
    (h.sub k).integrable_sq
  unfold mass
  rw [← integral_const_mul,← integral_const_mul,← integral_add
    (hi.const_mul 2) (hj.const_mul _)]
  apply integral_mono (shell_integrable h ha hr) ((hi.const_mul 2).add (hj.const_mul _))
  intro x
  change shell a r x * u x^2 ≤ 2 * (shell a r x * v x^2) + 2 * (r^a)⁻¹ * (u x - v x)^2
  linarith [mul_nonneg (shell_pos x a hr).le (sq_nonneg (u x - 2*v x)),
    mul_le_mul_of_nonneg_right (shell_le x ha hr) (sq_nonneg (u x - v x))]

theorem grad_compare {f : E → E →L[ℝ] ℝ} (h : Weighted μ Ω (power a) u G)
    (k : MemLp f 2 (μ.restrict Ω)) (ha : 0 ≤ a) (hr : 0 < r) :
    energy μ Ω (shell a r) f ≤ 2 * energy μ Ω (power a) G + 2 * (r^a)⁻¹ *
      (∫ x in Ω, ‖G x - f x‖^2 ∂μ) := by
  have hi := h.integrable
  have hj : IntegrableOn (fun x => ‖G x - f x‖^2) Ω μ := (h.grad.sub k).norm.integrable_sq
  unfold energy
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    (hi.const_mul 2) (hj.const_mul _)]
  refine integral_mono_ae (mul_square k ha hr) ((hi.const_mul 2).add (hj.const_mul _)) ?_
  have hn : ∀ᵐ x ∂μ, x ≠ (0:E) := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_of_ae hn] with x hx
  have hle : shell a r x ≤ power a x :=
    inv_anti₀ (rpow_pos_of_pos (norm_pos_iff.mpr hx) _)
      (rpow_le_rpow (norm_nonneg _) (le_max_right _ _) ha)
  have htri : ‖f x‖ ≤ ‖G x‖ + ‖G x - f x‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le (G x) (G x - f x)
  have hs : ‖f x‖^2 ≤ 2*‖G x‖^2 + 2*‖G x-f x‖^2 := by
    linarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖G x‖ - ‖G x-f x‖)]
  linarith [mul_le_mul_of_nonneg_left hs (shell_pos x a hr).le,
    mul_le_mul_of_nonneg_right hle (sq_nonneg ‖G x‖),
    mul_le_mul_of_nonneg_right (shell_le x ha hr) (sq_nonneg ‖G x - f x‖)]

omit [Nontrivial E] in
theorem smooth_compare {f : E → ℝ} (hf : ContDiff ℝ 1 f) (ha : 0 ≤ a)
    (hs : 0 < s) (hst : s < 1) (hr : 0 < r) :
    mass μ R (a+2) r f ≤
      2 * ((s ^ finrank ℝ E)⁻¹ * energy μ (ball 0 R) (shell a r) (fderiv ℝ f)) +
      2 * (s ^ (a+2-finrank ℝ E) * mass μ R (a+2) (s*r) f) := by
  have hc := hf.continuous
  have hg := shell_cont (E := E) (a+2) hr
  have h₁ : Continuous (fun x : E => shell (a+2) r x * (f x - f (s • x))^2) := by fun_prop
  have h₂ : Continuous (fun x : E => shell (a+2) r x * f (s • x)^2) := by fun_prop
  apply LE.le.trans _ (add_le_add (mul_le_mul_of_nonneg_left
    (change_scale hf ha hs hst hr) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (rescale_mass hc hs hst.le hr) (by norm_num : (0:ℝ) ≤ 2)))
  rw [← integral_const_mul,← integral_const_mul, ← integral_add
    ((integrable h₁).const_mul 2) ((integrable h₂).const_mul 2)]
  apply integral_mono (integrable (hg.mul (hc.pow 2)))
    (((integrable h₁).const_mul 2).add ((integrable h₂).const_mul 2))
  intro x
  simp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply]
  linarith [mul_nonneg (shell_pos x (a+2) hr).le (sq_nonneg (f x - 2 * f (s • x)))]

end NonLocalLib.Application.G8.Balls
