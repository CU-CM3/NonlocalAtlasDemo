module

public import NonLocalLib.Application.G8ContinueZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rescaling on concentric balls with a truncated power weight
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


def mass (μ : Measure E) (R a r : ℝ) (u : E → ℝ) :=
  ∫ x in ball (0:E) R, shell a r x * u x^2 ∂μ

omit [Nontrivial E] in
theorem scale_up {f : E → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (hs : 0 < s) (hst : s ≤ 1) :
    (∫ x in ball (0:E) R, f (s • x) ∂μ) ≤
      (s ^ finrank ℝ E)⁻¹ * ∫ y in ball (0:E) R, f y ∂μ := by
  have hm : MapsTo (fun x => s • x + (0:E)) (ball (0:E) R) (ball (0:E) R) := by
    intro x hx
    simp only [mem_ball, dist_zero_right,add_zero,norm_smul,Real.norm_eq_abs,
      abs_of_pos hs] at *
    exact (mul_le_of_le_one_left (norm_nonneg _) hst).trans_lt hx
  simpa only [add_zero] using
    (affine_upper hs measurableSet_ball hm (integrable (μ := μ) hf)
      (fun x _ => hn x) measurableSet_ball)

omit [Nontrivial E] in
theorem rescale_mass {f : E → ℝ} (hf : Continuous f) (hs : 0 < s) (hst : s ≤ 1)
    (hr : 0 < r) :
    (∫ x in ball (0:E) R, shell a r x * f (s • x)^2 ∂μ) ≤
      s ^ (a - finrank ℝ E) * mass μ R a (s*r) f := by
  have hi := scale_up (μ := μ) (R := R)
    ((shell_cont a (mul_pos hs hr)).mul (hf.pow 2))
    (fun x => mul_nonneg (shell_pos x _ (mul_pos hs hr)).le (sq_nonneg _)) hs hst
  calc
    _ = ∫ x in ball (0:E) R, s ^ a * (shell a (s*r) (s • x) * f (s • x)^2) ∂μ := by
      apply setIntegral_congr_fun measurableSet_ball
      intro x _
      simp only [shell_scale x a r hr hs,mul_assoc]
    _ ≤ _ := by
      rw [integral_const_mul,rpow_sub hs,rpow_natCast, div_eq_mul_inv, mul_assoc]
      exact mul_le_mul_of_nonneg_left hi (rpow_nonneg hs.le a)

omit [Nontrivial E] in
theorem rescale_grad {f : E → ℝ} (hf : ContDiff ℝ 1 f) (ha : 0 ≤ a)
    (hs : 0 < s) (hr : 0 < r) {t : ℝ} (ht : t ∈ Ioc 0 (1-s)) :
    (∫ x in ball (0:E) R, shell a r x * ‖fderiv ℝ f (path x 0 t)‖^2 ∂μ) ≤
      (s ^ finrank ℝ E)⁻¹ * energy μ (ball 0 R) (shell a r) (fderiv ℝ f) := by
  have ht₁ : s ≤ 1-t := by linarith [ht.2]
  have ht₂ : 1-t ≤ 1 := by linarith [ht.1]
  have hp := hs.trans_le ht₁
  let F := fun x : E => shell a r x * ‖fderiv ℝ f x‖^2
  have hi : Continuous F :=
    (shell_cont a hr).mul (((hf.continuous_fderiv one_ne_zero).norm).pow 2)
  have hn : ∀ x, 0 ≤ F x := fun x => mul_nonneg (shell_pos x _ hr).le (sq_nonneg _)
  have hd := hf.continuous_fderiv one_ne_zero
  have hg := shell_cont (E := E) a hr
  have hcomp : Continuous (fun x : E => shell a r x * ‖fderiv ℝ f (path x 0 t)‖^2) := by
    unfold path
    fun_prop
  apply LE.le.trans _ ((scale_up (μ := μ) (R := R) hi hn hp ht₂).trans
    (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity)
      (pow_le_pow_left₀ hs.le ht₁ _)) (integral_nonneg hn)))
  apply integral_mono (integrable hcomp) (integrable (hi.comp (continuous_const.smul continuous_id)))
  intro x
  simp only [F, Function.comp_apply,path,smul_zero,add_zero]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply inv_anti₀ (rpow_pos_of_pos (lt_of_lt_of_le hr (le_max_left _ _)) _)
  apply rpow_le_rpow (le_trans hr.le (le_max_left _ _)) _ ha
  change max r ‖(1-t) • x‖ ≤ max r ‖x‖
  rw [norm_smul, Real.norm_eq_abs,abs_of_pos hp]
  exact max_le_max le_rfl (mul_le_of_le_one_left (norm_nonneg _) ht₂)

omit [Nontrivial E] in
theorem change_scale {f : E → ℝ} (hf : ContDiff ℝ 1 f) (ha : 0 ≤ a)
    (hs : 0 < s) (hst : s < 1) (hr : 0 < r) :
    (∫ x in ball (0:E) R, shell (a+2) r x * (f x - f (s • x))^2 ∂μ) ≤
      (s ^ finrank ℝ E)⁻¹ * energy μ (ball 0 R) (shell a r) (fderiv ℝ f) := by
  let F := fun x : E => fun t : ℝ => shell a r x * ‖fderiv ℝ f (path x 0 t)‖^2
  have hd := hf.continuous_fderiv one_ne_zero
  have hg := shell_cont (E := E) a hr
  have hh := shell_cont (E := E) (a+2) hr
  have hc := hf.continuous
  have hi := on_strip (F := F) (μ := μ) (z := 0) (r := R) (a := 0) (b := 1-s)
    (by unfold F Function.uncurry path; fun_prop)
  have hj := integrate_bound (F := fun t => ∫ x in ball (0:E) R, F x t ∂μ)
    measurableSet_Ioc hi.integral_prod_right (fun _ ht => rescale_grad hf ha hs hr ht)
  rw [←integral_integral_swap hi,Real.volume_real_Ioc_of_le (by linarith),sub_zero] at hj
  have hp : 0 ≤ energy μ (ball (0:E) R) (shell a r) (fderiv ℝ f) := integral_nonneg
    (fun x => mul_nonneg (shell_pos x _ hr).le (sq_nonneg _))
  apply LE.le.trans _ (hj.trans (mul_le_of_le_one_left (by positivity) (by linarith)))
  have hu : Continuous (fun x : E => shell (a+2) r x * (f x - f (s • x))^2) := by fun_prop
  apply integral_mono (integrable hu) hi.integral_prod_left
  intro x
  have he := segment hf x 0 (show 0 ≤ 1 - s by linarith)
  rw [show path x 0 (1-s) = s • x by simp [path],
    show path x 0 0 = x by simp [path],sub_zero,zero_sub,norm_neg,sub_sq_comm] at he
  change shell (a+2) r x * (f x - f (s • x))^2 ≤ ∫ t in Ioc (0:ℝ) (1-s), F x t
  apply (mul_le_mul_of_nonneg_left he (shell_pos x _ hr).le).trans
  unfold F
  rw [integral_const_mul, ←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => sq_nonneg _)
  have hq : 0 < max r ‖x‖ := by positivity
  have hn : (1-s)*‖x‖^2 ≤ (max r ‖x‖)^2 :=
    (mul_le_of_le_one_left (sq_nonneg _) (by linarith)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _)
  apply (mul_le_mul_of_nonneg_left hn (shell_pos x (a+2) hr).le).trans_eq
  unfold shell
  rw [rpow_add hq,rpow_two]
  field_simp

end NonLocalLib.Application.G8.Balls
