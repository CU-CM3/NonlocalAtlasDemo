module

public import NonLocalLib.Application.G8InteriorDifferentiation
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cancellation of the differentiated kernels and freezing the source
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Interior
open MeasureTheory Filter Topology Set Metric
open Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z p q v w : E} {R r s t a b c d A B C M L K σ : ℝ} {i j k : ℕ}
variable {Ω U : Set E} {u F ψ : E → ℝ} {G : E → E →L[ℝ] ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : E → Y} {P : E → Y}
variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
local notation "dim" => finrank ℝ E
local notation "vol₁" => μ.real (ball (0:E) 1)
variable [Nontrivial E]

omit [Nontrivial E] in
theorem Kernel.cancels [CompleteSpace Y] (h : Kernel P) (μ : Measure E) [μ.IsAddHaarMeasure] :
    (∫ z, fderiv ℝ P z ∂μ) = 0 := by
  have hd := h.diff.smooth.continuous.integrable_of_hasCompactSupport (μ:=μ) h.diff.compact
  ext v
  rw [ContinuousLinearMap.integral_apply hd]
  have h₁ : Integrable (fun z => fderiv ℝ P z v) μ :=
    (ContinuousLinearMap.apply ℝ Y v).integrable_comp hd
  have h₂ := h.smooth.continuous.integrable_of_hasCompactSupport (μ:=μ) h.compact
  have h₃ := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (μ:=μ) (f:=fun _ : E => (1:ℝ)) (g:=P) (v:=v)
    (by simp) (by simpa using h₁) (by simpa using h₂)
    (fun _ _ => differentiableAt_const _) (fun z _ => h.smooth.differentiable (by simp) z)
  simpa using h₃

omit [Nontrivial E] in
theorem Kernel.freeze (h : Kernel P) (hf : Integrable F μ)
    (hr : 0 < r) (h₀ : a = 0 ∨ (∫ z, P z ∂μ) = 0) (x : E) :
    wave μ P F r x =
      (r^dim)⁻¹ • ∫ y in ball x r, (F y - a) • P (coord x r y) ∂μ := by
  have hh : (∫ y, a • P (coord x r y) ∂μ) = 0 := by
    rw [integral_smul,integral_scaled μ P hr]
    rcases h₀ with ha|hz <;> simp [*]
  have hs (y) (hy : y ∉ ball x r) : (F y - a) • P (coord x r y) = 0 := by
    rw [h.out hr hy,smul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  simp_rw [sub_smul]
  rw [integral_sub (wave_int hf h.smooth.continuous h.compact _ _)
    (show Integrable (fun y => a • P (coord x r y)) μ from (h.base_integrable μ x hr).smul a),hh,sub_zero]
  rfl

theorem Kernel.local_bound (h : Kernel P) (hf : Integrable F μ)
    (hr : 0 < r) (h₀ : a = 0 ∨ (∫ z, P z ∂μ) = 0)
    (hh : ∀ᵐ y ∂μ.restrict (ball x r), ‖F y - a‖ ≤ B) (hm : ∀ z, ‖P z‖ ≤ M) :
    ‖wave μ P F r x‖ ≤ vol₁ * (B*M) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hm 0)
  rw [h.freeze hf hr h₀,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀
    (by positivity : 0 < r^dim)]
  have hi : Integrable (fun _ : E => B*M) (μ.restrict (ball x r)) :=
    integrableOn_const measure_ball_lt_top.ne
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · filter_upwards [hh] with y hy
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (hm _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hy hM)
  rw [setIntegral_const,ball_size μ x hr,smul_eq_mul,mul_assoc]

omit [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E] in
theorem Kernel.global_bound (h : Kernel P) (hf : Integrable F μ)
    (hr : 0 < r) (hM : ∀ z, ‖P z‖ ≤ M) (x : E) :
    ‖wave μ P F r x‖ ≤ (r^dim)⁻¹ * (M * ∫ y, ‖F y‖ ∂μ) := by
  refine (wave_bound h hf hr x hM).trans ?_
  have h₀ := (norm_nonneg _).trans (hM 0)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hf.norm
    (Eventually.of_forall fun _ => norm_nonneg _)) h₀

end NonLocalLib.Application.G8.Interior
