module

public import NonLocalLib.Application.E6ContinueWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Uniform bound on the loss of mass seen through the window

For a localized nonnegative datum the window observes all initial mass.
At every later time the derivative of the observable is bounded using
the uniform estimate for the fractional image and L¹ contraction.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Linear

open E6StepRows E6StepIteration E6TimePairing Module Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {σ c t s h R K δ : ℝ}
    {J : Resolver μ} {T : Flow (bounded μ)}

open E6Conservation E12Energy
open scoped ContDiff

variable {z : E} {ψ : E → ℝ} {f : bounded μ}

omit [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem Window.bound_test (hw : Window μ σ c K R z ψ) : Bounded ψ 1 :=
  ⟨hw.smooth.continuous.measurable,
    fun x => (abs_of_nonneg (hw.range x).1).trans_le (hw.range x).2⟩

theorem Window.observe (hw : Window μ σ c K R z ψ) (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c)
    (hK : 0 < K) (hR : 0 < R) (hT : BoundedFlow (jumps μ σ c) 1 J T) (ht : 0 < t)
    (hf : Localized R z f) :
    ‖f.val‖ - lin μ ψ (S T t f.val) ≤ R^(-σ)*K*‖f.val‖*t := by
  let b := E6Conservation.image μ (exponent E σ) c ψ
  let M := R^(-σ)*K
  have hM : 0 ≤ M := by unfold M; positivity
  have hg : Integrable (gain 2 (exponent E σ)) μ :=
    gain_int μ (lt_add_of_pos_right _ hσ.1) (add_lt_add_right hσ.2 _)
  have hb : Integrable b μ :=
    (image_control (hw.smooth.of_le (by norm_num)) hw.compact hw.bound_test.bound hg c).1
  have hp : Profile μ b (M+∫ x, |b x| ∂μ) := by
    have h₀ : 0 ≤ ∫ x, |b x| ∂μ := integral_nonneg fun _ => abs_nonneg _
    exact ⟨add_nonneg hM h₀,hb,
      fun x => (hw.flux x).trans (le_add_of_nonneg_right h₀),le_add_of_nonneg_left hM⟩
  let U := E6BoundedTest.lift (fun r => (T.run r f).val)
  let F := fun s => lin μ ψ (U s)
  have hu : Continuous U := (hT.time f).comp continuous_real_toNNReal
  have hF : Continuous F := lin_continuous hu (fun _ => hw.bound_test)
    (fun _ => continuous_const)
  have he (s : ℝ) : U s = S T s f.val := (T.agree _ _).symm
  have h₀ : F 0 = ‖f.val‖ := by
    have hz : U 0 = f.val := by
      unfold U E6BoundedTest.lift
      simp only [Real.toNNReal_zero,T.start]
    unfold F
    rw [hz,lin,L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [hf] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg hx.1]
    by_cases h : f.val x = 0
    · rw [h,zero_mul]
    rw [hw.inside x (hx.2 h),mul_one]
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt F (-E6Mild.dual μ 1 b (U s)) s :=
    E6EulerWhole.fixed hσ hc zero_lt_one le_rfl hT f hs hw.smooth hw.compact hw.bound_test hp
  obtain ⟨r,hr,hr'⟩ := exists_deriv_eq_slope F ht hF.continuousOn
    (fun s hs => (hd s hs.1).differentiableAt.differentiableWithinAt)
  have h₁ : |lin μ b (U r)| ≤ M*‖f.val‖ := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (norm_le hT hr.1 f.val) hM)
    rw [← he r,lin,← Real.norm_eq_abs,L1.norm_eq_integral_norm,← integral_const_mul]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono
    · exact ((L1.integrable_coeFn (U r)).mul_bdd hb.aestronglyMeasurable
        (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hw.flux x))).norm
    · exact (L1.integrable_coeFn (U r)).norm.const_mul _
    intro x
    simp only [norm_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).trans_le (hw.flux x)) (norm_nonneg _)
  rw [(hd r hr.1).deriv,order_one,h₀,sub_zero,eq_div_iff ht.ne'] at hr'
  rw [← he t]
  change ‖f.val‖ - F t ≤ M*‖f.val‖*t
  linarith only [hr',mul_le_mul_of_nonneg_right ((le_abs_self _).trans h₁) ht.le]

#print axioms Window.observe

end Linear

end NonLocalLib.Application.E6Continue
