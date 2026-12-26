module

public import NonLocalLib.Application.E6ContinueObserve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Splitting an increment into its local L² contribution and two tails

A smooth weight takes values in [0,1]. Each tail is bounded by the
difference between the total L¹ norm and the signed weighted integral.
The central integral is controlled by the Hilbert-space Schwarz inequality.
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

variable {z : E} {ψ : E → ℝ}

theorem schwarz {X : Type*} [MeasurableSpace X] {ν : Measure X} {f g : X → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable (fun x => (f x)^2) ν) (hj : Integrable (fun x => (g x)^2) ν) :
    (∫ x, f x*g x ∂ν)^2 ≤ (∫ x, (f x)^2 ∂ν)*(∫ x, (g x)^2 ∂ν) := by
  have h (f : X → ℝ) (hf : Measurable f) (hi : Integrable (fun x => (f x)^2) ν) :
      ∃ A : Lp ℝ 2 ν, A =ᵐ[ν] f ∧ ‖A‖^2 = ∫ x, (f x)^2 ∂ν := by
    have hp := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hi
    refine ⟨hp.toLp _,hp.coeFn_toLp,?_⟩
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hp.coeFn_toLp] with x hx
    rw [hx,Real.inner_apply,sq]
  obtain ⟨A,hA,ha⟩ := h f hf hi
  obtain ⟨B,hB,hb⟩ := h g hg hj
  have he : (∫ x, f x*g x ∂ν) = ⟪B,A⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hA,hB] with x ha hb
    rw [ha,hb,Real.inner_apply,mul_comm]
  rw [he,← ha,← hb,← mul_pow,← sq_abs,mul_comm ‖A‖]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

omit [Nontrivial E] in
theorem Window.volume (hw : Window μ σ c K R z ψ) (hR : 0 < R) :
    Integrable (fun x => (ψ x)^2) μ ∧
    (∫ x, (ψ x)^2 ∂μ) ≤ (2*R)^(finrank ℝ E)*μ.real (ball 0 1) := by
  let D := closedBall z (2*R)
  have hi : Integrable (D.indicator fun _ => (1:ℝ)) μ :=
    (integrableOn_const (isCompact_closedBall z _).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  have hb (x : E) : (ψ x)^2 ≤ D.indicator (fun _ => (1:ℝ)) x := by
    by_cases h : x ∈ D
    · rw [indicator_of_mem h]
      exact pow_le_one₀ (hw.range x).1 (hw.range x).2
    rw [indicator_of_notMem h,hw.outside x (le_of_not_ge h)]
    simp
  have hj : Integrable (fun x => (ψ x)^2) μ :=
    hi.mono' (hw.smooth.continuous.measurable.pow_const _).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact hb x)
  refine ⟨hj,(integral_mono hj hi hb).trans_eq ?_⟩
  unfold D
  rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,mul_one,
    Measure.addHaar_real_closedBall μ z (by positivity)]

omit [Nontrivial E] in
theorem Window.core (hw : Window μ σ c K R z ψ) (hR : 0 < R)
    (u v : Lp ℝ 1 μ) (hi : Integrable (fun x => (u x-v x)^2) μ) :
    (∫ x, |u x-v x| * ψ x ∂μ)^2 ≤
      (∫ x, (u x-v x)^2 ∂μ)*((2*R)^(finrank ℝ E)*μ.real (ball 0 1)) := by
  obtain ⟨hj,hb⟩ := hw.volume hR
  have hm : Measurable (fun x => |u x-v x|) :=
    continuous_abs.measurable.comp ((Lp.stronglyMeasurable u).measurable.sub
      (Lp.stronglyMeasurable v).measurable)
  have h := schwarz hm hw.smooth.continuous.measurable (by simpa only [sq_abs] using hi) hj
  simp only [sq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left hb (integral_nonneg fun _ => sq_nonneg _))

omit [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem Window.split (hw : Window μ σ c K R z ψ) (u v : Lp ℝ 1 μ) :
    ‖u-v‖ ≤ (∫ x, |u x-v x| * ψ x ∂μ) + (‖u‖ - lin μ ψ u) + (‖v‖ - lin μ ψ v) := by
  have hi : Integrable (fun x => |u x-v x| * ψ x) μ :=
    ((L1.integrable_coeFn u).sub (L1.integrable_coeFn v)).abs.mul_bdd
      hw.bound_test.measurable.aestronglyMeasurable
      (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hw.bound_test.bound x))
  have hu := (L1.integrable_coeFn u).norm.sub' (hw.bound_test.finite u)
  have hv := (L1.integrable_coeFn v).norm.sub' (hw.bound_test.finite v)
  have ha : Integrable (fun x => |u x-v x| * ψ x + (‖u x‖-u x*ψ x)) μ := hi.add hu
  rw [L1.norm_eq_integral_norm,L1.norm_eq_integral_norm,L1.norm_eq_integral_norm,
    lin,lin,← integral_sub (L1.integrable_coeFn _).norm (hw.bound_test.finite _),
    ← integral_sub (L1.integrable_coeFn _).norm (hw.bound_test.finite _),
    ← integral_add hi hu,← integral_add ha hv]
  apply integral_mono_ae (L1.integrable_coeFn _).norm (ha.add hv)
  filter_upwards [Lp.coeFn_sub u v] with x hx
  simp only [hx,Pi.add_apply,Pi.sub_apply,Real.norm_eq_abs]
  have h₁ := (hw.range x).1
  linarith only [mul_le_mul_of_nonneg_right (le_abs_self (u x)) h₁,
    mul_le_mul_of_nonneg_right (le_abs_self (v x)) h₁,
    mul_le_mul_of_nonneg_right (abs_sub (u x) (v x)) (sub_nonneg.mpr (hw.range x).2)]

#print axioms Window.core
#print axioms Window.split

end Linear

end NonLocalLib.Application.E6Continue
