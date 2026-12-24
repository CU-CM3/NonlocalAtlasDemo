module

public import NonLocalLib.Kernel.RadialExtension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Translation differences on the full order-one Sobolev chart -/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform Filter Topology Real
open scoped SchwartzMap RealInnerProductSpace

namespace NonLocalLib.Kernel.RadialDerivative

open L2Multiplier
open Fractional (phase)
open Increment (diff)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def inverseWeight (ξ : E) : ℂ := (weight ξ : ℂ)⁻¹

def stepSymbol (z ξ : E) : ℂ :=
  (phase ((2 * π) • ξ) (-z) - 1) / weight ξ

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem one_le_weight (ξ : E) : 1 ≤ weight ξ := by
  unfold weight
  conv_lhs => rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem inverseWeight_bound : Bound 1 (inverseWeight (E := E)) := by
  refine ⟨zero_le_one, by unfold inverseWeight weight; fun_prop, fun ξ => ?_⟩
  rw [inverseWeight, norm_inv, Complex.norm_real, Real.norm_of_nonneg (weight_pos ξ).le]
  exact inv_le_one_of_one_le₀ (one_le_weight ξ)

omit [FiniteDimensional ℝ E] in
theorem stepSymbol_bound (z : E) : Bound 2 (stepSymbol z) := by
  refine ⟨by norm_num, by unfold stepSymbol phase weight; fun_prop, fun ξ => ?_⟩
  rw [stepSymbol, norm_div, Complex.norm_real, Real.norm_of_nonneg (weight_pos ξ).le]
  apply (div_le_iff₀ (weight_pos ξ)).mpr
  refine (norm_sub_le _ _).trans ?_
  rw [Fractional.norm_phase, norm_one]
  linarith [one_le_weight ξ]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem stepSymbol_small (z ξ : E) : ‖stepSymbol z ξ‖ ≤ 2 * π * ‖z‖ := by
  rw [stepSymbol, norm_div, Complex.norm_real, Real.norm_of_nonneg (weight_pos ξ).le]
  apply (div_le_iff₀ (weight_pos ξ)).mpr
  rw [phase, inner_neg_right, neg_neg, mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (frequency_le ξ) (norm_nonneg z)).trans_eq ?_
  ring

/-- A physical L² representative of the H¹ input. -/
def physical : Data E →L[ℂ] Data E :=
  fourierInvCLM ℂ (Data E) ∘L op volume 1 inverseWeight

/-- Translation minus identity applied to an H¹ input. -/
def step (z : E) : Data E →L[ℂ] Data E :=
  fourierInvCLM ℂ (Data E) ∘L op volume 2 (stepSymbol z)

theorem physical_test (f : 𝓢(E, ℂ)) : ⇑(physical (testData 1 f)) =ᵐ[volume] f := by
  change ⇑(𝓕⁻ (op volume 1 inverseWeight (testData 1 f)) : Data E) =ᵐ[volume] f
  refine inverse_ae f.integrable ?_
  filter_upwards [inverseWeight_bound.apply_ae (testData 1 f), testData_ae 1 f] with ξ hm hf
  rw [hm, hf, inverseWeight, Real.rpow_one, inv_mul_cancel_left₀]
  exact Complex.ofReal_ne_zero.mpr (weight_pos ξ).ne'

theorem step_test (z : E) (f : 𝓢(E, ℂ)) :
    ⇑(step z (testData 1 f)) =ᵐ[volume] diff f z := by
  change ⇑(𝓕⁻ (op volume 2 (stepSymbol z) (testData 1 f)) : Data E) =ᵐ[volume] diff f z
  refine inverse_ae (Increment.integrable_diff f.integrable z) ?_
  filter_upwards [(stepSymbol_bound z).apply_ae (testData 1 f), testData_ae 1 f] with ξ hm hf
  rw [hm, hf, stepSymbol, Real.rpow_one, ← Fractional.transform_cycles,
    ← Fractional.transform_cycles, Fractional.transform_diff f.integrable]
  have hn := Complex.ofReal_ne_zero.mpr (weight_pos ξ).ne'
  field_simp

/-- The inverse weight really recovers the given tempered distribution. -/
theorem physical_realize (u : Data E) :
    (physical u : 𝓢'(E, ℂ)) = realize 1 u := by
  refine (testData_dense 1).induction_on
    (p := fun x => (physical x : 𝓢'(E, ℂ)) = realize 1 x) u ?_ ?_
  · exact isClosed_eq ((Lp.toTemperedDistributionCLM ℂ volume 2).continuous.comp physical.continuous)
      (realizeL 1).continuous
  · intro f
    have hf : physical (testData 1 f) = f.toLp 2 :=
      Lp.ext ((physical_test f).trans (f.coeFn_toLp two_ne_zero volume).symm)
    rw [hf, Lp.toTemperedDistribution_toLp_eq, realize_testData]

theorem step_ae (z : E) (u : Data E) :
    ⇑(step z u) =ᵐ[volume] diff (physical u) z := by
  let h := measurePreserving_add_right (volume : Measure E) z
  let shift : Data E →+ Data E := Lp.compMeasurePreserving _ h
  have hc : Continuous shift := (Lp.isometry_compMeasurePreserving h).continuous
  have heq : step z u = shift (physical u) - physical u := by
    refine (testData_dense 1).induction_on
      (p := fun x => step z x = shift (physical x) - physical x) u
      (isClosed_eq (step z).continuous ((hc.comp physical.continuous).sub physical.continuous)) ?_
    intro f
    apply Lp.ext
    filter_upwards [step_test z f, Lp.coeFn_sub (shift (physical (testData 1 f)))
      (physical (testData 1 f)), Lp.coeFn_compMeasurePreserving (physical (testData 1 f)) h,
      h.quasiMeasurePreserving.ae (physical_test f), physical_test f] with x ha hb hc hd he
    rw [ha, hb, Pi.sub_apply, he]
    change f (x + z) - f x = Lp.compMeasurePreserving _ h (physical (testData 1 f)) x - f x
    rw [hc, Function.comp_apply, hd]
  rw [heq]
  exact (Lp.coeFn_sub _ _).trans ((Lp.coeFn_compMeasurePreserving _ h).sub
    (EventuallyEq.rfl : ⇑(physical u) =ᵐ[volume] ⇑(physical u)))

theorem step_norm (z : E) (u : Data E) : ‖step z u‖ ≤ 2 * π * ‖z‖ * ‖u‖ := by
  rw [← Lp.norm_fourier_eq (step z u)]
  change ‖𝓕 (𝓕⁻ (op volume 2 (stepSymbol z) u))‖ ≤ _
  rw [fourier_fourierInv_eq]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(stepSymbol_bound z).apply_ae u] with ξ h
  rw [h, norm_mul]
  exact mul_le_mul_of_nonneg_right (stepSymbol_small z ξ) (norm_nonneg _)

theorem continuous_step (u : Data E) : Continuous (fun z => step z u) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have ht (ξ : E) : Tendsto (fun y => stepSymbol y ξ) (𝓝 z) (𝓝 (stepSymbol z ξ)) := by
    apply Continuous.continuousAt
    unfold stepSymbol phase
    fun_prop
  exact (fourierInvCLM ℂ (Data E)).continuous.continuousAt.tendsto.comp
    (strong (Eventually.of_forall stepSymbol_bound) (stepSymbol_bound z) ht u)

end NonLocalLib.Kernel.RadialDerivative
