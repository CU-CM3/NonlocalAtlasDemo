module

public import NonLocalLib.Kernel.L2Multiplier
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Scalar representatives of Bochner integrals with L² values

A jointly measurable formula representing each L² row suffices.
The product of this formula with any fixed L² test is integrable on
the product space. Compactly supported tests recover equality almost
everywhere, even on an infinite measure space.
-/

@[expose] public section

noncomputable section

open MeasureTheory Function
open scoped ContDiff SchwartzMap

namespace NonLocalLib.Kernel.L2Multiplier

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} [SFinite μ] {ν : Measure Z} [SFinite ν]
    {F : Z → Space μ} {f : Z → X → ℂ}

omit [SFinite ν] in
/-- The product of an integrable family of L² rows with one L² function. -/
theorem tested_integrable (hi : Integrable F ν) (hm : StronglyMeasurable (uncurry f))
    (ha : ∀ z, ⇑(F z) =ᵐ[μ] f z) (v : Space μ) :
    Integrable (uncurry (fun z x => v x * f z x)) (ν.prod μ) := by
  have hsm : StronglyMeasurable (uncurry (fun z x => v x * f z x)) :=
    ((Lp.stronglyMeasurable v).comp_measurable measurable_snd).mul hm
  have heq (z) : ⇑(v • F z : Lp ℂ 1 μ) =ᵐ[μ] fun x => v x * f z x := by
    filter_upwards [Lp.coeFn_lpSMul (r := 1) v (F z), ha z] with x hx hfx
    rw [hx, Pi.smul_apply', hfx, smul_eq_mul]
  rw [integrable_prod_iff hsm.aestronglyMeasurable]
  constructor
  · filter_upwards with z
    exact (L1.integrable_coeFn (v • F z : Lp ℂ 1 μ)).congr (heq z)
  · apply (hi.norm.const_mul ‖v‖).mono' hsm.norm.integral_prod_right'.aestronglyMeasurable
    filter_upwards with z
    change ‖∫ x, ‖v x * f z x‖ ∂μ‖ ≤ _
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine le_trans ?_ (Lp.norm_smul_le (r := 1) v (F z))
    rw [L1.norm_eq_integral_norm]
    exact le_of_eq (integral_congr_ae ((heq z).fun_comp norm)).symm

theorem tested_pair (hi : Integrable F ν) (hm : StronglyMeasurable (uncurry f))
    (ha : ∀ z, ⇑(F z) =ᵐ[μ] f z) (v : Space μ) :
    Integrable (fun x => v x * ∫ z, f z x ∂ν) μ ∧
    (∫ x, v x * (∫ z, F z ∂ν) x ∂μ) = ∫ x, v x * (∫ z, f z x ∂ν) ∂μ := by
  have hp := tested_integrable hi hm ha v
  constructor
  · simpa only [uncurry_apply_pair, integral_const_mul] using hp.integral_prod_right
  · let B := (ContinuousLinearMap.mul ℂ ℂ).lpPairing μ 2 2 v
    have hB (u : Space μ) : B u = ∫ x, v x * u x ∂μ :=
      (ContinuousLinearMap.mul ℂ ℂ).lpPairing_eq_integral v u
    rw [← hB, ← B.integral_comp_comm hi]
    simp_rw [hB, ← integral_const_mul]
    rw [← integral_integral_swap hp]
    apply integral_congr_ae
    filter_upwards with z
    exact integral_congr_ae ((ha z).mono fun x hx => congrArg (v x * ·) hx)

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {G : Z → Space (volume : Measure E)} {g : Z → E → ℂ}

theorem rows_ae (hi : Integrable G ν) (hm : StronglyMeasurable (uncurry g))
    (ha : ∀ z, ⇑(G z) =ᵐ[volume] g z) :
    ⇑(∫ z, G z ∂ν) =ᵐ[volume] fun x => ∫ z, g z x ∂ν := by
  have hl : LocallyIntegrable (fun x => ∫ z, g z x ∂ν) volume := by
    rw [locallyIntegrable_iff]
    intro S hS
    let v : Space (volume : Measure E) :=
      indicatorConstLp 2 hS.measurableSet (hS.measure_lt_top (μ := volume)).ne (1 : ℂ)
    apply (tested_pair hi hm ha v).1.integrableOn.congr_fun_ae
    filter_upwards [ae_restrict_mem hS.measurableSet,
      ae_restrict_of_ae (show ⇑v =ᵐ[volume] S.indicator (fun _ => (1 : ℂ)) from
        indicatorConstLp_coeFn)] with x hx hv
    rw [hv, Set.indicator_of_mem hx, one_mul]
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) hl
  intro q hq hqc
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ q) := hqc.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ q) := by fun_prop
  let φ := hg₁.toSchwartzMap hg₂
  have hφ := φ.coeFn_toLp (p := 2) two_ne_zero volume
  refine Eq.trans ?_ ((tested_pair hi hm ha (φ.toLp 2)).2.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hφ] with x hx
    rw [hx]
    exact Complex.real_smul
  · apply integral_congr_ae
    filter_upwards [hφ] with x hx
    rw [hx]
    exact Complex.real_smul.symm

end Euclidean

end NonLocalLib.Kernel.L2Multiplier
