module

public import NonLocalLib.Application.F2HarmonicLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F2 · Moving a compact symmetric mollifier to the test function
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F2.Harmonic
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A C D Y d m Z N q : ℝ}
variable {i j : ℕ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {S T B Ω Ω' : Set E} {u w f v φ η : E → ℝ} {o x y : E}


variable {g L : ℝ} {J : E → ℝ}

open TestSplit

variable {ρ τ : ℝ}

open E4.Bound
variable {c δ₀ lam U T₀ W P X Y₀ G h z : ℝ}
variable {K₀ : E → E → ℝ}

variable [Nontrivial E]

variable {θ α : ℝ}

open E1.Osc E3.Excess
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open E2.Harnack E3Transfer
open scoped ContDiff Convolution Pointwise
variable {ψ κ : E → ℝ} {z₀ ξ : E}

omit [Nontrivial E]
omit [μ.IsAddHaarMeasure] in
theorem exchange_int (hk : Continuous κ) (hc : HasCompactSupport κ)
    (hu : Measurable u) (hi : LocallyIntegrable u μ)
    (hm : Measurable η) (hj : Integrable η μ) (ht : HasCompactSupport η) :
    Integrable (fun z : E × E => κ (z.1-z.2)*u z.2*η z.1) (μ.prod μ) := by
  let S := tsupport η + (-(tsupport κ))
  have hS : IsCompact S := by
    unfold S
    exact IsCompact.add ht (IsCompact.neg hc)
  have h₁ := (hi.integrableOn_isCompact hS).integrable_indicator hS.measurableSet
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuous hk
  have hA' := (norm_nonneg _).trans (hA 0)
  refine ((hj.abs.mul_prod h₁.abs).const_mul A).mono' (by
    apply Measurable.aestronglyMeasurable;fun_prop) ?_
  filter_upwards with z
  simp only [norm_mul,Real.norm_eq_abs]
  have h₀ : 0 ≤ A * (|η z.1| * |S.indicator u z.2|) := by positivity
  by_cases he : η z.1 = 0
  · simpa only [he,abs_zero,mul_zero] using h₀
  by_cases hx : κ (z.1-z.2) = 0
  · simpa only [hx,abs_zero,zero_mul] using h₀
  have hy : z.2 ∈ S := ⟨_,subset_tsupport η (show z.1 ∈ Function.support η from he),
    -(z.1-z.2),by simpa only [Set.mem_neg,neg_neg] using
      (subset_tsupport κ (show z.1-z.2 ∈ Function.support κ from hx)),by simp⟩
  rw [indicator_of_mem hy,mul_assoc,mul_comm |u z.2|]
  exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hA (z.1-z.2))
    (by positivity)

theorem exchange (hk : Continuous κ) (hc : HasCompactSupport κ)
    (he : ∀ x, κ (-x) = κ x)
    (hu : Measurable u) (hi : LocallyIntegrable u μ)
    (hm : Measurable η) (hj : Integrable η μ) (ht : HasCompactSupport η) :
    (∫ x, mollify μ κ u x * η x ∂μ) = ∫ x, u x * mollify μ κ η x ∂μ := by
  have hf := exchange_int hk hc hu hi hm hj ht
  have h := (integral_prod _ hf).symm.trans (integral_prod_symm _ hf)
  simp only [integral_mul_const] at h
  have heq (x : E) : mollify μ κ u x = ∫ y, κ (x-y)*u y ∂μ :=
    convolution_eq_swap (ContinuousLinearMap.mul ℝ ℝ)
  simp_rw [heq]
  refine h.trans ?_
  apply integral_congr_ae
  filter_upwards with y
  rw [mollify,convolution_eq_swap,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  change κ (x-y)*u y*η x = u y*(κ (y-x)*η x)
  rw [← he (x-y),neg_sub]
  ring

end NonLocalLib.Application.F2.Harmonic
