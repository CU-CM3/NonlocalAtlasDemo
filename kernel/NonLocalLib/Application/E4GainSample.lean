module

public import NonLocalLib.Application.E4GainSeed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Selecting a small increment outside the exceptional sets
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Gain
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

open NonLocalLib.Kernel.ImplicitFlow
variable {ξ z₀ y₀ x₀ : E} {ψ κ : E → ℝ} {b₁ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}
omit [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E] [μ.IsAddHaarMeasure]
    [Nontrivial E] [NormedAddCommGroup E] in
theorem select_point {P : E → Prop} (hm : MeasurableSet B) (hf : μ B ≠ ⊤)
    (h : Mass (μ.restrict B) f C) (hp : ∀ᵐ z ∂μ.restrict B, P z)
    (ht : C < μ.real B * t) : ∃ z ∈ B, P z ∧ f z ≤ t := by
  by_contra! hh
  have : IsFiniteMeasure (μ.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hf⟩
  have he : (∫ _ in B, t ∂μ) ≤ ∫ z in B, f z ∂μ := by
    refine integral_mono_ae (integrable_const _) h.finite ?_
    filter_upwards [ae_restrict_mem hm,hp] with z hz hp'
    exact (hh z hz hp').le
  rw [setIntegral_const,smul_eq_mul] at he
  exact ht.not_ge (he.trans h.bound)

def sampling (h b : ℝ) := (1/8:ℝ)*h^b
def sampleVol (μ : Measure E) := unitVol μ * (1/8:ℝ)^(dim E)
def sampleConst (μ : Measure E) (q C : ℝ) :=
  ((C+1)/sampleVol μ)^(1/q)

omit [BorelSpace E] [Nontrivial E] in
theorem sampleVol_pos (μ : Measure E) [μ.IsAddHaarMeasure] : 0 < sampleVol μ :=
  mul_pos (unit_pos μ) (by positivity)

omit [BorelSpace E] [Nontrivial E] in
theorem sampleConst_pos (μ : Measure E) [μ.IsAddHaarMeasure] (q : ℝ) (hC : 0 ≤ C) :
    0 < sampleConst μ q C :=
  rpow_pos_of_pos (div_pos (by positivity) (sampleVol_pos μ)) _

theorem sample_strict (μ : Measure E) [μ.IsAddHaarMeasure] (x : E)
    (hC : 0 ≤ C) (hq : 0 < q) (hD : δ*q + b*dim E ≤ D) (hh : 0 < h) (hh' : h ≤ 1) :
    C*h^D < μ.real (ball x (sampling h b))*(sampleConst μ q C * h^δ)^q := by
  have hm := sampleVol_pos μ
  have ht : 0 < sampling h b := by unfold sampling;positivity
  have h₁ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge hh hh' hD) hC
  refine h₁.trans_lt ((mul_lt_mul_of_pos_right (show C < C+1 by linarith)
    (rpow_pos_of_pos hh _)).trans_eq ?_)
  rw [volume_formula μ _ ht,mul_rpow (sampleConst_pos μ q hC).le (by positivity),
    sampleConst,← rpow_mul (div_pos (by positivity : 0 < C+1) hm).le,one_div,
    inv_mul_cancel₀ hq.ne',rpow_one,sampling,mul_rpow (by norm_num) (rpow_nonneg hh.le b),
    ← rpow_mul hh.le,← rpow_mul hh.le,rpow_add hh]
  rw [← mul_assoc (unitVol μ)]
  change _ = sampleVol μ * _ * _
  field_simp

end NonLocalLib.Application.E4.Gain
