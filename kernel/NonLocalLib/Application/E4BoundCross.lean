module

public import NonLocalLib.Application.E4BoundExterior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Integrating across the exterior without an exterior p-moment
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Bound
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

theorem cross_integral (hp : 1 < p) (hk : 0 ≤ k) (ht : 0 < t-k)
    (hd : 1 ≤ d) (hR : 0 < R) (hr : r ≤ R) (ha : 0 ≤ dim E+σ)
    (hc : Ramp o r (R/d) φ) (hρ : 0 < ρ) (hρ' : ρ ≤ r)
    (hu : Space (μ.restrict (ball o r)) p (dim E+σ) u) (htail : InTail μ p (dim E+σ) u)
    (hi : Integrable (cross p (dim E+σ) u (multiplier p (above u t) φ))
      ((μ.restrict (ball o r)).prod (μ.restrict (ball o r)ᶜ))) :
    -(∫ z, cross p (dim E+σ) u (multiplier p (above u t) φ) z
      ∂(μ.restrict (ball o r)).prod (μ.restrict (ball o r)ᶜ)) ≤
      (2*(2*d)^(dim E+σ)*(t-k)^(-(p-1))) *
        (moment μ (ball o r) p k u * outside μ p σ u o ρ) := by
  let a := dim E+σ
  let W := trunc p k u
  let G := far p a u o
  let C := 2*(2*d)^a*(t-k)^(-(p-1))
  let B := ball o r
  let S := ball o ρ
  let ν := μ.restrict B
  let τ := μ.restrict Bᶜ
  have hm : MeasurableSet B := measurableSet_ball
  have hG := far_integrable ha hρ hu.measurable htail o
  have hw : Integrable W ν := trunc_finite (zero_lt_one.trans hp) hk hu
  have hg : Integrable G τ := hG.mono_measure
    (Measure.restrict_mono (compl_subset_compl.mpr (ball_subset_ball hρ')) le_rfl)
  have he : (∫ y, G y ∂τ) ≤ outside μ p σ u o ρ :=
    setIntegral_mono_set hG (Eventually.of_forall (far_nn _ _ _ _))
      (Eventually.of_forall (compl_subset_compl.mpr (ball_subset_ball hρ')))
  have hf := (hw.mul_prod hg).const_mul C
  have h₀ : (∫ z : E × E, C * (W z.1 * G z.2) ∂ν.prod τ) ≤
      C * (moment μ B p k u * outside μ p σ u o ρ) := by
    rw [integral_const_mul,integral_prod_mul]
    have hd' := zero_lt_one.trans_le hd
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
      (integral_nonneg (trunc_pos _ _ _))) (by unfold C;positivity)
  rw [← integral_neg]
  refine (integral_mono_ae hi.neg hf ?_).trans h₀
  have hh : ∀ᵐ z : E × E ∂ν.prod τ, z ∈ B ×ˢ Bᶜ := by
    unfold ν τ
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (hm.prod hm.compl)
  filter_upwards [hh] with z hz
  exact cross_upper hp hk ht hd hR hr ha hc hz.1 hz.2 u

#print axioms cross_integral

end NonLocalLib.Application.E4.Bound
