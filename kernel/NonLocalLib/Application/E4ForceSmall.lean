module

public import NonLocalLib.Application.E4ForcePiece
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Global fractional Poincaré bound for small supports
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Force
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

open E1.Osc
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open NonLocalLib.Kernel.ImplicitFlow
variable {ξ z₀ y₀ x₀ : E} {ψ κ : E → ℝ} {b₁ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}
omit [Nontrivial E] in
theorem small_support (hp : 0 < p) (hs : 0 < σ) (hR : 0 < R)
    (hB : MeasurableSet B) (hB' : μ B ≠ ∞)
    (hv : Space μ p (dim E+σ) v) (hz : ∀ x ∉ B, v x = 0)
    (hm : μ.real B ≤ capacity μ R) :
    (∫ x, pth p v x ∂μ) ≤ R^σ * (rowFactor μ * amount μ p σ v) := by
  let J := density p (dim E+σ) v
  have hn (z : E × E) : 0 ≤ J z := mul_nonneg (rad_nn _ _) (by positivity)
  have hp' := rowFactor_pos μ
  have hc := capacity_pos μ hR
  rcases (show 0 ≤ μ.real B from ENNReal.toReal_nonneg).eq_or_lt with he|he
  · have h : μ B = 0 := (measureReal_eq_zero_iff hB').mp he.symm
    have hh : pth p v =ᵐ[μ] 0 := by
      filter_upwards [show ∀ᵐ x ∂μ, x ∉ B by simpa [ae_iff] using h] with x hx
      simp [pth,hz _ hx,zero_rpow hp.ne']
    rw [integral_congr_ae hh]; simp only [Pi.zero_apply,integral_zero]
    exact mul_nonneg (by positivity) (mul_nonneg hp'.le (integral_nonneg hn))
  let w := B.indicator (fun _ => (1:ℝ))
  let k := μ.real B / capacity μ R
  have hk : 0 < k := div_pos he hc
  have hi : Integrable w μ := (integrableOn_const hB').integrable_indicator hB
  have hw (x : E) : 0 ≤ w x := indicator_nonneg (fun _ _ => zero_le_one) _
  have hz' (x : E) (hx : w x < k) : v x = 0 := by
    apply hz
    intro h
    exact (hx.trans_le ((div_le_one hc).mpr hm)).ne (indicator_of_mem h _)
  have h₁ : 2 * (∫ y in (univ : Set E), w y ∂μ) = unitVol μ * R^(dim E) * k := by
    unfold w k
    rw [setIntegral_univ,integral_indicator hB,setIntegral_const,smul_eq_mul,mul_one,
      show unitVol μ * R^(dim E) = 2*capacity μ R by unfold capacity;ring]
    field_simp
  rw [amount,integral_prod _ hv.seminorm,← integral_const_mul,← integral_const_mul]
  apply integral_mono_ae hv.finite ((hv.seminorm.integral_prod_left.const_mul _).const_mul _)
  filter_upwards [hv.seminorm.prod_right_ae] with x hx
  by_cases h : v x = 0
  · simp only [h,abs_zero,zero_rpow hp.ne']
    exact mul_nonneg (by positivity) (mul_nonneg hp'.le (integral_nonneg fun y => hn _))
  have hw' := row_small (μ := μ) (F:=J) hs hR hk one_pos x h (subset_univ _)
    hw hz' hn (Eventually.of_forall fun y => by rw [one_mul])
    (by rwa [Measure.restrict_univ]) (by rwa [Measure.restrict_univ]) h₁
  rwa [setIntegral_univ] at hw'

end NonLocalLib.Application.E4.Force
