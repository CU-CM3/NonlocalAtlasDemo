module

public import NonLocalLib.Application.E1OscRadial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · From pairwise oscillation to the integral about the mean
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1.Osc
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

def ballMean (μ : Measure E) (u : E → ℝ) (o : E) (r : ℝ) :=
  (∫ y in ball o r, u y ∂μ) / μ.real (ball o r)

theorem about_mean (hr : 0 < r) (hu : Integrable u (μ.restrict (ball o r)))
    (h : ∀ᵐ y ∂μ.restrict (ball o r), |c-u y| ≤ H) :
    |c-ballMean μ u o r| ≤ H := by
  let _ := finite_ball μ o r
  have hv : 0 < μ.real (ball o r) := by
    rw [volume_formula μ o hr]
    exact mul_pos (unit_pos μ) (by positivity)
  have he : (∫ y in ball o r, c-u y ∂μ) =
      μ.real (ball o r) * (c-ballMean μ u o r) := by
    rw [integral_sub (integrable_const _) hu,setIntegral_const,smul_eq_mul,ballMean,
      mul_sub,mul_div_cancel₀ _ hv.ne']
  apply le_of_mul_le_mul_left _ hv
  rw [← abs_of_pos hv,← abs_mul,← he,abs_of_pos hv]
  refine (abs_integral_le_integral_abs).trans ?_
  rw [volume_formula μ o hr]
  exact height_bound (fun _ => abs_nonneg _) hr h

theorem excess (hp : 1 < p) (hr : 0 < r)
    (hu : Space (μ.restrict (ball o r)) p a u)
    (hv : v =ᵐ[μ.restrict (ball o r)] u)
    (hd : ∀ x ∈ ball o r, ∀ y ∈ ball o r, |v x-v y| ≤ H) :
    Integrable (fun x => |u x-ballMean μ u o r|^p) (μ.restrict (ball o r)) ∧
    (∫ x in ball o r, |u x-ballMean μ u o r|^p ∂μ) ≤ unitVol μ * r^(dim E) * H^p := by
  let _ := finite_ball μ o r
  have hm := hu.measurable
  have h : ∀ᵐ x ∂μ.restrict (ball o r), |u x-ballMean μ u o r|^p ≤ H^p := by
    filter_upwards [ae_restrict_mem measurableSet_ball,hv] with x hx he
    refine rpow_le_rpow (abs_nonneg _) (about_mean hr (space_integrable hu hp) ?_)
      (zero_lt_one.trans hp).le
    filter_upwards [ae_restrict_mem measurableSet_ball,hv] with y hy he'
    rw [← he,← he']
    exact hd x hx y hy
  refine ⟨(integrable_const _).mono_nonneg ?_
    (Eventually.of_forall (fun _ => by positivity)) h,
    height_bound (fun _ => by positivity) hr h⟩
  exact (show Measurable (fun x => |u x-ballMean μ u o r|^p) by fun_prop).aestronglyMeasurable

end NonLocalLib.Application.E1.Osc
