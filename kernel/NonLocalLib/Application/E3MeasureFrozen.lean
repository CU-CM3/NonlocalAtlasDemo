module

public import NonLocalLib.Application.E3MeasureAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · The weighted p-flux of an energy approximant
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.MeasureData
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

omit [Nontrivial E]

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}

def SmoothData (μ : Measure E) (Ω : Set E) (K : E → E → ℝ)
    (Φ : ℝ → ℝ) (u f : E → ℝ) :=
  ∀ ζ : E → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ → tsupport ζ ⊆ Ω →
    (∫ z : E × E, K z.1 z.2 * Φ (u z.1-u z.2) * (ζ z.1-ζ z.2) ∂μ.prod μ) =
      ∫ x, f x * ζ x ∂μ

structure Frame (μ : Measure E) (a L : ℝ) (K : E → E → ℝ) : Prop where
  one : 1 ≤ L
  upper : Upper μ a L K
  lower : ∀ x y : E, radial a (x-y) ≤ K x y

structure Law (p a L : ℝ) (K : E → E → ℝ) (Φ : ℝ → ℝ) : Prop where
  flux : EffectiveWeight.Law Φ p L
  cont : Continuous Φ
  meas : Measurable (fun z : E × E => K z.1 z.2)
  bounds : Bounds a L K

theorem Law.frame (h : Law p a L K₀ Φ) (hu : Measurable u) (ha : 0 < a)
    (μ : Measure E) : Frame μ a (contrast L) (frozen p L K₀ Φ u) := by
  have h₀ := off_bounds ha h.flux.one h.bounds
  have h₁ := EffectiveWeight.comparable h.flux h₀ u
  have hk := adjusted_upper (μ := μ) hu h.flux h.cont (off_meas h.meas) h₀
  have h₂ := one_le_mul_of_one_le_of_one_le h.flux.one h.flux.one
  refine ⟨one_le_mul_of_one_le_of_one_le h₂ h₂,⟨mul_self_nonneg _,
    measurable_const.mul hk.meas,fun _ _ => mul_nonneg (mul_self_nonneg _) (hk.pos _ _),
    Eventually.of_forall fun z => ?_⟩,h₁.lower⟩
  unfold frozen contrast;rw [mul_assoc (L*L) (L*L)]
  exact mul_le_mul_of_nonneg_left (h₁.upper _ _) (mul_self_nonneg _)

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem Law.identity (h : Law p a L K₀ Φ) (hp : 1 < p) (hu : SmoothData μ Ω K₀ Φ u f)
    (hd : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (ht : tsupport η ⊆ Ω) :
    (∫ z, form (frozen p L K₀ Φ u) p u η z ∂μ.prod μ) = L*L * ∫ x, f x * η x ∂μ := by
  have he : form (frozen p L K₀ Φ u) p u η =
      fun z => L*L * form (EffectiveWeight.adjusted (off K₀) Φ p u) p u η z := by
    funext z;unfold form test frozen;ring
  rw [he,integral_const_mul,← hu η hd hc ht]
  congr 1
  apply integral_congr_ae
  rw [show form (EffectiveWeight.adjusted (off K₀) Φ p u) p u η = _ from
    EffectiveWeight.identity hp h.flux η (k:=off K₀) (u:=u)]
  filter_upwards with z
  by_cases hz : z.1 = z.2
  · simp [hz]
  simp [off,hz]

end NonLocalLib.Application.E3.MeasureData
