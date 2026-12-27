module

public import NonLocalLib.Application.E4ForceEnvelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Decay of the replacement and the comparison error together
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

omit [Nontrivial E]

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open Gain

theorem Envelope.flatten (h : Envelope μ w x c H δ ρ)
    (hrep : Replacement μ p (dim E+σ) (ball x r) w v)
    (hp : 1 < p) (ha : 0 ≤ dim E+σ) (hr : 0 < r) (hH : 0 < H)
    (hd : 0 < δ) (he : ρ ≤ r)
    (hg : Integrable (gain p (dim E+σ)) μ)
    (hg' : Integrable (gain p (dim E+(σ-δ*(p-1)))) μ)
    (hK : 2 ≤ K) (hK' : price μ p (σ-δ*(p-1)) ≤ K^(p-1))
    (hD : D ≤ H) (hb : ∀ᵐ y ∂μ.restrict (ball x r), |w y-v y| ≤ D*r^δ)
    (hc : Decay μ p σ γ C) (ht : 0 < τ) (ht' : τ ≤ 1/4) :
    Flat μ w x (r*τ) ((D+C*τ^γ*K*H)*r^δ) := by
  have hK₀ : 0 < K := by linarith
  obtain ⟨hf,hv,hw⟩ := centered hrep hp ha hg c
  have h₀ : ∀ᵐ y ∂μ.restrict (ball x r), |v y-c| ≤ K*(H*r^δ) := by
    filter_upwards [hb,h.inner hH hd he] with y hy hy'
    have h₁ := mul_le_mul_of_nonneg_right hD (show 0 ≤ r^δ by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hK (show 0 ≤ H*r^δ by positivity)
    exact (abs_sub_le (v y) (w y) c).trans (by rw [abs_sub_comm (v y)];linarith)
  have h₁ : r^σ * outside μ p σ (fun y => v y-c) x r ≤ (K*(H*r^δ))^(p-1) := by
    rw [mul_rpow hK₀.le (by positivity)]
    exact (h.tail hrep hp hr hH he hv hg').trans (mul_le_mul_of_nonneg_right hK' (by positivity))
  obtain ⟨b,hb'⟩ := uncenter (hc _ x r _ hr (by positivity) hf hv hw h₀ h₁ τ ht ht')
  have hi : ball x (r*τ) ⊆ ball x r :=
    ball_subset_ball (mul_le_of_le_one_right hr.le (by linarith))
  refine ⟨b,?_⟩
  filter_upwards [hb',ae_restrict_of_ae_restrict_of_subset hi hb] with y hy h'
  exact (abs_sub_le (w y) (v y) b).trans ((add_le_add h' hy).trans_eq (by ring))

end NonLocalLib.Application.E4.Force
