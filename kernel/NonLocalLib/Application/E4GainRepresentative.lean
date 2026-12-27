module

public import NonLocalLib.Application.E4GainJacobian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Compatibility of precise representatives with dilations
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
theorem original_rep (hp : 1 < p) (hσ : 0 < σ) (hσ' : σ < p)
    (hΩ : IsOpen Ω) (hu : LocalWeak μ Ω p (dim E+σ) ∞ 0 u) :
    precise μ u =ᵐ[μ.restrict Ω] u ∧ ContinuousOn (precise μ u) Ω := by
  obtain ⟨θ,α,C,hc⟩ := choose_family μ hp hσ hσ' zero_le_one
  have ha : 0 ≤ dim E+σ := add_nonneg (Nat.cast_nonneg _) hσ.le
  have hh : Around μ Ω p σ 1 u := by
    intro x hx
    obtain ⟨r,hr,hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hx)
    exact ⟨r/2,half_pos hr,_,_,by rw [mul_div_cancel₀ _ two_ne_zero],hu.inner ha hr hi⟩
  have h := hc.representative hh
  exact ⟨h.1,h.2.1⟩

theorem pointwise_zoom (hp : 1 < p) (hσ : 0 < σ) (hσ' : σ < p)
    (hΩ : IsOpen Ω) (hu : LocalWeak μ Ω p (dim E+σ) ∞ 0 u)
    (hR : 0 < R) (hi : ball o R ⊆ Ω)
    (hz : Normal μ p σ (zoom u o hR H)) :
    EqOn (precise μ (zoom u o hR H)) (zoom (precise μ u) o hR H) (ball 0 1) := by
  obtain ⟨he,hc⟩ := original_rep hp hσ hσ' hΩ hu
  obtain ⟨θ,α,C,hf⟩ := choose_family μ hp hσ hσ' zero_le_one
  obtain ⟨he',hc',_⟩ := hf.representative (around_of_open hz.toPatch.sol isOpen_ball)
  apply Measure.eqOn_open_of_ae_eq (μ:=μ) _ isOpen_ball hc'
  · have hm : MapsTo (chart o hR) (ball 0 1) Ω := by
      intro x hx
      apply hi
      exact (show x ∈ chart o hR ⁻¹' ball o R by rwa [chart_one])
    exact (hc.comp (chart o hR).continuous.continuousOn hm).div_const _
  refine he'.trans ?_
  filter_upwards [(chart_map μ o hR).ae (ae_restrict_of_ae_restrict_of_subset hi he)] with x hx
  exact congrArg (fun t => t/H) hx.symm

end NonLocalLib.Application.E4.Gain
