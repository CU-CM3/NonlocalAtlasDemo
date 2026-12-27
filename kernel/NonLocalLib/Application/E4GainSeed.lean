module

public import NonLocalLib.Application.E4GainBootstrap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · A uniform preliminary modulus for the representative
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
theorem starting_modulus (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p)
    (hσ : 0 < σ) (hσ' : σ < p) :
    ∃ α K : ℝ, 0 < α ∧ 0 < K ∧ ∀ u, Normal μ p σ u →
      precise μ u =ᵐ[μ.restrict (ball (0:E) 1)] u ∧
      HolderOn (precise μ u) (ball (0:E) (3/4)) α K := by
  obtain ⟨θ,α,C,hc⟩ := choose_family μ hp hσ hσ' zero_le_one
  obtain ⟨M,_,h⟩ := hc.zero
  obtain ⟨K,hK,hk,hf⟩ := large_factor μ hp σ 1 (1/4) 0 M
  have hg : (0:ℝ) < 1/4 := by norm_num
  refine ⟨α,slope θ α (1/4)*K,hc.power,mul_pos (slope_pos hc.pos hg _) (zero_lt_one.trans_le hK),?_⟩
  intro u hu
  have hw := hu.toPatch.sol
  have ha := hc.representative (around_of_open hw isOpen_ball)
  have ht : tailSize μ p σ u 0 1 ≤ 1 := by
    rw [tailSize,one_rpow,one_mul]
    exact rpow_le_one (outside_nn _ _ _ _ _ _) hu.tail (inv_nonneg.mpr (sub_nonneg.mpr hp.le))
  have h' := h.estimate hp hσ hσ' hc.pos hc.contraction hc.power le_rfl
    (hom_rate hp hc.cap hc.power) hw (Subset.refl _) hg zero_lt_one hK hk hf hu.cap
    ht (null_source _ _) (by positivity)
  rw [show (1:ℝ)-1/4 = 3/4 by norm_num,mul_one] at h'
  exact ⟨ha.1,h'⟩

end NonLocalLib.Application.E4.Gain
