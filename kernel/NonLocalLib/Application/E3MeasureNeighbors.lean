module

public import NonLocalLib.Application.E3MeasureLocation
public import NonLocalLib.Application.E3MeasureRepresentative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Pointwise control near a center by its excess and the neighbor's potential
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

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}


variable [IsFiniteMeasure ν]
theorem Scheme.compare_values (d : Scheme μ p σ L) (a₀ : Approximation μ ν Ω p σ L u) :
    ∃ J > (0:ℝ), ∀ (o x : E) (r : ℝ), 0 < r → ball o r ⊆ Ω → x ∈ ball o (r/4) →
      FiniteW ν p σ x (r/2) →
      |value μ u x - ballMean μ u o r| ≤
        J * globalValue μ p σ u o r + d.priceBound * wolff ν p σ x (r/2) := by
  obtain ⟨K,hK,hk⟩ := choose_loss μ d.order.exp 4
  obtain ⟨D,hD,hd⟩ := choose_move d.order.exp (dim E) σ K
  obtain ⟨C,hC,hc⟩ := choose_price μ d.order.exp σ
  have hp := d.price_pos
  refine ⟨d.priceBound*(2*C*D)+2*D,by positivity,?_⟩
  intro o x r hr hi hx hf
  have hu := a₀.profile d.order
  have hc₀ := hu.shift d.order (ballMean μ u o r)
  rw [← sub_le_iff_le_add]
  apply remove_height (global_nn μ p σ u o hr)
  intro H hH he
  have ha := moved d.order hc₀ hr hx hH (Control.of_global d.order.exp hr he) hK hk hD hd
  have h₁ := hu.center d.order (half_pos hr) (mul_pos hD hH) ha hC hc
  have h₂ := hu.mean d.order (half_pos hr) (mul_pos hD hH) ha
  have h₃ := d.error a₀ (half_pos hr) ((within_ball hr hx).trans hi) hf
  rw [abs_sub_comm] at h₃
  linarith only [mul_le_mul_of_nonneg_left h₁ hp.le,h₂,h₃,
    abs_sub_le (value μ u x) (ballMean μ u x (r/2)) (ballMean μ u o r)]

end NonLocalLib.Application.E3.MeasureData
