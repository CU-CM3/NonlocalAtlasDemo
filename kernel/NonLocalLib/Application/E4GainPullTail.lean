module

public import NonLocalLib.Application.E4GainJacobian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Scaling the exterior integral for every center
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

omit [Nontrivial E]
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem zoom_far (o : E) (hR : 0 < R) (hH : 0 < H) (u : E → ℝ) (p a : ℝ) (x : E) :
    far p a (zoom u o hR H) x =
      fun y => R^a/H^(p-1)*far p a u (chart o hR x) (chart o hR y) := by
  funext y
  simp only [far,zoom,abs_div,abs_of_pos hH,div_rpow (abs_nonneg _) hH.le]
  rw [chart_rad o hR a x y]
  ring

theorem zoom_remote (hu : Remote μ p a u) (o : E) (hR : 0 < R) (hH : 0 < H) :
    Remote μ p a (zoom u o hR H) := by
  intro x r hr
  have hm := (jacobian μ o hR).restrict measurableSet_ball.compl
    (show chart o hR ⁻¹' (ball (chart o hR x) (R*r))ᶜ = (ball x r)ᶜ by
      rw [preimage_compl,chart_ball])
  rw [zoom_far o hR hH]
  exact (hm.int (hu (chart o hR x) (R*r) (mul_pos hR hr))).const_mul _

theorem zoom_tail (μ : Measure E) [μ.IsAddHaarMeasure]
    (p σ : ℝ) (u : E → ℝ) (o : E) (hR : 0 < R) (hH : 0 < H) :
    outside μ p σ (zoom u o hR H) 0 1 = R^σ * outside μ p σ u o R / H^(p-1) := by
  have hm := (jacobian μ o hR).restrict measurableSet_ball.compl
    (show chart o hR ⁻¹' (ball o R)ᶜ = (ball 0 1)ᶜ by rw [preimage_compl,chart_one])
  unfold E4.Bound.outside
  rw [zoom_far o hR hH,integral_const_mul,chart_zero,hm.eval,rpow_add hR,rpow_neg hR.le]
  field_simp

theorem tail_cap (hp : 1 < p) (hR : 0 < R) (hH : 0 < H)
    (ht : tailSize μ p σ u o R ≤ H) :
    outside μ p σ (zoom u o hR H) 0 1 ≤ 1 := by
  rw [zoom_tail μ _ _ _ _ hR hH,← tail_power hp hR,div_le_one (by positivity)]
  exact rpow_le_rpow (tail_nn _ _ _ _ _ hR) ht (sub_nonneg.mpr hp.le)

end NonLocalLib.Application.E4.Gain
