module

public import NonLocalLib.Application.E4GainPullTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Invariance of the signed weak equation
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
omit [BorelSpace E] in
theorem signed_ball (hu : LocalWeak μ Ω p a ∞ 0 u) (hi : ball o R ⊆ Ω) :
    TestedOn μ p a u (ball o R) := by
  intro η hη hc ht
  obtain ⟨hj,he⟩ := hu.weak η (localize hη Ω) hc (ht.trans hi)
  exact ⟨hj,by simpa only [Pi.zero_apply,zero_mul,integral_zero] using he⟩

theorem zoom_tested (hu : TestedOn μ p a u (ball o R)) (hR : 0 < R) (hH : 0 < H) :
    TestedOn μ p a (zoom u o hR H) (ball 0 1) := by
  intro η hη hc ht
  obtain ⟨h₁,h₂,h₃⟩ := back_test hR hη hc ht o
  obtain ⟨hi,he⟩ := hu (η ∘ (chart o hR).symm) h₁ h₂ h₃
  have hm := (jacobian μ o hR).square
  rw [zoom_action hH]
  refine ⟨(hm.int hi).const_mul _,?_⟩
  rw [integral_const_mul,hm.eval,he,mul_zero,mul_zero]

theorem zoom_cap (hR : 0 < R) (hH : 0 < H)
    (hu : ∀ᵐ x ∂μ.restrict (ball o R), |u x| ≤ H) :
    ∀ᵐ x ∂μ.restrict (ball (0:E) 1), |zoom u o hR H x| ≤ 1 := by
  filter_upwards [(chart_map μ o hR).ae hu] with x hx
  rw [zoom,abs_div,abs_of_pos hH]
  exact (div_le_one hH).mpr hx

end NonLocalLib.Application.E4.Gain
