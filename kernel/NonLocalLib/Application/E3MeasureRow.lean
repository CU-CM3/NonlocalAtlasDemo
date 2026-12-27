module

public import NonLocalLib.Application.E3MeasureIdentity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · A local moment controlled by the row integrals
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

def rate (μ : Measure E) (p σ k R A : ℝ) :=
  coefficient (unitVol μ) (dim E) p σ k * R^(-σ)*A^(p-1-expo p)

omit [BorelSpace E] [Nontrivial E] in
theorem rate_pos (μ : Measure E) [μ.IsAddHaarMeasure]
    (hk : 0 < k) (hm : 0 < margin (dim E) p σ) (hR : 0 < R) (hA : 0 < A) :
    0 < rate μ p σ k R A :=
  mul_pos (mul_pos (coefficient_pos (unit_pos μ) hk hm) (by positivity)) (by positivity)

theorem Sample.row (h : Sample μ o R A M (u-v) (delta u c))
    (hp : 1 < p) (ha : 0 ≤ dim E+σ) (hR : 0 < R) (hA : 0 < A) (hM : 0 < M)
    (hm : 0 < margin (dim E) p σ)
    (hK : Frame μ (dim E+σ) L K₀) (hg : Gap p (64*M) k) (hk : 0 < k)
    (he : x ∉ ball o (R/2) → (u-v) x = 0)
    (hj : Integrable (fun y => loss K₀ p (A/8) (margin (dim E) p σ) u v (x,y)) μ) :
    |(u-v) x|^(expo p) ≤
      (A/4)^(expo p) + |delta u c x|^(expo p)/(64*M)^(expo p) +
        (∫ y, loss K₀ p (A/8) (margin (dim E) p σ) u v (x,y) ∂μ) / rate μ p σ k R A := by
  let t := |(u-v) x|
  have ht₀ : 0 ≤ t := abs_nonneg _
  have hr := rate_pos μ hk hm hR hA
  have hJ : 0 ≤ ∫ y, loss K₀ p (A/8) (margin (dim E) p σ) u v (x,y) ∂μ :=
    integral_nonneg (fun y => loss_nn hp
    (show 0 < A/8 by positivity) hm hK u v (x,y))
  by_cases ht : A/4 ≤ t
  · have ht' : 0 < t := by linarith
    by_cases hx : |delta u c x| ≤ 64*M*t
    · have hi : x ∈ ball o (R/2) := by
        by_contra hi'
        have h₀ : t = 0 := by unfold t;rw [he hi',abs_zero]
        linarith
      refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [le_div_iff₀ hr,mul_comm]
      exact (factor_identity hR hA ht' (unitVol μ) (dim E) p σ k).symm.le.trans
        (h.bound hp ha hR hA hM hm hK hg hk hi rfl ht hx hj)
    refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) ?_)
      (div_nonneg hJ hr.le)
    rw [← div_rpow (abs_nonneg _) (by positivity)]
    exact rpow_le_rpow ht₀ ((le_div_iff₀' (by positivity)).mpr (le_of_not_ge hx)) (expo_pos _).le
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
    (rpow_le_rpow ht₀ (le_of_not_ge ht) (expo_pos _).le) (by positivity)) (div_nonneg hJ hr.le)

end NonLocalLib.Application.E3.MeasureData
