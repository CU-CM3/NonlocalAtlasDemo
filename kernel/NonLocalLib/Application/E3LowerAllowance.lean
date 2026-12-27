module

public import NonLocalLib.Application.E3LowerInvoice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · A scale independent bound for the total cost
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Lower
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


open E3.MeasureData E2.Harnack
variable {A₁ K₂ c₁ d₃ d₄ z₁ θ₀ d₀' : ℝ}

def allowance (μ : Measure E) (p σ L β A : ℝ) :=
  4*(L*rise p β)*(A*((8:ℝ)^σ*price μ p σ)+(16:ℝ)^(dim E+σ)*unitVol μ)

omit [BorelSpace E] in
theorem allowance_pos (μ : Measure E) [μ.IsAddHaarMeasure]
    (hp : 1 < p) (hb : 0 < β) (hL : 0 < L) (hA : 0 < A) (σ : ℝ) :
    0 < allowance μ p σ L β A := by
  have := rise_pos hp hb
  have := price_nn' μ p σ
  have := unit_pos μ
  unfold allowance
  positivity

theorem bill_bound [Nontrivial E] (hp : 1 < p) (hb : 0 < β) (hL : 0 ≤ L)
    (hR : 0 < R) (hr : r ≤ R) (hg : Integrable (gain p (dim E+σ)) μ)
    (hm : IntegrableOn (fun x => level (u x)^((1+d)*(p-1))) (ball o r) μ)
    (hm' : lifted μ u o r ((1+d)*(p-1)) ≤ R^(dim E)*A)
    (ht : Remote μ p (dim E+σ) (minus u))
    (ht' : R^σ*outside μ p σ (minus u) o R ≤ 1) :
    let b := bill p (dim E+σ) L β d o R r u
    Integrable b (μ.prod μ) ∧
      R^σ*(4*(∫ z, b z ∂μ.prod μ)) ≤ R^(dim E)*allowance μ p σ L β A := by
  obtain ⟨hi,he⟩ := bill_total hR hg hm ht L β
  refine ⟨hi,?_⟩
  have h₀ := rise_pos hp hb
  have h₁ := price_nn' μ p σ
  have h₂ : μ.real (ball o r) ≤ unitVol μ*R^(dim E) := by
    rw [← volume_formula μ o hR]
    exact measureReal_mono (ball_subset_ball hr) measure_ball_lt_top.ne
  rw [he,allowance,mul_left_comm (R^(dim E)),← mul_assoc 4,← mul_assoc 4,
    mul_left_comm (R^σ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_add, mul_add]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm' (by positivity :
      0 ≤ (R/8)^(-σ)*price μ p σ)) (rpow_nonneg hR.le σ)).trans_eq ?_
    rw [div_rpow hR.le (by norm_num : (0:ℝ) ≤ 8),rpow_neg hR.le,
      rpow_neg (by norm_num : (0:ℝ) ≤ 8)]
    field_simp
  rw [mul_left_comm,mul_left_comm (R^(dim E)),mul_left_comm (R^σ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (mul_le_mul_of_nonneg_left ht' measureReal_nonneg).trans
    (by rw [mul_one,mul_comm]; exact h₂)

end NonLocalLib.Application.E3.Lower
