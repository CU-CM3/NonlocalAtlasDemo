module

public import NonLocalLib.Application.E3MeasureAbsolute
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Bound the precise value by uncentered data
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
theorem Profile.base (hu : Profile μ p σ u) (ho : Orders μ p σ)
    (hr : 0 < r) (o : E) (hK : 0 < K) (hk : Price μ p σ K) :
    globalValue μ p σ u o r ≤ 2*K*gauge μ p σ u o r ∧
      |ballMean μ u o r| ≤ 2*gauge μ p σ u o r := by
  have he : delta u 0 = u := by ext x;simp [delta]
  constructor
  · apply remove_height (gauge_nn μ p σ u o hr)
    intro H hH hh
    have h := of_gauge ho.exp hr hh
    have h₀ : Control μ p σ (delta u 0) o r H := by rw [he];exact h
    exact (hu.center ho hr hH h₀ hK hk).trans_eq (by ring)
  have h := mean_shift (hu.finite o hr) hr 0
  rw [sub_zero,he] at h
  exact (h.trans (hu.first_bound hr o)).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (tail_nn μ p σ u o hr)) (by norm_num))

theorem bound_value (hK : 0 < K) (hC : 0 < C) (hW : 0 ≤ W) (hG : 0 ≤ G)
    (hm : |A| ≤ 2*G) (he : X ≤ 2*K*G) (hv : |A-Y| ≤ C*(X+W)) :
    |Y| ≤ (C+2*C*K+2)*(W+G) := by
  have hY := abs_sub_le Y A 0
  rw [sub_zero,sub_zero,abs_sub_comm Y] at hY
  linarith only [hY,hm,hv,mul_le_mul_of_nonneg_left he hC.le,hW,
    mul_nonneg (mul_pos hC hK).le hW,mul_nonneg hC.le hG]

theorem Scheme.error (d : Scheme μ p σ L) (a₀ : Approximation μ ν Ω p σ L u)
    (hR : 0 < R) (hi : ball o R ⊆ Ω) (h : FiniteW ν p σ o R) :
    |ballMean μ u o R-value μ u o| ≤
      d.priceBound*(globalValue μ p σ u o R + wolff ν p σ o R) := by
  have hn : 0 ≤ ∫ t in Ioc 0 R, globalValue μ p σ u o t/t :=
    setIntegral_nonneg measurableSet_Ioc
      (fun t ht => div_nonneg (global_nn μ p σ u o ht.1) ht.1.le)
  exact (le_add_of_nonneg_left hn).trans (d.limit a₀ hR hi h).2.2.2

end NonLocalLib.Application.E3.MeasureData
