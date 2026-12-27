module

public import NonLocalLib.Application.E3MeasurePrice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Comparison on a ball for the entire range p above 2 minus s over n

For a fixed approximant the law is frozen in its coefficient. A single
bounded test and a radius depending on the pointwise difference replace
the separate estimates for p below and above two. Only the L¹ mass of
the smooth right-hand side in the ball is used.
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

def Comparison (μ : Measure E) (p σ L M D : ℝ) :=
  ∀ (Ω : Set E) (K : E → E → ℝ) (Φ : ℝ → ℝ) (u f : E → ℝ) (o : E) (R : ℝ),
    Law p (dim E+σ) L K Φ → Space μ p (dim E+σ) u → Integrable f μ →
    SmoothData μ Ω K Φ u f → 0 < R → ball o R ⊆ Ω →
    ∃ v, Replacement μ p (dim E+σ) (frozen p L K Φ u) (ball o (R/2)) u v ∧
      average μ (expo p) (u-v) o R ≤ globalValue μ p σ u o R/M +
        D * packet (dim E) p σ R (loadOn μ f o R)

theorem comparison (μ : Measure E) [μ.IsAddHaarMeasure]
    (hs : s ∈ Ioo (0:ℝ) 1) (hp : 2-s/dim E < p) (hL : 1 ≤ L) (hM : 0 < M) :
    ∃ D > (0:ℝ), Comparison μ p (s*p) L M D := by
  have h₀ := above_one (dim_one (E:=E)) hs hp
  have hm := margin_pos (dim_one (E:=E)) hs hp
  have hσ := mul_pos hs.1 (zero_lt_one.trans h₀)
  have ha : 0 < dim E+s*p := add_pos dim_pos hσ
  obtain ⟨k,hk,hg⟩ := exists_gap h₀ (show 0 < 64*M by positivity)
  have hD := mult_pos (unit_pos μ) hk hm (zero_lt_one.trans_le hL)
  refine ⟨_,hD,?_⟩
  intro Ω K Φ u f o R hl hu hf hw hR hi
  have h₁ := hl.frame hu.measurable ha μ
  obtain ⟨v,hv⟩ := frame_solution h₀ hs h₁ hu o (R/2)
  refine ⟨v,hv,?_⟩
  have h₂ := hl.limited h₀ hw hf hi
  have h₃ := global_nn μ p (s*p) u o hR
  have h₄ := mul_nonneg hD.le (packet_nn (dim E) p (s*p) hR (load_nn μ f o R))
  let A := average μ (expo p) (u-v) o R
  by_cases h : A ≤ globalValue μ p (s*p) u o R/M
  · exact h.trans (le_add_of_nonneg_right h₄)
  have hA := (div_nonneg h₃ hM.le).trans_lt (lt_of_not_ge h)
  have h₅ := (div_lt_iff₀' hM).mp (lt_of_not_ge h)
  exact le_add_of_nonneg_of_le (div_nonneg h₃ hM.le)
    (average_bound h₀ ha.le hR hA hM hm h₁ hg hk hu hv h₂ (load_nn μ f o R) rfl h₅.le)

#print axioms comparison

end NonLocalLib.Application.E3.MeasureData
