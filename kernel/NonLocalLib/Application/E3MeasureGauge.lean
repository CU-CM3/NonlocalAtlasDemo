module

public import NonLocalLib.Application.E3MeasureCenter
public import NonLocalLib.Application.E3MeasurePair
public import NonLocalLib.Application.E3MeasureShrink
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Rooted local and exterior moments before centering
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

def gauge (μ : Measure E) (p σ : ℝ) (u : E → ℝ) (o : E) (r : ℝ) :=
  average μ (expo p) u o r + tailSize μ p σ u o r

omit [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [BorelSpace E] in
theorem gauge_nn (μ : Measure E) (p σ : ℝ) (u : E → ℝ) (o : E) (hr : 0 < r) :
    0 ≤ gauge μ p σ u o r := add_nonneg (avg_nn _ _ _ _ _) (tail_nn _ _ _ _ _ hr)

omit [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [BorelSpace E] in
theorem gauge_sym (μ : Measure E) (p σ : ℝ) (u v : E → ℝ) (o : E) (r : ℝ) :
    gauge μ p σ (u-v) o r = gauge μ p σ (v-u) o r := by
  simp only [gauge,E4.Bound.average,tailSize,E4.Bound.outside,far,Pi.sub_apply,
    show ∀ y, |u y-v y| = |v y-u y| from fun _ => abs_sub_comm _ _]

theorem of_gauge (hp : 1 < p) (hr : 0 < r) (h : gauge μ p σ u o r ≤ H) :
    Control μ p σ u o r H :=
  Control.of_roots hp hr ((le_add_of_nonneg_right (tail_nn _ _ _ _ _ hr)).trans h)
    ((le_add_of_nonneg_left (avg_nn _ _ _ _ _)).trans h)

theorem lower_gauge (hu : Profile μ p σ u) (ho : Orders μ p σ)
    (hr : 0 < r) (hr' : r ≤ R) (hD : 0 < D) (h : R ≤ D*r) (hK : 0 < K)
    (hk : Loss μ p D K) :
    gauge μ p σ u o r ≤ 2*K*gauge μ p σ u o R := by
  have hR := hr.trans_le hr'
  apply remove_height (gauge_nn μ p σ u o hR)
  intro H hH hh
  have h₀ := shrink_profile (of_gauge ho.exp hR hh) ho.exp ho.pos hr hr' hD h hH hu hK hk
  have h₁ := h₀.roots ho.exp hr (mul_pos hK hH).le
  exact (add_le_add h₁.1 h₁.2).trans_eq (by ring)

theorem lower_excess (hu : Profile μ p σ u) (ho : Orders μ p σ)
    (hr : 0 < r) (hr' : r ≤ R) (hD : 0 < D) (h : R ≤ D*r) (hK : 0 < K)
    (hk : Loss μ p D K) (hC : 0 < C) (hc : Price μ p σ C) :
    globalValue μ p σ u o r ≤ (2*C*K)*globalValue μ p σ u o R := by
  have hR := hr.trans_le hr'
  apply remove_height (global_nn μ p σ u o hR)
  intro H hH hh
  have h₀ := shrink_profile (Control.of_global ho.exp hR hh)
    ho.exp ho.pos hr hr' hD h hH (hu.shift ho _) hK hk
  exact (hu.center ho hr (mul_pos hK hH) h₀ hC hc).trans_eq (by ring)

end NonLocalLib.Application.E3.MeasureData
