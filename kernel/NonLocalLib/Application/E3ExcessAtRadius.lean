module

public import NonLocalLib.Application.E3ExcessDiscrete
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · The excess decays from any bounded starting band
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Excess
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

variable {Φ : ℝ → ℝ}
open E3Signed

open E1.Osc
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

def FromBand (μ : Measure E) (p σ L α W : ℝ) :=
  ∀ (Ω : Set E) (K : E → E → ℝ) (u : E → ℝ) (o : E) (R r H c : ℝ),
    Solution μ Ω p (dim E+σ) L K 0 u → ball o R ⊆ Ω → 0 < R → 0 < r → r ≤ R → 0 < H →
    Band μ p σ (delta u c) o R H → globalValue μ p σ u o r ≤ W*(r/R)^α*H

theorem from_band (h : Family μ p σ L θ α C) : ∃ W > (0:ℝ), FromBand μ p σ L α W := by
  obtain ⟨D,hD,hd⟩ := choose_exit μ h.exp σ
  obtain ⟨K,hK,hk⟩ := choose_loss μ h.exp θ⁻¹
  obtain ⟨A,hA,ha⟩ := choose_price μ h.exp σ
  have hD' := zero_lt_one.trans_le hD
  have ht := h.pos
  refine ⟨2*A*K*D*θ^(-α),by positivity,?_⟩
  intro Ω K₀ u o R r H c hu hi hR hr hr' hH hb
  obtain ⟨i,h₁,h₂,h₃,h₄⟩ := scale_selection h.pos h.contraction h.power hR hr hr'
  obtain ⟨k,h₅⟩ := geometric h hu hi hR hH hb hD hd i
  have h₆ := scaled h.exp h.order h.upper hu ((ball_subset_ball h₂).trans hi) hr h₁
    (inv_pos.mpr ht) h₃ (by positivity) h₅ hK hk hA ha
  refine h₆.trans ?_
  have h₇ := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 2*A*K*D*H)
  linarith only [h₇]

theorem nearby (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p)
    (μ : Measure E) [μ.IsAddHaarMeasure] (L : ℝ) :
    ∃ W > (0:ℝ), ∀ (Ω : Set E) (K : E → E → ℝ) (u : E → ℝ) (o : E) (R r : ℝ),
      Solution μ Ω p (dim E+σ) L K 0 u → ball o R ⊆ Ω → 0 < r → r ≤ R → R ≤ 2*r →
      globalValue μ p σ u o r ≤ W*globalValue μ p σ u o R := by
  obtain ⟨K,hK,hk⟩ := choose_loss μ hp 2
  obtain ⟨C,hC,hc⟩ := choose_price μ hp σ
  refine ⟨2*C*K,by positivity,?_⟩
  intro Ω K₀ u o R r hu hi hr hr' hle
  have hR := hr.trans_le hr'
  apply remove_height (global_nn μ p σ u o hR)
  intro H hH h₀
  exact (scaled hp hs hs' hu hi hr hr' (by norm_num) hle hH
    (Control.of_global hp hR h₀) hK hk hC hc).trans_eq (by ring)

end NonLocalLib.Application.E3.Excess
