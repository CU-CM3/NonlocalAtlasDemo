module

public import NonLocalLib.Application.E3MeasureReverse
public import NonLocalLib.Application.E3MeasureContraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Uniform excess improvement for smooth right hand sides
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

def Improvement (μ : Measure E) (p σ L l ε B : ℝ) :=
  ∀ (Ω : Set E) (K : E → E → ℝ) (Φ : ℝ → ℝ) (u f : E → ℝ) (o : E) (R : ℝ),
    Law p (dim E+σ) L K Φ → Space μ p (dim E+σ) u → Integrable f μ →
    SmoothData μ Ω K Φ u f → 0 < R → ball o R ⊆ Ω →
    globalValue μ p σ u o (l*R) ≤ ε * globalValue μ p σ u o R +
      B * packet (dim E) p σ R (loadOn μ f o R)

theorem improvement (μ : Measure E) [μ.IsAddHaarMeasure]
    (hs : s ∈ Ioo (0:ℝ) 1) (hp : 2-s/dim E < p) (hL : 1 ≤ L) (hε : 0 < ε) :
    ∃ l B : ℝ, 0 < l ∧ l ≤ 1/4 ∧ 0 < B ∧ Improvement μ p (s*p) L l ε B := by
  have h₀ := above_one (dim_one (E:=E)) hs hp
  have ho := orders μ h₀ hs
  obtain ⟨C,hC,hc⟩ := stability ho
  obtain ⟨k,hk',hk⟩ := scales ho (by norm_num : (0:ℝ) < 2)
  obtain ⟨θ,α,A,ha⟩ := choose_family μ h₀ ho.pos
    (mul_lt_of_lt_one_left (zero_lt_one.trans h₀) hs.2)
    (show 0 ≤ contrast L from mul_self_nonneg _)
  obtain ⟨W,hW,hw⟩ := power_decay ha
  obtain ⟨l,hl,hl',h⟩ := small_ratio ha.power (C*W*k*C) hε
  obtain ⟨K,hK,hk₁⟩ := scales ho (inv_pos.mpr hl)
  have hB : 0 < ε/2+C*K := by positivity
  obtain ⟨D,hD,hd⟩ := comparison μ hs hp hL (show 0 < 2*(ε/2+C*K)/ε by positivity)
  refine ⟨l,_,hl,hl',mul_pos hB hD,?_⟩
  intro Ω K₀ Φ u f o R hg hu hf ht hR hi
  obtain ⟨v,hv,hb⟩ := hd Ω K₀ Φ u f o R hg hu hf ht hR hi
  have hy := reverse_comparison ho hR hl hl' hc hC hk hk' hk₁
    (ho.of_space hu) (ho.of_space hv.energy) hv.equal
  have h₁ := add_pos (dim_pos (E:=E)) ho.pos
  have h₂ := hv.sol h₀ h₁.le (hg.frame hu.measurable h₁ μ) ho.integrable
  have h₃ := hw _ _ v o (R/2) (l*R) h₂ (Subset.refl _) (mul_pos hl hR)
    (by rw [show R/2 = (1/2)*R by ring];exact mul_le_mul_of_nonneg_right (by linarith) hR.le)
  rw [show l*R/(R/2) = 2*l by field_simp] at h₃
  exact insert_cost hε hB (combine hC hW hl (avg_nn _ _ _ _ _)
    (global_nn μ p (s*p) u o hR) h hy.1 h₃ hy.2) hb

#print axioms improvement

end NonLocalLib.Application.E3.MeasureData
