module

public import NonLocalLib.Application.E1OscCaccioppoli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · From a small positive moment to an upper bound on the half ball
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1.Osc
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

def Small (μ : Measure E) (p σ L T b l P : ℝ) : Prop :=
  ∀ (Ω : Set E) (K : E → E → ℝ) (f u : E → ℝ) (o : E) (R H F : ℝ),
    Solution μ Ω p (dim E+σ) L K f u →
    ball o R ⊆ Ω → 0 < R → 0 < H →
    Source (μ.restrict (ball o R)) b F f →
    R^σ * outer μ p σ u o (R/2) ≤ T*H^(p-1) →
    P*R^(σ-dim E*b)*F ≤ H^(p-1) →
    moment μ (ball o R) p 0 u ≤ l * R^(dim E) * H^p →
    ∀ᵐ x ∂μ.restrict (ball o (R/2)), u x ≤ H

theorem small_bound [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (hp : 1 < p) (hσ : 0 < σ) (hσ' : σ < p) (hT : 0 ≤ T₀) (L : ℝ) :
    ∃ l > (0:ℝ), ∀ b : ℝ, b ≤ 1 → dim E*b < σ →
      ∃ P : ℝ, 1 ≤ P ∧ Small μ p σ L T₀ b l P := by
  have hp' := zero_lt_one.trans hp
  obtain ⟨D,Z,hs⟩ := pick μ hp' hσ (cost μ p σ L T₀)
  refine ⟨unit μ p Z D,unit_pos' μ hs.pos _ _,?_⟩
  intro b hb hg
  obtain ⟨P,hP,hw⟩ := hs.forcing hp hb hg
  refine ⟨P,hP,?_⟩
  intro Ω K f u o R H F hu hi hR hH hf h₁ h₂ h₀
  have hA := cost_nn μ hp' σ (zero_le_one.trans hu.contrast) hT
  have he := hu.budgeted hp hσ hσ' hi hR hH h₁
  have hD : 4/(1-(1:ℝ)/2) ≤ D := by norm_num; linarith [hs.base]
  have h := hs.integrate hp hσ hσ' hb hg hA hR hH (hu.inside o R hi) he hu.meas hf
    le_rfl (by norm_num : (1:ℝ)/2 < 1) hD (hw R H F hR hH hf.nonneg h₂) h₀
  rwa [show (1:ℝ)/2*R = R/2 by ring] at h

#print axioms small_bound

end NonLocalLib.Application.E1.Osc
