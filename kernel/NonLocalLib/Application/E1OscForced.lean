module

public import NonLocalLib.Application.E1OscRadial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Finite interior supremum from the local weak equation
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

variable [Nontrivial E]

variable {θ α : ℝ}

variable {Q : ℝ≥0∞}

theorem local_side (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p)
    (hu : Solution μ Ω p (dim E+σ) L K₀ f u)
    (hin : ball o R ⊆ Ω) (hR : 0 < R) (hτ : 1/2 ≤ τ) (ht : τ < 1)
    (hb : b ≤ 1) (hg : dim E*b < σ)
    (hf : Source (μ.restrict (ball o R)) b F f) :
    ∃ H > (0:ℝ), ∀ᵐ x ∂μ.restrict (ball o (τ*R)), u x ≤ H := by
  have hp' := zero_lt_one.trans hp
  obtain ⟨D₀,Z,h₀⟩ := pick μ hp' hs (cost μ p σ L 1)
  let D := max D₀ (4/(1-τ))
  have hD : 4/(1-τ) ≤ D := le_max_right _ _
  have h := h₀.raise hp' (le_max_left D₀ _ : D₀ ≤ D)
  obtain ⟨P,_,hw⟩ := h.forcing hp hb hg
  have hj : 0 < unit μ p Z D * R^(dim E) := mul_pos (unit_pos' μ h.pos p Z) (by positivity)
  have h₁ := tendsto_rpow_atTop (sub_pos.mpr hp)
  obtain ⟨H,hH,htail,hF,hJ⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((h₁.eventually (eventually_ge_atTop (R^σ * outer μ p σ u o (R/2)))).and
    ((h₁.eventually (eventually_ge_atTop (P*R^(σ-dim E*b)*F))).and
    ((tendsto_rpow_atTop hp').eventually (eventually_ge_atTop
      (moment μ (ball o R) p 0 u / (unit μ p Z D * R^(dim E)))))))).exists
  have he := hu.budgeted hp hs hs' hin hR hH (T₀ := 1) (by simpa using htail)
  exact ⟨H,hH,h.integrate hp hs hs' hb hg
    (cost_nn μ hp' σ (zero_le_one.trans hu.contrast) zero_le_one) hR hH
    (hu.inside o R hin) he hu.meas hf hτ ht hD
    (hw R H F hR hH hf.nonneg hF) ((div_le_iff₀' hj).mp hJ)⟩

end NonLocalLib.Application.E1.Osc
