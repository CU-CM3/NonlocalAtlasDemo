module

public import NonLocalLib.Application.E4ForceCaccioppoli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Returning a local oscillation estimate to the initial coordinates
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Force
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

open Gain

def Flat (μ : Measure E) (u : E → ℝ) (o : E) (r A : ℝ) :=
  ∃ c : ℝ, ∀ᵐ y ∂μ.restrict (ball o r), |u y-c| ≤ A

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] [NormedSpace ℝ E] in
theorem Flat.enlarge (h : Flat μ u o r A) (hh : A ≤ C) : Flat μ u o r C := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,hc.mono (fun _ h' => h'.trans hh)⟩

theorem restore (hR : 0 < R) (hH : 0 < H)
    (h : Flat μ (zoom u o hR H) 0 r A) : Flat μ u o (R*r) (A*H) := by
  have hm : Maps (chart o hR).symm μ μ ((R⁻¹)^(-dim E)) := by
    rw [chart_inv]
    exact jacobian _ _ _
  have he : (chart o hR).symm ⁻¹' ball (0:E) r = ball o (R*r) := by
    ext y
    obtain ⟨x,rfl⟩ := (chart o hR).surjective y
    have he' : chart o hR ⁻¹' ball o (R*r) = ball (0:E) r := by
      simpa only [chart_zero] using chart_ball o hR 0 r
    rw [mem_preimage,Homeomorph.symm_apply_apply,← he',mem_preimage]
  obtain ⟨c,hc⟩ := h
  refine ⟨c*H,?_⟩
  filter_upwards [(hm.restrict measurableSet_ball he).ae hc] with y hy
  rw [zoom,Homeomorph.apply_symm_apply] at hy
  have h₀ := mul_le_mul_of_nonneg_right hy hH.le
  refine le_trans (le_of_eq ?_) h₀
  rw [show u y-c*H = (u y/H-c)*H by rw [sub_mul,div_mul_cancel₀ _ hH.ne'],
    abs_mul,abs_of_pos hH]

end NonLocalLib.Application.E4.Force
