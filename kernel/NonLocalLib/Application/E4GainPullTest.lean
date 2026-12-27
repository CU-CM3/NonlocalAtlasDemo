module

public import NonLocalLib.Application.E4GainJacobian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Transporting arbitrary compact energy tests
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Gain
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

open E1.Osc E3.Excess
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open NonLocalLib.Kernel.ImplicitFlow
variable {ξ z₀ y₀ x₀ : E} {ψ κ : E → ℝ} {b₁ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

omit [Nontrivial E]
theorem flux_scale (hH : 0 < H) (p x y : ℝ) :
    flux p (x/H) (y/H) = flux p x y / H^(p-1) := by
  have h (t : ℝ) : clip (t/H) = clip t / H := by
    rw [clip,clip,← max_div_div_right hH.le,zero_div]
  simp only [flux,← sub_div,h,div_rpow (nonneg _) hH.le]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem zoom_action (hH : 0 < H) (o : E) (hR : 0 < R) (u η : E → ℝ) (p a : ℝ) :
    action p a (zoom u o hR H) η =
      fun z => R^a/H^(p-1)*action p a u (η ∘ (chart o hR).symm)
        (Prod.map (chart o hR) (chart o hR) z) := by
  funext z
  simp only [action,test,kernel,gradient,zoom,flux_scale hH,Prod.map_fst,Prod.map_snd,
    Function.comp_apply,Homeomorph.symm_apply_apply]
  rw [chart_rad o hR a z.1 z.2]
  ring

theorem back_test (hR : 0 < R) (hη : Space μ p a η)
    (hc : HasCompactSupport η) (ht : tsupport η ⊆ ball (0:E) 1) (o : E) :
    let ψ := η ∘ (chart o hR).symm
    Space μ p a ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ ball o R := by
  refine ⟨?_,hc.comp_homeomorph _,?_⟩
  · have hi := zoom_space hη (inv_pos.mpr hR) zero_lt_one
      (jacobian μ (R⁻¹ • -o) (inv_pos.mpr hR))
    unfold zoom at hi
    simpa only [chart_inv,div_one,Function.comp_def] using hi
  rw [tsupport_comp_eq_preimage]
  intro x hx
  have h₀ : (chart o hR).symm x ∈ ball (0:E) 1 := ht hx
  rw [← chart_one o hR,mem_preimage,Homeomorph.apply_symm_apply] at h₀
  exact h₀

end NonLocalLib.Application.E4.Gain
