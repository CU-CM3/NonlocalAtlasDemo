module

public import NonLocalLib.Application.E4GainStart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Higher moments for the second translation difference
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
def Twice (μ : Measure E) (p s q D r g C : ℝ) : Prop :=
  ∀ {u : E → ℝ}, Normal μ p (s*p) u → ∀ {ξ : E}, ξ ≠ 0 → ‖ξ‖ < g →
    Mass (μ.restrict (ball (0:E) r)) (fun x => |diff (diff u ξ) ξ x|^q) (C*‖ξ‖^D)

theorem second (h : Progress μ p s q D) (hp : 2 ≤ p) (hs : 0 < s) (hs' : s < 1)
    (hr : 1/2 < r) (hr' : r < 1) (hβ : 1 ≤ β) (he : p-2+β = q)
    (hD : d ≤ D/q*β+s*p) :
    ∃ g C, 0 < g ∧ r+2*g < 1 ∧ 0 ≤ C ∧ Twice μ p s (q+1) d r g C := by
  let g := (1-r)/8
  let b := r+3*g
  let R := r+4*g
  have hg : 0 < g := by unfold g;linarith
  have hg' : r+5*g < 1 := by unfold g;linarith
  obtain ⟨C,hC⟩ := h (show 1/2 < R by unfold R;linarith) (by unfold R;linarith)
  let M := budget μ p s q b R g C
  have hA := avgPrice_pos μ (q+1) (s*p)
  have hq := hC.positive
  refine ⟨g,avgPrice μ (q+1) (s*p)*|M|,hg,by linarith,by positivity,?_⟩
  intro u hu ξ hξ hi
  have hb : r+‖ξ‖ ≤ b-2*g := by unfold b;linarith
  have h₁ := hC.energy hp hs hs' hg (show g ≤ b by unfold b;linarith)
    (by unfold b;linarith) hβ he hu hξ (by unfold b R;linarith) (by unfold R;linarith)
  have hp' : 0 < p := by linarith
  have ha : 0 ≤ dim E+s*p := add_nonneg (Nat.cast_nonneg _) (by positivity)
  have h₂ := average (show 0 < q+1 by positivity) ha hξ hb
    (diff_meas hu.inside.measurable _) h₁
  refine h₂.raise ?_
  rw [← mul_assoc, mul_assoc _ (‖ξ‖^_), ← rpow_add (norm_pos_iff.mpr hξ)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self M) hA.le)
    (rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hξ) (by linarith) hD)
    (by positivity) (by positivity)

end NonLocalLib.Application.E4.Gain
