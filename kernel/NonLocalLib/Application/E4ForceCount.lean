module

public import NonLocalLib.Application.E4ForceSmall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Mass transfer between consecutive truncation levels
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
def mass (μ : Measure E) (B : Set E) (w : E → ℝ) (t : ℝ) := μ.real (active B w t)

omit [NormedAddCommGroup E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [μ.IsAddHaarMeasure] in
theorem active_finite (hB : μ B ≠ ∞) (w : E → ℝ) (t : ℝ) : μ (active B w t) ≠ ∞ :=
  ne_top_of_le_ne_top hB (measure_mono inter_subset_left)

omit [NormedAddCommGroup E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [μ.IsAddHaarMeasure] in
theorem mass_mono (μ : Measure E) (hB : μ B ≠ ∞) (w : E → ℝ) (ht : t ≤ k) :
    mass μ B w k ≤ mass μ B w t := by
  refine measureReal_mono (fun x hx => ?_) (active_finite hB w t)
  exact ⟨hx.1,ht.trans_lt hx.2⟩

omit [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem mass_step (hB : MeasurableSet B) (hB' : μ B ≠ ∞) (hw : Measurable w)
    (ht : 0 ≤ t) (hd : 0 < d) (hh : Space μ p a (piece B t d w)) :
    mass μ B w (t+d)*d^p ≤ ∫ x, pth p (piece B t d w) x ∂μ := by
  have hm := active_meas hB hw (t+d)
  have hi : Integrable ((active B w (t+d)).indicator (fun _ => d^p)) μ :=
    (integrableOn_const (active_finite hB' _ _)).integrable_indicator hm
  unfold mass
  rw [← smul_eq_mul,← setIntegral_const,← integral_indicator hm]
  apply integral_mono hi hh.finite
  intro x
  by_cases hx : x ∈ active B w (t+d)
  · have hl : t+d < |w x| := hx.2
    simp only [indicator_of_mem hx,piece,indicator_of_mem hx.1,sat,sat_full ht hd hl,le_refl]
  rw [indicator_of_notMem hx]
  exact rpow_nonneg (abs_nonneg _) _

theorem advance (hp : 0 < p) (hs : 0 < σ) (hR : 0 < R) (ht : 0 ≤ t) (hd : 0 < d)
    (hB : MeasurableSet B) (hB' : μ B ≠ ∞) (hw : Measurable w)
    (hh : Space μ p (dim E+σ) (piece B t d w))
    (hm : mass μ B w t ≤ capacity μ R) :
    mass μ B w (t+d)*d^p ≤ R^σ * (rowFactor μ * amount μ p σ (piece B t d w)) :=
  (mass_step hB hB' hw ht hd hh).trans (small_support hp hs hR (active_meas hB hw t)
    (active_finite hB' _ _) hh (fun _ => piece_off hd) hm)

end NonLocalLib.Application.E4.Force
