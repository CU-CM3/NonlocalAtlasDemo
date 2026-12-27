module

public import NonLocalLib.Application.F2HarmonicInterior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F2 · Interior Harnack inequality for the fractional Laplacian
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F2.Harmonic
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

open E2.Harnack E3Transfer
open scoped ContDiff Convolution Pointwise
variable {ψ κ : E → ℝ} {z₀ ξ : E}

variable {V₀ : ℕ → E → ℝ}
-- claim: F2-t5-1@1
/-- Theorem 5.1, in the weighted distributional setting of page 2.
Choose the ambient space with its fixed volume measure before the
constant. No global energy or prior interior continuity is required.
The supremum and infimum use the continuous representative of the
solution. For continuous input they apply directly to its given values. -/
theorem interior_harnack (μ : Measure E) [μ.IsAddHaarMeasure] (hs : s ∈ Ioo (0:ℝ) 1) :
    ∃ D > (0:ℝ), ∀ (u : E → ℝ) (o : E) (r : ℝ),
      0 < r → Measurable u → Integrable (weighted (dim E+2*s) u) μ →
      (∀ x, 0 ≤ u x) → Distribution μ (dim E+2*s) u (ball o r) →
      precise μ u =ᵐ[μ.restrict (ball o r)] u ∧ ContinuousOn (precise μ u) (ball o r) ∧
      sSup (precise μ u '' ball o (r/2)) ≤ D * sInf (precise μ u '' ball o (r/2)) ∧
      (ContinuousOn u (ball o r) →
        sSup (u '' ball o (r/2)) ≤ D * sInf (u '' ball o (r/2))) := by
  have hs₀ : 0 < 2*s := mul_pos two_pos hs.1
  have hs₁ : 2*s < 2 := mul_lt_of_lt_one_right two_pos hs.2
  obtain ⟨θ,α,C,hc⟩ := choose_family μ (by norm_num : (1:ℝ)<2) hs₀ hs₁ zero_le_one
  obtain ⟨D,hD,hd⟩ := uniform_band hc
  refine ⟨D,hD,?_⟩
  intro u o r hr hu hi hn h
  obtain ⟨V,hv⟩ := approximate hs₀ hs₁ hu hi hn h
  have he := hv.rep hc hD hd isOpen_ball
  have hb := hv.half hc hD hd hr
  refine ⟨he.equal,he.continuous,hb,?_⟩
  intro ht
  have hh := Measure.eqOn_open_of_ae_eq he.equal isOpen_ball he.continuous ht
  have h₀ : precise μ u '' ball o (r/2) = u '' ball o (r/2) :=
    Set.image_congr (hh.mono (ball_subset_ball (half_le_self hr.le)))
  rwa [h₀] at hb

#print axioms interior_harnack

end NonLocalLib.Application.F2.Harmonic
