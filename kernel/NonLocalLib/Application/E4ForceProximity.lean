module

public import NonLocalLib.Application.E4ForceTestGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Strong comparison with the harmonic replacement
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

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}
omit [Nontrivial E] in
theorem Replacement.levels (h : Replacement μ p (dim E+σ) B w v)
    (hp : 2 ≤ p) (hB : MeasurableSet B) (hB' : μ B ≠ ∞)
    (hw : Space μ p (dim E+σ) w) (hf : Residual μ p (dim E+σ) b F G B w) :
    Levels μ p σ b F G B (w-v) := by
  have hp' : 1 < p := by linarith
  have hdif : Space μ p (dim E+σ) (w-v) := by
    have hh : E1Variation.line w v (-1) = w-v := by
      funext x; simp [E1Variation.line,sub_eq_add_neg]
    rw [← hh]
    exact E1Variation.line_mem hp' hw h.inside _
  refine ⟨hB,hB',hdif.measurable,?_⟩
  intro t d ht hd
  have hz : ∀ᵐ x ∂μ, x ∉ B → (w-v) x = 0 := by
    filter_upwards [h.agree] with x hx
    intro he
    simp only [Pi.sub_apply,hx he,sub_self]
  obtain ⟨hη,he⟩ := piece_space hB (zero_lt_one.trans hp') ht hd hdif hz
  have hh := hf _ (active B (w-v) t) d hη.1 (active_meas hB hdif.measurable t)
    inter_subset_left hd (fun _ => piece_off hd) (fun _ => piece_cap hd _ _ _ _)
  refine ⟨hη.1,(h.energy hp hw hη he).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (steep_pos p).le

theorem Replacement.close (h : Replacement μ p (dim E+σ) (ball o r) w v)
    (hp : 2 ≤ p) (hs : 0 < σ) (hd : 0 < δ) (hr : 0 < r)
    (hR : 2*r ≤ R) (hl : 0 < L) (hj : Jump μ p L)
    (hw : Space μ p (dim E+σ) w) (hf : Residual μ p (dim E+σ) b F G (ball o r) w)
    (hb : Budget p σ (dim E) b δ R F G A) :
    ∀ᵐ x ∂μ.restrict (ball o r), |w x-v x| ≤ allowanceAt L δ*A*r^δ :=
  (h.levels hp measurableSet_ball measure_ball_lt_top.ne hw hf).bound hb
    (by linarith) hs hd hr hR hl hj

#print axioms Replacement.close

end NonLocalLib.Application.E4.Force
