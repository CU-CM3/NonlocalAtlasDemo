module

public import NonLocalLib.Application.E4ForceCompose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Support and admissibility in the replacement ball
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
def active (B : Set E) (w : E → ℝ) (t : ℝ) := B ∩ {x | t < |w x|}

def piece (B : Set E) (t d : ℝ) (w : E → ℝ) := B.indicator (sat t d w)

omit [NormedAddCommGroup E] [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem active_meas (hB : MeasurableSet B) (hw : Measurable w) (t : ℝ) :
    MeasurableSet (active B w t) :=
  hB.inter (measurableSet_lt measurable_const (continuous_abs.measurable.comp hw))

omit [NormedAddCommGroup E] [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E]
    [MeasurableSpace E] in
theorem piece_off (hd : 0 < d) (hx : x ∉ active B w t) : piece B t d w x = 0 := by
  by_cases hi : x ∈ B
  · have h : |w x| ≤ t := not_lt.mp (fun h => hx ⟨hi,h⟩)
    rw [piece,indicator_of_mem hi,sat,sat_zero hd h]
  exact indicator_of_notMem hi _

omit [NormedAddCommGroup E] [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E]
    [MeasurableSpace E] in
theorem piece_cap (hd : 0 < d) (x : E) (B : Set E) (t : ℝ) (w : E → ℝ) :
    |piece B t d w x| ≤ d := by
  by_cases hx : x ∈ B
  · rw [piece,indicator_of_mem hx]
    exact sat_top hd _ _
  rw [piece,indicator_of_notMem hx,abs_zero]
  exact hd.le

theorem piece_space (hB : MeasurableSet B) (hp : 0 < p) (ht : 0 ≤ t) (hd : 0 < d)
    (hw : Space μ p a w) (he : ∀ᵐ x ∂μ, x ∉ B → w x = 0) :
    E1Admissible.Admissible μ B p a 0 (piece B t d w) ∧
      piece B t d w =ᵐ[μ] sat t d w := by
  have hh : piece B t d w =ᵐ[μ] sat t d w := by
    filter_upwards [he] with x hx
    by_cases hi : x ∈ B
    · exact indicator_of_mem hi _
    rw [piece,indicator_of_notMem hi,sat,hx hi,sat_zero hd (by simpa using ht)]
  refine ⟨⟨change_ae (sat_space hp ht hd hw) ((sat_meas hw.measurable t d).indicator hB)
    hh.symm,?_⟩,hh⟩
  exact Eventually.of_forall (fun _ hx => indicator_of_notMem hx _)

omit [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem piece_support (o : E) (r t d : ℝ) (w : E → ℝ) :
    tsupport (piece (ball o r) t d w) ⊆ closedBall o r := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  exact ball_subset_closedBall (show x ∈ ball o r from by
    by_contra h; exact hx (indicator_of_notMem h _))

end NonLocalLib.Application.E4.Force
