module

public import NonLocalLib.Application.E1OscIterate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Point values selected from essential ranges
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

def caps (μ : Measure E) (u : E → ℝ) (x : E) :=
  { t : ℝ | ∃ r > (0:ℝ), ∀ᵐ y ∂μ.restrict (ball x r), u y ≤ t }

/-- Independent of the choice of balls and of changes to u on a null set. -/
def precise (μ : Measure E) (u : E → ℝ) (x : E) := sInf (caps μ u x)

omit [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem pair_at (μ : Measure E) [μ.IsAddHaarMeasure] (hr : 0 < r)
    (hu : ∀ᵐ y ∂μ.restrict (ball x r), A ≤ u y)
    (hv : ∀ᵐ y ∂μ.restrict (ball x r), u y ≤ C) : A ≤ C := by
  by_contra! h
  have he : ∀ᵐ _ ∂μ.restrict (ball x r), False :=
    (hu.and hv).mono fun _ hv' => (not_le.mpr h) (hv'.1.trans hv'.2)
  rw [ae_iff] at he
  have hz : μ (ball x r) = 0 := by simpa using he
  exact (measure_ball_pos μ x hr).ne' hz

theorem point_value (h : ∀ᵐ y ∂μ.restrict (ball o R), |u y-c| ≤ A)
    (hx : x ∈ ball o R) : |precise μ u x-c| ≤ A := by
  obtain ⟨r,hr,hi⟩ := Metric.isOpen_iff.mp isOpen_ball x hx
  have h₀ : ∀ᵐ y ∂μ.restrict (ball x r), |u y-c| ≤ A := ae_mono (Measure.restrict_mono hi le_rfl) h
  have h₁ : c+A ∈ caps μ u x :=
    ⟨r,hr,h₀.mono fun y hy => by linarith only [(abs_le.mp hy).2]⟩
  have h₂ : c-A ∈ lowerBounds (caps μ u x) := by
    rintro t ⟨s,hs,hh⟩
    have h₃ : ball x (min r s) ⊆ ball x r := ball_subset_ball (min_le_left _ _)
    have h₄ : ball x (min r s) ⊆ ball x s := ball_subset_ball (min_le_right _ _)
    exact pair_at μ (lt_min hr hs) (ae_mono (Measure.restrict_mono h₃ le_rfl)
      (h₀.mono fun y hy => by linarith only [(abs_le.mp hy).1]))
      (ae_mono (Measure.restrict_mono h₄ le_rfl) hh)
  have h₃ := le_csInf (show (caps μ u x).Nonempty from ⟨_,h₁⟩) h₂
  have h₄ := csInf_le (show BddBelow (caps μ u x) from ⟨_,h₂⟩) h₁
  unfold precise
  rw [abs_le];constructor <;> linarith

theorem RangeAt.points (h : RangeAt μ u o R A) (hx : x ∈ ball o R) (hy : y ∈ ball o R) :
    |precise μ u x-precise μ u y| ≤ 2*A := by
  obtain ⟨c,hc⟩ := h
  have h₁ := abs_le.mp (point_value hc hx)
  have h₂ := abs_le.mp (point_value hc hy)
  rw [abs_le];constructor <;> linarith

end NonLocalLib.Application.E1.Osc
