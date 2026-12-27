module

public import NonLocalLib.Application.E1OscBoundary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Compact containment and the data on the enlarged ball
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

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem larger_radius (hΩ : IsOpen Ω) (hR : 0 < R) (hi : closedBall o R ⊆ Ω) :
    ∃ r : ℝ, r/2 ≤ R ∧ R < r ∧ closedBall o r ⊆ Ω := by
  obtain ⟨δ,hδ,h⟩ := (isCompact_closedBall o R).exists_thickening_subset_open hΩ hi
  rw [thickening_closedBall hδ hR.le] at h
  refine ⟨R+min R (δ/2),?_,lt_add_of_pos_right _ (lt_min hR (half_pos hδ)),?_⟩
  · linarith [min_le_left R (δ/2)]
  exact (closedBall_subset_ball (by linarith [min_le_right R (δ/2)] : R+min R (δ/2) < δ+R)).trans h

theorem LocalWeak.bounded (hu : LocalWeak μ Ω p (dim E+σ) Q f u)
    (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p)
    (hq : Allowed (dim E) σ Q) (hΩ : IsOpen Ω) (hR : 0 < R) (hi : closedBall o R ⊆ Ω) :
    eLpNorm u ∞ (μ.restrict (ball o R)) ≠ ∞ ∧
      ∀ᵐ x ∂μ.restrict (ball o R), |u x| ≤ normOn μ u o R ∞ := by
  obtain ⟨r,hr,hr',hin⟩ := larger_radius hΩ hR hi
  have hr₀ := hR.trans hr'
  obtain ⟨h₁,h₂⟩ := hq.bounds dim_pos hs
  let _ := finite_ball μ o r
  exact local_sup hp hs hs' (hu.inner (add_nonneg dim_pos.le hs.le) hr₀ hin)
    (Subset.refl _) hr₀ hr hr' (reciprocal_le h₁) h₂ (source_of_lp h₁ (hu.data o r hr₀ hin))

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem enlarged (hΩ : IsOpen Ω) (hproper : Ω ≠ univ) (hR : 0 < R)
    (hi : closedBall o R ⊆ Ω) :
    0 < clearance o R Ω / 2 ∧ closedBall o (R+clearance o R Ω / 2) ⊆ Ω := by
  have hd := clear_pos hΩ hproper hR hi
  refine ⟨half_pos hd,(closedBall_subset_ball (add_lt_add_right (half_lt_self hd) _)).trans ?_⟩
  exact inner_ball hΩ hR (hi (mem_closedBall_self hR.le)) hd

end NonLocalLib.Application.E1.Osc
