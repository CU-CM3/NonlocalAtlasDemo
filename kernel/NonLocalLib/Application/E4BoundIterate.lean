module

public import NonLocalLib.Application.E4BoundLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Iteration from a sufficiently high initial level
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Bound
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

theorem upper_from_initial [Nontrivial E] (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p)
    (hb : b ≤ 1) (hg : dim E*b < σ)
    (hD : 2 ≤ D) (hD' : 4/(1-τ) ≤ D) (hZ : 1 ≤ Z)
    (hscl : ∀ d, D ≤ d → Works μ p σ b τ Z d)
    (hR : 0 < R) (hτ : 0 < τ) (hτ' : τ < 1) (hin : ball o R ⊆ Ω)
    (hu : Dirichlet μ Ω Ω' p (dim E+σ) f u)
    (hf : Source (μ.restrict (ball o R)) b F f)
    (hH : 0 < H) (hT : tailSize μ p σ u o (τ*R) ≤ H) (hF : R^(σ-dim E*b)*F ≤ H^(p-1))
    (h₀ : moment μ (ball o (rad τ R D)) p (floorAt H D) u ≤ target μ p R H Z D) :
    ∀ᵐ x ∂μ.restrict (ball o (τ*R)), u x ≤ H := by
  have hD₀ := one_le_two.trans hD
  have hD₁ := zero_lt_one.trans_le hD₀
  have hp' := zero_lt_one.trans hp
  have hr (i : ℕ) : rad τ R (scale D i) ≤ R :=
    rad_le hτ' hR (hD₁.trans_le (scale_ge hD₁ i)) (hD'.trans (scale_ge hD₁ i))
  have hl (i : ℕ) := rad_inner hR (hD₁.trans_le (scale_ge hD₁ i)) τ
  have hk (i : ℕ) := floor_nn hH (hD.trans (scale_ge hD₁ i))
  have h (i : ℕ) : moment μ (ball o (rad τ R (scale D i))) p (floorAt H (scale D i)) u ≤
      target μ p R H Z (scale D i) := by
    induction i with
    | zero => simpa [scale] using h₀
    | succ i ih =>
      rw [scale_next,rad_next]
      exact main_step hp hs hs' hb hg (hscl _ (scale_ge hD₁ i)) hZ (hk i) hH hR (hr i)
        hτ (hl i) (floor_next H _) hin hu hT hf hF ih
  have hu' := restrict_space hu.localSpace (hin.trans hu.incl)
  apply from_zero hp' hH.le (restrict_space hu' (ball_subset_ball ((hl 0).trans (hr 0))))
  refine to_zero μ hp' hR hD₀ hH hZ (fun i => le_trans ?_ (h i))
  exact submoment hp' (hk i) (floor_le hH (hD₁.trans_le (scale_ge hD₁ i)))
    (ball_subset_ball (hl i)) (restrict_space hu' (ball_subset_ball (hr i)))

#print axioms upper_from_initial

end NonLocalLib.Application.E4.Bound
