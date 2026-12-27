module

public import NonLocalLib.Application.E1OscMeanPower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Oscillation and integral excess of fractional harmonic functions
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Osc
open NonLocalLib.Application.E1.Osc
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

-- claim: E4-t3-1@1
/-- Theorem 3.1, both (3.1) and (3.2), with the tail at R/2. The two
constants are chosen before the domain, the solution, the ball and its
subscale. The data outside the domain can be arbitrary in the solution
class. No global Sobolev norm of the solution is assumed. -/
theorem harmonic (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p)
    (hs : s ∈ Ioo (0:ℝ) 1) :
    ∃ α C D : ℝ, 0 < α ∧ 0 < C ∧ 0 < D ∧
      ∀ (Ω Ω' : Set E) (u : E → ℝ), IsOpen Ω →
        Dirichlet μ Ω Ω' p (dim E+s*p) 0 u →
        precise μ u =ᵐ[μ.restrict Ω] u ∧ ContinuousOn (precise μ u) Ω ∧
        ∀ (o : E) (R r : ℝ), 0 < R → ball o (2*R) ⊆ Ω → 0 < r → r ≤ R →
        (∀ x ∈ ball o r, ∀ y ∈ ball o r, |precise μ u x-precise μ u y| ≤
          C*(r/R)^α*(average μ p u o (2*R)+tailSize μ p (s*p) u o (R/2))) ∧
        Integrable (fun x => |u x-ballMean μ u o r|^p) (μ.restrict (ball o r)) ∧
        (∫ x in ball o r, |u x-ballMean μ u o r|^p ∂μ) ≤
          D*r^(dim E)*(r/R)^(α*p)*
            ((∫ y in ball o (2*R), |u y|^p ∂μ) / μ.real (ball o (2*R))+
             tailSize μ p (s*p) u o (R/2)^p) := by
  have h := zero_lt_one.trans hp
  have hs₀ := mul_pos hs.1 h
  have hs₁ := mul_lt_of_lt_one_left h hs.2
  obtain ⟨θ,α,C,hc⟩ := choose_family μ hp hs₀ hs₁ zero_le_one
  have ht := hc.pos
  have hC := hc.const_pos
  have hk : 0 < E1.Osc.factor θ α C := by unfold E1.Osc.factor;positivity
  have hv := unit_pos μ
  refine ⟨α,_,powerCost μ p (E1.Osc.factor θ α C),hc.power,hk,by unfold powerCost;positivity,?_⟩
  intro Ω Ω' u hΩ hu
  obtain ⟨he,ht,_⟩ := hc.representative (around_dirichlet hp hs₀ hu hΩ)
  refine ⟨he,ht,?_⟩
  intro o R r hR hin hr hr'
  have h₀ := from_dirichlet hp (add_nonneg (Nat.cast_nonneg _) hs₀.le) hu hin
  have hi : ball o r ⊆ ball o (2*R) := ball_subset_ball (by linarith)
  have hd := fun x (hx : x ∈ ball o r) y (hy : y ∈ ball o r) =>
    hc.decay h₀ (Subset.refl _) hR hr hr' le_rfl (half_le_self hR.le) hx hy
  obtain ⟨hi',hm⟩ := excess hp hr (h₀.inside o r hi)
    (ae_mono (Measure.restrict_mono (hi.trans hin) le_rfl) he) hd
  exact ⟨hd,hi',mean_decay h hr hR hk (tail_nn μ p (s*p) u o (half_pos hR)) hm⟩

#print axioms harmonic

end NonLocalLib.Application.E4.Osc
