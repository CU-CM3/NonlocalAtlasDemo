module

public import NonLocalLib.Application.E1OscIntegrableBand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Shift the range without shifting the global Sobolev space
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

omit [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [μ.IsAddHaarMeasure] [Nontrivial E] in
theorem RangeAt.undo (h : RangeAt μ (fun x => u x-k) o r A) : RangeAt μ u o r A := by
  obtain ⟨c,hc⟩ := h
  refine ⟨k+c,?_⟩
  filter_upwards [hc] with x hx
  rwa [← sub_sub]

def shiftedCost (μ : Measure E) (p σ : ℝ) (u : E → ℝ) (o : E) (R k : ℝ) :=
  firstMean μ (fun x => u x-k) o (2*R) + tailSize μ p σ (fun x => u x-k) o (R/2)

def minimalCost (μ : Measure E) (p σ : ℝ) (u : E → ℝ) (o : E) (R : ℝ) :=
  sInf (Set.range (shiftedCost μ p σ u o R))

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [Nontrivial E] in
theorem shifted_nn (μ : Measure E) (p σ : ℝ) (u : E → ℝ) (o : E) (hR : 0 < R) (k : ℝ) :
    0 ≤ shiftedCost μ p σ u o R k :=
  add_nonneg (first_nn _ _ _ _) (tail_nn _ _ _ _ _ (half_pos hR))

theorem Family.translated (hc : Family μ p σ L θ α C)
    (hi : WithFirst μ p σ L D) (hD : 0 < D)
    (hu : Solution μ Ω p (dim E+σ) L K₀ 0 u)
    (hin : ball o (2*R) ⊆ Ω) (hR : 0 < R) (hr : 0 < r) (hr' : r ≤ R)
    (hx : x ∈ ball o r) (hy : y ∈ ball o r) (k : ℝ) :
    |precise μ u x-precise μ u y| ≤ factor θ α D * (r/R)^α * shiftedCost μ p σ u o R k := by
  have hg : Integrable (gain p (dim E+σ)) μ :=
    gain_int μ (lt_add_of_pos_right _ hc.order) (add_lt_add_right hc.upper _)
  have hv := hu.shift hc.exp hg k
  obtain ⟨_,_,h⟩ := hc.zero
  have hin' : ball o R ⊆ Ω := (ball_subset_ball (by linarith : R ≤ 2*R)).trans hin
  have he := remove_height (mul_nonneg hD.le (shifted_nn μ p σ u o hR k))
    (Y := |precise μ u x-precise μ u y|) (K := 2*θ^(-α)*(r/R)^α)
  refine le_trans (he ?_) (le_of_eq (by unfold factor;ring))
  intro H hH h₀
  have hB := hi Ω K₀ _ o R H hv hin hR hH h₀
  have h₁ := hB.both h hc.pos hc.contraction hc.power hc.cap hc.exp hc.order hc.upper hv
    hin' hR hH hr hr'
  exact (h₁.undo.points hx hy).trans_eq (by ring)

end NonLocalLib.Application.E1.Osc
