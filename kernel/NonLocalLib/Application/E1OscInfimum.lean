module

public import NonLocalLib.Application.E1OscTranslate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Optimization over all constants, including unattained infima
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

theorem Family.optimal (hc : Family μ p σ L θ α C)
    (hi : WithFirst μ p σ L D) (hD : 0 < D)
    (hu : Solution μ Ω p (dim E+σ) L K₀ 0 u)
    (hin : ball o (2*R) ⊆ Ω) (hR : 0 < R) (hr : 0 < r) (hr' : r ≤ R)
    (hx : x ∈ ball o r) (hy : y ∈ ball o r) :
    |precise μ u x-precise μ u y| ≤ factor θ α D * (r/R)^α * minimalCost μ p σ u o R := by
  have ht := hc.pos
  have h : 0 < factor θ α D * (r/R)^α := by unfold factor;positivity
  apply (div_le_iff₀' h).mp
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨k,rfl⟩
  exact (div_le_iff₀' h).mpr (hc.translated hi hD hu hin hR hr hr' hx hy k)

omit [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] in
theorem cap_max (hα : α < σ/p) (hp : 1 < p) (hs : 0 < σ) :
    α < σ / max 1 (p-1) :=
  hα.trans (div_lt_div_of_pos_left hs (zero_lt_one.trans_le (le_max_left _ _))
    (max_lt hp (by linarith)))

end NonLocalLib.Application.E1.Osc
