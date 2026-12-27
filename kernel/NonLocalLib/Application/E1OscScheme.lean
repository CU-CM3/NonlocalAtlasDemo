module

public import NonLocalLib.Application.E1OscFactor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · The starting scale can be fixed before q is specified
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

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

structure Scheme (μ : Measure E) (p σ A D Z : ℝ) : Prop where
  base : 8 ≤ D
  power : 1 ≤ Z
  bulk : ∀ d, D ≤ d → 4 * rowFactor μ * A * d^(stretch (dim E) p σ+p) ≤
    massRatio (dim E) * (d^Z)^σ
  step : massRatio (dim E) * ((2:ℝ)^Z)^(dim E) * 2^p ≤ D^p

theorem Scheme.one (hs : Scheme μ p σ A D Z) : 1 ≤ D :=
  le_trans (by norm_num : (1:ℝ) ≤ 8) hs.base

theorem Scheme.pos (hs : Scheme μ p σ A D Z) : 0 < D := zero_lt_one.trans_le hs.one

theorem Scheme.at (hs : Scheme μ p σ A D Z) (i : ℕ) : 1 ≤ scale D i :=
  hs.one.trans (scale_ge hs.pos i)

theorem pick (μ : Measure E) (hp : 0 < p) (hs : 0 < σ) (A : ℝ) :
    ∃ D Z, Scheme μ p σ A D Z := by
  let c := stretch (dim E) p σ+p
  obtain ⟨Z,hZ,h⟩ := ((eventually_ge_atTop (1:ℝ)).and (eventually_gt_atTop (c/σ))).exists
  have he := eventually_powers ((div_lt_iff₀ hs).mp h) (mass_pos (dim E))
    (4 * rowFactor μ * A)
  have h₂ := (tendsto_rpow_atTop hp).eventually
    (eventually_ge_atTop (massRatio (dim E) * ((2:ℝ)^Z)^(dim E) * 2^p))
  obtain ⟨D,hD⟩ := eventually_atTop.mp ((eventually_ge_atTop (8:ℝ)).and (he.and h₂))
  refine ⟨D,Z,(hD D le_rfl).1,hZ,?_,(hD D le_rfl).2.2⟩
  intro d hd
  have hh := hD d hd
  have h₀ : 0 ≤ d := (by norm_num : (0:ℝ) ≤ 8).trans hh.1
  rw [← rpow_mul h₀]
  exact hh.2.1

def gap (_μ : Measure E) (p Z D R : ℝ) (i : ℕ) := R / den (dim E) p Z D i

def goal (μ : Measure E) (p Z D R H : ℝ) (i : ℕ) :=
  capacity μ (gap μ p Z D R i) * (H/scale D i)^p

def unit (μ : Measure E) (p Z D : ℝ) :=
  unitVol μ / 2 / (((D^Z)^(dim E))*D^p)

end NonLocalLib.Application.E1.Osc
