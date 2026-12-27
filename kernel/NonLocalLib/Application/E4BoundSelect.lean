module

public import NonLocalLib.Application.E4BoundEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Choosing the scale constants before the data and radius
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

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

def width (R d Z : ℝ) := R / d^Z

def height (H d : ℝ) := H / d^2

def target (μ : Measure E) (p R H Z d : ℝ) :=
  capacity μ (width R d Z) * (H/d)^p

def weightCost (μ : Measure E) (p σ b : ℝ) :=
  4 * rowFactor μ * sourceCoeff p * layerCost (dim E) p σ b

structure Works (μ : Measure E) (p σ b τ Z d : ℝ) : Prop where
  scale : 1 ≤ d
  bulk : 4 * rowFactor μ * priceCoeff μ p σ τ * d^(stretch (dim E) p σ+p) ≤
    massRatio (dim E) * (d^Z)^σ
  load : weightCost μ p σ b * (d^2)^(p-1) ≤
    ((unitVol μ / 2)^b * massRatio (dim E)) * (d^Z)^(σ-dim E*b)
  step : massRatio (dim E) * ((2:ℝ)^Z)^(dim E) * 2^p ≤ d^p

theorem eventually_powers (h : a < b) (hB : 0 < K) (A : ℝ) :
    ∀ᶠ d : ℝ in atTop, A*d^a ≤ K*d^b := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr h)).eventually (eventually_ge_atTop (A/K))] with d hd he
  rw [rpow_sub hd,div_le_div_iff₀ hB (rpow_pos_of_pos hd _)] at he
  exact he.trans_eq (mul_comm _ _)

theorem select_constants [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p)
    (hs : 0 < σ) (hg : dim E*b < σ) :
    ∃ Z ≥ 1, ∃ D ≥ (4:ℝ)/(1-τ), 2 ≤ D ∧ ∀ d, D ≤ d → Works μ p σ b τ Z d := by
  have he := sub_pos.mpr hg
  let c := stretch (dim E) p σ+p
  obtain ⟨Z,hZ,h₁,h₂⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_gt_atTop (c/σ)).and (eventually_gt_atTop (2*(p-1)/(σ-dim E*b))))).exists
  have h₃ := eventually_powers ((div_lt_iff₀ hs).mp h₁) (mass_pos (dim E))
    (4 * rowFactor μ * priceCoeff μ p σ τ)
  have hv := unit_pos μ
  have h₄ := eventually_powers ((div_lt_iff₀ he).mp h₂)
    (mul_pos (rpow_pos_of_pos (half_pos hv) b) (mass_pos (dim E))) (weightCost μ p σ b)
  have h₅ := (tendsto_rpow_atTop (zero_lt_one.trans hp)).eventually
    (eventually_ge_atTop (massRatio (dim E) * ((2:ℝ)^Z)^(dim E) * 2^p))
  obtain ⟨D,hD⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (4/(1-τ))).and ((eventually_ge_atTop (2:ℝ)).and
      (h₃.and (h₄.and h₅))))
  have h₀ := hD D le_rfl
  refine ⟨Z,hZ,D,h₀.1,h₀.2.1,?_⟩
  intro d hd
  obtain ⟨_,hd',h₆,h₇,h₈⟩ := hD d hd
  have hd₁ := one_lt_two.trans_le hd'
  have hd₂ := zero_le_one.trans hd₁.le
  rw [Real.rpow_mul hd₂ Z σ] at h₆
  rw [Real.rpow_mul hd₂,Real.rpow_two,Real.rpow_mul hd₂ Z] at h₇
  exact ⟨hd₁.le,h₆,h₇,h₈⟩

end NonLocalLib.Application.E4.Bound
