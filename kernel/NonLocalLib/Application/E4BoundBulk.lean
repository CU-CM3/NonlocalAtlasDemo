module

public import NonLocalLib.Application.E4BoundFold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Absorbing the local and exterior moment costs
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

omit [BorelSpace E] in
theorem Works.bulk_bound (hw : Works μ p σ b τ Z d) (hp : 0 < p) (hτ : 0 < τ)
    (hR : 0 < R) (hH : 0 < H) (hJ : A ≤ target μ p R H Z d) :
    4*(width R d Z ^ σ * (rowFactor μ * (baseCost μ p σ τ d R * A))) ≤
      budget μ p (width R d Z) (height H d) := by
  have hd := zero_lt_one.trans_le hw.scale
  have hm := capacity_pos μ (width_pos hR hd Z)
  have hv := rowFactor_pos μ
  have hw' := width_pos hR hd Z
  have hn := price_nn μ hp σ hτ
  have ht : (d^2)^p = (d^p)^2 := by
    rw [← rpow_natCast_mul hd.le,mul_comm, rpow_mul_natCast hd.le]
  have hb := hw.bulk
  rw [rpow_add hd] at hb
  have hs : width R d Z ^ σ = R^σ/(d^Z)^σ :=
    div_rpow hR.le (by positivity) _
  have hu : 0 ≤ baseCost μ p σ τ d R := by unfold baseCost; positivity
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hJ hu) hv.le) (rpow_nonneg hw'.le σ)) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [target,baseCost,budget,height,div_rpow hH.le hd.le,div_rpow hH.le (by positivity),
    ht,hs,rpow_neg hR.le]
  field_simp
  linarith only [hb]

end NonLocalLib.Application.E4.Bound
