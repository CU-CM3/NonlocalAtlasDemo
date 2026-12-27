module

public import NonLocalLib.Application.E4BoundGeometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Source control at arbitrary real order
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Bound
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A B C D Y d m Z N q : ℝ}
variable {i j : ℕ}

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {u w f v : X → ℝ}
variable {S T : Set X}

def layerCost (N p σ b : ℝ) := (1 - seriesRatio N p σ b)⁻¹

theorem layerCost_pos (hn : 0 < N) (hp : 1 < p) (hb : b ≤ 1) (hg : N*b < σ) :
    0 < layerCost N p σ b := inv_pos.mpr (sub_pos.mpr (series_lt hn hp hb hg))

theorem Source.sum [IsFiniteMeasure ν] (hf : Source ν b F f)
    (hn : 0 < N) (hp : 1 < p) (hb : b ≤ 1) (hg : N*b < σ)
    (hm : 0 < m) (hV : 0 < V) (hfm : Measurable f)
    (hv : Measurable v) (hw : Measurable w)
    (hw' : ∀ x, 0 ≤ w x) (hle : ∀ x, w x ≤ v x)
    (h : ∀ i, count ν v (levels V (jumpRatio N p σ) i) ≤ m * massRatio N ^ i) :
    Integrable (fun x => |f x| * w x) ν ∧
      (∫ x, |f x| * w x ∂ν) ≤ F * m^(1-b) * V * layerCost N p σ b := by
  have hL : Tendsto (fun i : ℕ => m * massRatio N ^ i) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (mass_pos _).le (mass_lt hn)).const_mul m
  have h₀ := hf.nonneg
  refine hf.sum_layers hfm hv hw hw' hle (levels_zero _ _)
    (levels_mono hV (jump_pos _ _ _)) hL h (by positivity) (series_pos _ _ _ _).le
    (series_lt hn hp hb hg) ?_
  intro i
  rw [levels_next, add_sub_cancel_left,← cost_at hm]
  have hj := jump_pos N p σ
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (count_nn _ _ _) (h i)
      (sub_nonneg.mpr hb)) h₀) (by positivity)

#print axioms Source.sum

end NonLocalLib.Application.E4.Bound
