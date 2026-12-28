module

public import NonLocalLib.Application.G8BarrierCompare
public import NonLocalLib.Application.G8VoidsBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower bound on the capped singular weight in a half-bandwidth ball
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Barrier
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open Voids
variable {E ι : Type*} [MetricSpace E] [Fintype ι]
    {z : ℕ → E} {L : ι → E} {g : ι → ℝ} {η : ℝ → ℝ}
    {u : E → ℝ} {d n : ℕ} {r : ℝ} {w : E → ℝ≥0∞}
    {M ζ : ℝ≥0∞} {x y : E}

variable {D : Set E} {v γ : E → ℝ} {C : ℝ≥0∞} {K a A : ℝ}

variable {α p R b m : ℝ}

def cutoffFloor (p α : ℝ) := min (p^α) 1

theorem cutoffFloor_pos (hp : 0 < p) (α : ℝ) : 0 < cutoffFloor p α :=
  lt_min (Real.rpow_pos_of_pos hp _) zero_lt_one

theorem weight_lower (i : ι) (hp : 0 < p) (ha : 0 ≤ α)
    (hγ : ∀ y ∈ ball (L i) R \ range L, γ y = 1 + (p / dist y (L i))^α)
    (hr : 0 < r) (hR : r ≤ R) (hz : ENNReal.ofReal (1 + r^(-α)) ≤ ζ)
    (hx : dist x (L i) ≤ r/2) :
    ENNReal.ofReal (cutoffFloor p α / r^α) ≤ capped L γ ζ x := by
  have hh : ENNReal.ofReal (cutoffFloor p α / r^α) ≤ ζ := by
    apply le_trans _ hz
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_neg hr.le,← one_div]
    exact (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans
      (le_add_of_nonneg_left zero_le_one)
  rw [capped]
  split_ifs with h
  · exact hh
  apply le_min _ hh
  apply ENNReal.ofReal_le_ofReal
  have hd : 0 < dist x (L i) :=
    dist_pos.mpr (fun he => h (he.symm ▸ mem_range_self i))
  rw [hγ x ⟨mem_ball.mpr (by linarith only [hr,hR,hx]),h⟩,
    Real.div_rpow hp.le hd.le]
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  apply le_trans (div_le_div_of_nonneg_right (min_le_left (p^α) 1)
    (show 0 ≤ r^α by positivity))
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Real.rpow_le_rpow hd.le (by linarith only [hr,hx]) ha)

end NonLocalLib.Application.G8.Barrier
