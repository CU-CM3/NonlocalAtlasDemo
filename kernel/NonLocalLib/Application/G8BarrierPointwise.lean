module

public import NonLocalLib.Application.G8BarrierRate
public import NonLocalLib.Application.G8BarrierWeights
public import NonLocalLib.Application.G8BarrierEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic, simultaneous label estimate under two observable count bounds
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

theorem pointwise (i : ι) (hp : 0 < p) (ha : 0 ≤ α)
    (hγ : ∀ y ∈ ball (L i) R \ range L, γ y = 1 + (p / dist y (L i))^α)
    (hη : Profile η) (hr : 0 < r) (hR : r ≤ R) (hz : ENNReal.ofReal (1 + r^(-α)) ≤ ζ)
    (hn : 0 < n) (hb : 0 < b) (hc : b*n*r^d ≤ hits z n (ball (L i) (r/2)))
    (hm : 0 ≤ m) (he : graph z L n d η r (capped L γ ζ) u ≤ ENNReal.ofReal m)
    (j : Fin n ⊕ ι) (hx : dist (node z L n j) (L i) ≤ r/2) :
    |u (node z L n j)-u (L i)| ≤
      constant m b (cutoffFloor p α) * Real.sqrt n * r^((1:ℝ)+α/2) := by
  have hi : dist (L i) (L i) ≤ r/2 := by rw [dist_self]; positivity
  have hk : 0 < cutoffFloor p α / r^α := div_pos (cutoffFloor_pos hp α) (by positivity)
  have hh := rows_real hr hn hη (i := j) (j := Sum.inr i) rfl rfl hk.le
    (weight_lower i hp ha hγ hr hR hz hx)
    (weight_lower i hp ha hγ hr hR hz hi)
    (near hx) (near hi) hm he
  exact rate hm hb (cutoffFloor_pos hp α) hr (by positivity)
    (reduction (by positivity) hr hk.le hc hh)

#print axioms pointwise

end NonLocalLib.Application.G8.Barrier
