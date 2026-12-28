module

public import NonLocalLib.Application.G8VoidsSmall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting nearby sample sites by transporting small balls
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Voids
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    [Fintype ι] {z : ℕ → E} {L : ι → E} {g : ι → ℝ} {η : ℝ → ℝ}
    {μ : Measure E} {T : E → E} {u : E → ℝ}
    {d n : ℕ} {r : ℝ} {w : E → ℝ≥0∞} {M ζ : ℝ≥0∞} {x : E}

variable {D : Set E} {ρ : E → ℝ≥0∞} {ν : Measure E}
    {e : ℕ → ℝ} {cap : ℕ → ℝ≥0∞} {W : ℕ → E → ℝ≥0∞}
    {U : ℕ → E → ℝ} {C : ℝ≥0∞}

def count (z : ℕ → E) (n : ℕ) (x : E) (R : ℝ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range n, (closedBall x R).indicator (fun _ => (1:ℝ≥0∞)) (z i)

theorem neighbor_mass (h : Fits μ z n r T) (hr : 0 < r) (hn : 0 < n) (x : E) :
    count z n x (2*r) ≤ (n:ℝ≥0∞) * μ (ball x (3*r)) := by
  rw [mul_comm (n:ℝ≥0∞),← ENNReal.div_le_iff (by positivity) (by finiteness),count,
    ← push_sum h.1 ((closedBall x (2*r)).indicator _),
    ← lintegral_indicator_one measurableSet_ball]
  apply lintegral_mono_ae
  filter_upwards [h.2] with y hy
  by_cases he : T y ∈ closedBall x (2*r)
  · have hb : y ∈ ball x (3*r) := by
      rw [mem_closedBall] at he
      rw [mem_ball]
      linarith only [dist_triangle y (T y) x,dist_comm (T y) y,hy,he,hr]
    rw [indicator_of_mem he,indicator_of_mem hb]
    exact le_rfl
  rw [indicator_of_notMem he]
  exact zero_le

theorem neighbor_count [IsProbabilityMeasure μ] (h : Fits μ z n r T)
    {K : ℝ} (hg : Growth μ d K) (hk : 0 < K) (hr : 0 < r) (hn : 0 < n) (x : E) :
    count z n x (2*r) ≤ (n:ℝ≥0∞) *
      (ENNReal.ofReal (K*3^d) * ENNReal.ofReal r ^ d) := by
  apply (neighbor_mass h hr hn x).trans
  apply mul_le_mul_of_nonneg_left _ zero_le
  have hv := ENNReal.ofReal_le_ofReal (hg x (3*r) (by positivity))
  rwa [Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _),mul_pow,← mul_assoc,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow hr.le] at hv

end NonLocalLib.Application.G8.Voids
