module

public import NonLocalLib.Application.G8BarrierCompare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Isolating the power of the bandwidth in (60)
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

variable {m b k : ℝ}

def constant (m b f : ℝ) := Real.sqrt (4*m/(b*f))

theorem rate {m b f α r N D : ℝ} (hm : 0 ≤ m) (hb : 0 < b) (hf : 0 < f)
    (hr : 0 < r) (hn : 0 ≤ N)
    (he : b*(f/r^α)*D^2 ≤ 4*m*N*r^2) :
    |D| ≤ constant m b f * Real.sqrt N * r^((1:ℝ)+α/2) := by
  have hp : 0 < r^α := by positivity
  have hh : D^2 ≤ (4*m/(b*f))*N*(r^2*r^α) := by
    field_simp at he ⊢
    linarith only [he]
  have he' : (r^((1:ℝ)+α/2))^2 = r^2*r^α := by
    rw [← Real.rpow_mul_natCast hr.le,show ((1:ℝ)+α/2)*(2:ℕ) = ↑(2:ℕ)+α by
      norm_num; ring,Real.rpow_add hr,Real.rpow_natCast]
  unfold constant
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,he',mul_pow,Real.sq_sqrt hn,Real.sq_sqrt (by positivity)]
  exact hh

omit [Fintype ι] in
theorem near {o : E} (hx : dist x o ≤ r/2) : ball o (r/2) ⊆ closedBall x r := by
  intro y hy
  rw [mem_closedBall]
  rw [mem_ball] at hy
  linarith only [hx,hy,dist_triangle y o x,dist_comm o x]

end NonLocalLib.Application.G8.Barrier
