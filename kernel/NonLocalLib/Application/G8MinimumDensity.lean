module

public import NonLocalLib.Application.G8MinimumSolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Physical weights and the unscaled energy
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E]
  {μ : Measure E} {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}

variable {γ ρ : E → ℝ} {a b s : ℝ}
    {ι : Type*} [Fintype ι] {p : ι → E}
structure Densities (μ : Measure E) (Ω : Set E) (γ ρ : E → ℝ) where
  measurable : AEStronglyMeasurable γ (μ.restrict Ω)
  base : ∀ᵐ x ∂μ.restrict Ω, 1 ≤ γ x
  density : AEStronglyMeasurable ρ (μ.restrict Ω)
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  bounds : ∀ᵐ x ∂μ.restrict Ω, lo ≤ ρ x ∧ ρ x ≤ hi

namespace Densities

variable (D : Densities μ Ω γ ρ)

def scale : Scale μ Ω where
  w x := ρ x * Real.sqrt (γ x)
  meas := D.density.mul (Real.continuous_sqrt.comp_aestronglyMeasurable D.measurable)
  lower := D.lo
  pos := D.pos
  bound := by
    filter_upwards [D.bounds,D.base] with x hx hy
    have ht : 1 ≤ Real.sqrt (γ x) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hy
    exact hx.1.trans (le_mul_of_one_le_right (D.pos.le.trans hx.1) ht)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem identity : ∀ᵐ x ∂μ.restrict Ω, D.scale.γ x = ρ x ^ 2 * γ x := by
  filter_upwards [D.base] with x hx
  change (ρ x * Real.sqrt (γ x))^2 = _
  rw [mul_pow,Real.sq_sqrt (zero_le_one.trans hx)]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem positive : ∀ᵐ x ∂μ.restrict Ω, D.lo ^ 2 * γ x ≤ D.scale.γ x := by
  filter_upwards [D.base,D.bounds,D.identity] with x hx hy hz
  rw [hz]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ D.pos.le hy.1 _) (zero_le_one.trans hx)

end Densities

end NonLocalLib.Application.G8.Balls.Variational
