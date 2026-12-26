module

public import NonLocalLib.Application.G8MinimumSites
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform bounds on the annuli carrying the label lifts
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}

variable {γ ρ : E → ℝ} {a b s : ℝ}
    {ι : Type*} [Fintype ι] {p : ι → E}
namespace Densities
variable (D : Densities μ Ω γ ρ)

omit [FiniteDimensional ℝ E] [BorelSpace E] [Fintype ι] in
theorem collars (h : LabelData μ Ω γ p a b s) : D.scale.collar p := by
  intro i
  let u : ContDiffBump (p i) := ⟨s/2,s,half_pos h.radius,half_lt_self h.radius⟩
  let A := (b/(s/2))^a
  refine ⟨u,fun j he => h.separate i j he,D.hi * Real.sqrt (1+A),?_⟩
  filter_upwards [D.bounds,h.formula] with x hx hf
  intro hdist
  have h₁ : s/2 ≤ dist x (p i) := hdist.1
  have h₂ : dist x (p i) ≤ s := hdist.2
  have hr := half_pos h.radius
  have hle : γ x ≤ 1+A := by
    rw [hf i h₂]
    exact add_le_add le_rfl (Real.rpow_le_rpow
      (div_nonneg h.length.le dist_nonneg)
      (div_le_div_of_nonneg_left h.length.le hr h₁) h.exponent)
  change ‖ρ x * Real.sqrt (γ x)‖ ≤ _
  have hn := D.pos.le.trans hx.1
  rw [Real.norm_of_nonneg (mul_nonneg hn (Real.sqrt_nonneg _))]
  exact mul_le_mul hx.2 (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _) (hn.trans hx.2)

end Densities

end NonLocalLib.Application.G8.Balls.Variational
