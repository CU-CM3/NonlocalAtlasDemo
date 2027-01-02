module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Convex.Topology
public import NonLocalLib.Kernel.PowerMinimumLevels
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Directional slopes along positive steps tending to zero
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.PowerMinimum

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {B : E →L[ℝ] ℝ} {x : E}

theorem step_one (i : ℕ) : step i ≤ 1 := by
  unfold step
  rw [div_le_iff₀ (by positivity)]
  simp

theorem along (h : HasFDerivAt F B x) (v : E) :
    Tendsto (fun i => (step i)⁻¹ * (F (x + step i • v) - F x)) atTop (𝓝 (B v)) := by
  have h₁ : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have h₂ := h.comp_hasDerivAt_of_eq 0 h₁ (by simp)
  have ht : Tendsto step atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall step_pos⟩
  simpa only [Function.comp_def,zero_add,zero_smul,add_zero,smul_eq_mul] using
    h₂.tendsto_slope_zero_right.comp ht

end NonLocalLib.Kernel.PowerMinimum
