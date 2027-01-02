module

public import NonLocalLib.Kernel.PhaseUnitTime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Constant fields with unnormalized volume

The weak test is the spatial average. The energy bound retains the
actual volume, including when the domain is not of unit size.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.FinitePhase

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] [NeZero μ]

def average : H μ →L[ℝ] ℝ := (μ.real univ)⁻¹ • innerSL ℝ (Const μ 1)

theorem mass_pos : 0 < μ.real univ :=
  ENNReal.toReal_pos (NeZero.ne _) (measure_ne_top _ _)

omit [NeZero μ] in
theorem pair (s r : ℝ) : ⟪Const μ s,Const μ r⟫ = μ.real univ * (r*s) := by
  have he : (fun x => ⟪Const μ s x,Const μ r x⟫) =ᵐ[μ] fun _ => r*s := by
    filter_upwards [const_ae μ s,const_ae μ r] with x hs hr
    rw [hs,hr,Real.inner_apply,mul_comm]
  rw [L2.inner_def,integral_congr_ae he,integral_const,smul_eq_mul]

theorem on_const (s : ℝ) : average μ (Const μ s) = s := by
  change (μ.real univ)⁻¹ * ⟪Const μ 1,Const μ s⟫ = _
  rw [pair,mul_one,inv_mul_cancel_left₀ (mass_pos μ).ne']

omit [NeZero μ] in
theorem norm_sq (s : ℝ) : ‖Const μ s‖^2 = μ.real univ * s^2 := by
  rw [← real_inner_self_eq_norm_sq,pair,sq]

omit [NeZero μ] in
theorem potential (s : ℝ) : (∫ x, |Const μ s x| ∂μ) = μ.real univ * |s| := by
  have h : (fun x => |Const μ s x|) =ᵐ[μ] fun _ => |s| :=
    (const_ae μ s).mono fun _ e => congrArg abs e
  rw [integral_congr_ae h,integral_const,smul_eq_mul]

omit [NeZero μ] in
theorem embed : Continuous (Const μ) := by
  rw [show Const μ = fun r : ℝ => r • Const μ 1 from funext fun _ => const_smul _ _]
  exact continuous_id.smul continuous_const

end NonLocalLib.Kernel.FinitePhase
