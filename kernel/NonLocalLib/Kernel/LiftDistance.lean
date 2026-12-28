module

public import NonLocalLib.Kernel.DegreeTransform
public import NonLocalLib.Kernel.SampleCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Transport error is the squared distance on the reference space -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.RadialGraph
open MeasureTheory Filter Topology CellAverage

open scoped RealInnerProductSpace ENNReal
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem norm_lift {u : X → ℝ} (hu : MemLp u 2 μ) :
    ‖hu.toLp u‖^2 = ∫ x, ‖u x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with x hx
  rw [real_inner_self_eq_norm_sq,hx]

theorem error_dist {f u : X → ℝ} (hf : MemLp f 2 μ) (hu : MemLp u 2 μ) :
    error μ 2 f u = dist (hf.toLp f) (hu.toLp u) ^ 2 := by
  rw [dist_eq_norm,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hu.coeFn_toLp,Lp.coeFn_sub (hf.toLp f) (hu.toLp u)] with x h₁ h₂ h₃
  rw [real_inner_self_eq_norm_sq,h₃,Pi.sub_apply,h₁,h₂]

theorem lift_iff {v : ℕ → X → ℝ} {u : X → ℝ}
    (hv : ∀ n, MemLp (v n) 2 μ) (hu : MemLp u 2 μ) :
    Tendsto (fun n => (hv n).toLp (v n)) atTop (𝓝 (hu.toLp u)) ↔
      Tendsto (fun n => error μ 2 (v n) u) atTop (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [fun n => error_dist (hv n) hu]
  constructor
  · intro h
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using h.pow 2
  · intro h
    simpa only [Real.sqrt_zero,Real.sqrt_sq dist_nonneg] using h.sqrt

#print axioms norm_lift
#print axioms error_dist
#print axioms lift_iff
end NonLocalLib.Kernel.RadialGraph
