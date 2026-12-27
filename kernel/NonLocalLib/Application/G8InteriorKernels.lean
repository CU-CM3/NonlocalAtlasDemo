module

public import NonLocalLib.Application.G8InteriorValues
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Support and bounds stable under kernel differentiation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Interior
open MeasureTheory Filter Topology Set Metric
open Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z p q v w : E} {R r s t a b c d A B C M L K σ : ℝ} {i j k : ℕ}
variable {Ω U : Set E} {u F ψ : E → ℝ} {G : E → E →L[ℝ] ℝ}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : E → Y} {P : E → Y}

structure Kernel (P : E → Y) : Prop where
  smooth : ContDiff ℝ ∞ P
  zero : ∀ x, 3/4 < ‖x‖ → P x = 0

theorem weight_kernel : Kernel (weight (E:=E)) := by
  refine ⟨weight_smooth,fun x hx => ?_⟩
  simp [weight,scalar,(ramp_right hx).deriv_eq]

theorem field_kernel : Kernel (field (E:=E)) := by
  refine ⟨field_smooth,fun x hx => ?_⟩
  have h := ramp_right (t:=2*‖x‖) (by linarith)
  simp [field,coef,primitive,h.self_of_nhds,(ramp_right hx).self_of_nhds]

theorem Kernel.diff (h : Kernel P) : Kernel (fderiv ℝ P) := by
  refine ⟨h.smooth.fderiv_right (by simp),fun x hx => ?_⟩
  have he : P =ᶠ[𝓝 x] fun _ => 0 :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds hx)).mono h.zero
  simp [he.fderiv_eq]

theorem Kernel.out (h : Kernel P) (hr : 0 < r) (hy : y ∉ ball x r) :
    P (coord x r y) = 0 :=
  h.zero _ (by linarith [coord_out hr hy])

variable [FiniteDimensional ℝ E]

theorem Kernel.compact (h : Kernel P) : HasCompactSupport P :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) 1) <| by
    intro x hx
    apply mem_closedBall_zero_iff.mpr
    by_contra! hn
    exact hx (h.zero _ (by linarith))

theorem Kernel.bound (h : Kernel P) : ∃ M > (0:ℝ), ∀ x, ‖P x‖ ≤ M := by
  obtain ⟨M,hM⟩ := h.smooth.continuous.bounded_above_of_compact_support h.compact
  exact ⟨max M 1,one_pos.trans_le (le_max_right _ _),fun x => (hM x).trans (le_max_left _ _)⟩

variable [MeasurableSpace E] [BorelSpace E]

theorem Kernel.base_integrable (h : Kernel P) (μ : Measure E) [μ.IsAddHaarMeasure]
    (x : E) (hr : 0 < r) : Integrable (fun y => P (coord x r y)) μ := by
  have hc : HasCompactSupport (fun y => P (coord x r y)) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x r)
    intro y hy
    exact ball_subset_closedBall (by_contra fun h' => hy (h.out hr h'))
  exact (h.smooth.continuous.comp (coord_smooth x r).continuous).integrable_of_hasCompactSupport hc

end NonLocalLib.Application.G8.Interior
