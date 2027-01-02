module

public import NonLocalLib.Application.E8PathsEvolution
public import NonLocalLib.Application.B8JumpSigns
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import NonLocalLib.Application.E8PulseLaw
public import NonLocalLib.Application.E8PulseClampEnergy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E8 · The maximum condition passes through every resolvent step
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E8.Pulse

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.JumpForm NonLocalLib.Kernel.MintyStep
open NonLocalLib.Application.B8.Jump NonLocalLib.Application.B7.Flow

variable {α c M T r : ℝ}

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {J : X →L[ℝ] H}

open NonLocalLib.Application.E8.Boundary (clip clip_bound clip_eq clip_lip)
open Real (sinh arsinh)
variable {k : ℕ} {a b : ℝ}

theorem scalar_test (k : ℕ) (J : X →L[ℝ] H) {x z : X} (hz : J z = trim k (J x)) (y : X) :
    0 ≤ ⟪x-z,law k J x-law k J y⟫ := by
  rw [law,law,← map_sub,ContinuousLinearMap.adjoint_inner_right,map_sub,hz,L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [Lp.coeFn_sub (J x) (trim k (J x)),Lp.coeFn_sub (fill k (J x)) (fill k (J y)),
    trim_ae k (J x),fill_ae k (J x),fill_ae k (J y)] with t h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₂,Pi.sub_apply,Pi.sub_apply,h₃,h₄,h₅,Real.inner_apply]
  exact scalar k _ _

theorem stable (hj : Realizes α c J) (k : ℕ) : Stable (law k J) (bounded k J) := by
  intro h hh y _ x hx
  obtain ⟨z,hz,hn⟩ := hj.clamp k x
  have h₁ := scalar_test k J hz y
  rw [← hx,sub_add_cancel_left,inner_neg_right,real_inner_smul_right] at h₁
  have h₂ := nonpos_of_mul_nonpos_right (neg_nonneg.mp h₁) hh
  have h₃ : ‖x-z‖^2 ≤ 0 := by
    rw [norm_sub_sq_real]
    rw [inner_sub_left,real_inner_self_eq_norm_sq,real_inner_comm x] at h₂
    linarith only [hn,h₂]
  have he : x = z := sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm h₃ (sq_nonneg _))))
  change ∀ᵐ t ∂(volume : Measure ℝ), |J x t| ≤ k
  filter_upwards [trim_ae k (J x)] with t ht
  rw [show J x = trim k (J x) by exact (congrArg J he).trans hz,ht]
  exact clip_bound k _

end NonLocalLib.Application.E8.Pulse
