module

public import NonLocalLib.Application.E8PathsEvolution
public import NonLocalLib.Application.B8JumpSigns
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import NonLocalLib.Application.E8PulsePhysical
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E8 · Matching concentration to logarithmic pressure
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

variable {x y p q : X} {u w : ℝ → X} {g f : H}

open Real (log)

def size (α c r : ℝ) := Real.sqrt (scale α c)*r^((1-α)/2)

theorem small (ha : α < 1) (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ r ∈ Ioo (0:ℝ) 1, size α c r < 1 ∧ size α c r < ε ∧
      (log 3-log r)*size α c r < ε := by
  let b := (1-α)/2
  have hb : 0 < b := by unfold b; linarith
  have hr : Tendsto (fun r : ℝ => r^b) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 _ (.inr hb.le)).continuousWithinAt (s := Ioi 0)
    simpa only [ContinuousWithinAt,Real.zero_rpow hb.ne'] using h
  have h₁ : Tendsto (size α c) (𝓝[>] 0) (𝓝 0) := by
    unfold size
    simpa only [mul_zero] using hr.const_mul (Real.sqrt (scale α c))
  have h₂ : Tendsto (fun r => (log 3-log r)*size α c r) (𝓝[>] 0) (𝓝 0) := by
    have h := (hr.const_mul (log 3)).sub (tendsto_log_mul_rpow_nhdsGT_zero hb)
    have h' := h.const_mul (Real.sqrt (scale α c))
    rw [mul_zero,sub_zero,mul_zero] at h'
    apply h'.congr'
    filter_upwards with r
    unfold size
    dsimp only [b]
    ring
  have h₃ : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo (0:ℝ) 1 ∧ size α c r < 1 ∧
      size α c r < ε ∧ (log 3-log r)*size α c r < ε := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
      h₁.eventually (gt_mem_nhds zero_lt_one),h₁.eventually (gt_mem_nhds he),
      h₂.eventually (gt_mem_nhds he)] with r h₁' h₂' h₃' h₄' h₅'
    exact ⟨⟨h₁',h₂'⟩,h₃',h₄',h₅'⟩
  exact h₃.exists

theorem logarithm (hr : r ∈ Ioo (0:ℝ) 1) (ha : 0 < a) (hb : a*r ≤ 1) :
    arsinh a ≤ log 3-log r := by
  rw [← Real.log_div (by norm_num) hr.1.ne',Real.arsinh]
  apply Real.log_le_log (by positivity)
  rw [le_div_iff₀ hr.1]
  have h : Real.sqrt (1+a^2) ≤ 1+a := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by linarith⟩
  linarith only [hb,hr.2,mul_le_mul_of_nonneg_right h hr.1.le]

end NonLocalLib.Application.E8.Pulse
