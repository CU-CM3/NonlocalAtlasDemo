module

public import NonLocalLib.Application.E8PathsEvolution
public import NonLocalLib.Application.B8JumpSigns
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import NonLocalLib.Application.E8PulseStable
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E8 · Bounded tests separate the energy space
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

theorem firm (a b : ℝ) :
    (clip 1 a-clip 1 b)^2 ≤ (a-b)*(clip 1 a-clip 1 b) := by
  have h := clip_lip 1 a b
  rcases le_total a b with he|he
  · rw [abs_of_nonpos (sub_nonpos.mpr (clip_mono 1 he)),abs_of_nonpos (sub_nonpos.mpr he)] at h
    rw [sq]
    exact mul_le_mul_of_nonpos_right (by linarith only [h]) (sub_nonpos.mpr (clip_mono 1 he))
  · rw [abs_of_nonneg (sub_nonneg.mpr (clip_mono 1 he)),abs_of_nonneg (sub_nonneg.mpr he)] at h
    rw [sq]
    exact mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (clip_mono 1 he))

omit [CompleteSpace X] in
theorem separate (hj : Realizes α c J) (he : ∀ z ∈ bounded 1 J, ⟪z,x⟫ = 0) : x = 0 := by
  obtain ⟨z,hz,_⟩ := hj.clamp 1 x
  have h₀ : z ∈ bounded 1 J := by
    change ∀ᵐ t ∂(volume : Measure ℝ), |J z t| ≤ (↑(1:ℕ) : ℝ)
    rw [hz]
    filter_upwards [trim_ae 1 (J x)] with t ht
    rw [ht]
    exact clip_bound 1 _
  have hk := nonneg α hj.weight
  have hq : ‖z‖^2 ≤ ⟪z,x⟫ := by
    rw [hj.norm,hj.pair,energy,form]
    apply integral_mono_ae (hj.mem z).2 (pairing (measurable _ _) hk (hj.mem x) (hj.mem z))
    rw [hz]
    filter_upwards [JumpSpace.endpoints (trim_ae 1 (J x))] with w hw
    simp only [integrand,product,hw.1,hw.2]
    exact mul_le_mul_of_nonneg_right (firm _ _) (hk _)
  rw [he z h₀] at hq
  have h : z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hq (sq_nonneg _)))
  have hu : J x = 0 := by
    apply Lp.ext
    rw [h,map_zero] at hz
    filter_upwards [trim_ae 1 (J x),Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with t ht h₁
    rw [← hz,h₁,clip] at ht
    rw [h₁]
    simp only [Nat.cast_one,min_def,max_def,Pi.zero_apply] at ht ⊢
    split_ifs at ht <;> linarith
  have hq' : ‖x‖^2 = 0 := by rw [hj.norm,hu,← map_zero J,← hj.norm]; simp
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hq')

end NonLocalLib.Application.E8.Pulse
