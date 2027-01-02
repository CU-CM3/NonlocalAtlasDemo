module

public import NonLocalLib.Application.E8PathsEvolution
public import NonLocalLib.Application.B8JumpSigns
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import NonLocalLib.Application.E8PulsePhysical
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E8 · Pairing a pulse with bounded energy tests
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

def probe (J : X →L[ℝ] H) (r : ℝ) := J.adjoint (pulse 0 r)

theorem read (hr : 0 < r) (hp : J p = pulse 0 r) : ⟪p,probe J r⟫ = r := by
  rw [probe,ContinuousLinearMap.adjoint_inner_right,hp,real_inner_self_eq_norm_sq,mass hr,
    Real.sq_sqrt hr.le]

theorem bounded_pair (hr : 0 < r) (hx : x ∈ bounded 1 J) :
    |⟪x,probe J r⟫| ≤ r := by
  rw [probe,ContinuousLinearMap.adjoint_inner_right,L2.inner_def,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have he : (∫ t, step 0 r t) = r := by
    rw [step,integral_indicator measurableSet_Ioo,setIntegral_const,Real.volume_real_Ioo,
      sub_zero,max_eq_left hr.le,smul_eq_mul,mul_one]
  apply le_trans _ he.le
  have hi : Integrable (step 0 r) := (integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator
    measurableSet_Ioo
  apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) (J x) (pulse 0 r)).norm hi
  filter_upwards [hx,pulse_ae 0 r] with t h₁ h₂
  rw [Real.inner_apply,h₂]
  by_cases ht : t ∈ Ioo (0:ℝ) r
  · simpa [step,ht] using h₁
  · simp [step,ht]

theorem normalized (hr : 0 < r) (hp : J p = pulse 0 r) :
    ∃ a : ℝ, 0 < a ∧ ‖a • probe J r‖ = 1 ∧ a*r ≤ ‖p‖ := by
  have h := real_inner_le_norm p (probe J r)
  rw [read hr hp] at h
  have hn : 0 < ‖probe J r‖ := pos_of_mul_pos_right (hr.trans_le h) (norm_nonneg _)
  refine ⟨_,inv_pos.mpr hn,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hn).le,inv_mul_cancel₀ hn.ne']
  · rw [inv_mul_le_iff₀ hn,mul_comm]
    exact h

end NonLocalLib.Application.E8.Pulse
