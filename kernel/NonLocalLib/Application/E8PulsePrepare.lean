module

public import NonLocalLib.Application.E8PathsEvolution
public import NonLocalLib.Application.B8JumpSigns
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import NonLocalLib.Application.E8PulseWidths
public import NonLocalLib.Application.E8PulsePairing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E8 · Normalized states and their exact initial pressures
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

omit [CompleteSpace X] in
theorem pulse_norm (hj : Realizes α c J) (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ p, J p = pulse 0 r ∧ ‖p‖ = size α c r := by
  obtain ⟨hu,he⟩ := admissible hj.order hj.upper hj.weight le_rfl hr.1 hr.2.le
  obtain ⟨p,hp⟩ := (hj.space _).mp hu
  refine ⟨p,hp,?_⟩
  rw [← Real.sqrt_sq (norm_nonneg p),hj.norm,hp,he,sub_zero,
    Real.sqrt_mul (scale_pos hj.weight hj.order hj.upper).le,Real.sqrt_eq_rpow (r^(1-α)),
    ← Real.rpow_mul hr.1.le,show (1-α)*(1/2) = (1-α)/2 by ring]
  rfl

theorem pressure (a : ℝ) (hp : J p = pulse 0 r) :
    Pair J (a • probe J r) (arsinh a • p) (a • pulse 0 r) ∧
      ∃ k : ℕ, arsinh a • p ∈ bounded k J := by
  constructor
  · refine ⟨by rw [map_smul,probe],?_⟩
    rw [map_smul,hp]
    filter_upwards [Lp.coeFn_smul (arsinh a) (pulse 0 r),Lp.coeFn_smul a (pulse 0 r),
      pulse_ae 0 r] with t ht ht' he
    rw [ht,ht',Pi.smul_apply,Pi.smul_apply,he]
    by_cases h : t ∈ Ioo (0:ℝ) r <;> simp [step,h]
  · obtain ⟨k,hk⟩ := exists_nat_ge |arsinh a|
    refine ⟨k,?_⟩
    change ∀ᵐ t ∂(volume : Measure ℝ), |J (arsinh a • p) t| ≤ k
    rw [map_smul,hp]
    filter_upwards [Lp.coeFn_smul (arsinh a) (pulse 0 r),pulse_ae 0 r] with t ht he
    rw [ht,Pi.smul_apply,he]
    by_cases h : t ∈ Ioo (0:ℝ) r
    · simpa [step,h] using hk
    · simp [step,h]

end NonLocalLib.Application.E8.Pulse
