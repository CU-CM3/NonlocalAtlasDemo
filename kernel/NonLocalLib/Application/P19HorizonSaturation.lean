module

public import NonLocalLib.Application.P19HorizonEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Axial increments beneath the cohesive energy with an essential bound
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.Horizon
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open NonLocalLib.Kernel

variable {n : ℕ} {R δ A B K t : ℝ}
local notation "X" => Space n

variable {D : Set (Space n)} {u : Space n → Space n} {v : Space n → ℝ}
variable {ξ h : Space n} {J f : ℝ → ℝ}


variable {μ : Measure (Space n)} [IsFiniteMeasure μ]

variable [IsFiniteMeasure (volume.restrict D)]

theorem axial_energy (hd : 0 < δ) (hl : δ ≤ 1) (hf : Cohesive f) (hm : Measurable u)
    (hr : ∀ᵐ x, ‖u x‖ ≤ R) (h : UnitMass μ) :
    (∫ ξ, bodyInt D (axialSq δ u) ξ ∂μ) ≤
    (1+4*R^2) / f 1 * ∫ ξ, bodyInt D (fee δ f u) ξ ∂μ := by
  obtain ⟨hi,hj⟩ := fee_int (μ:=μ) (D:=D) hd hf hm
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg
    (ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _) (hj.const_mul _) ?_
  filter_upwards [h] with ξ hξ
  unfold bodyInt
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ((hi ξ).const_mul _) ?_
  filter_upwards [ae_restrict_of_ae (jump_bound hr δ ξ)] with x hx
  by_cases hz : ξ = 0
  · simp [hz,axialSq,fee,bondCost,axial,hf.zero]
  exact axial_control hf.concave hf.mono hf.zero (hf.positive _ one_pos)
    (mul_pos hd (norm_pos_iff.mpr hz)) ((mul_le_of_le_one_right hd.le hξ).trans hl) hx

theorem controlled [NeZero n] (hD : MeasurableSet D)
    (hb : Bornology.IsBounded D) (hd : 0 < δ) (hl : δ ≤ 1) (hf : Cohesive f)
    (h : UnitMass μ) (ha : μ ≪ volume) (he : MeasurePreserving Neg.neg μ μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : Field D, MemLp (U : X → X) ⊤ (volume.restrict D) →
    (∫ ξ, bodyInt D (fullSq δ (extension U)) ξ ∂μ) ≤
    C * ((1+4*(peak U)^2) / f 1 * ∫ ξ, bodyInt D (fee δ f (extension U)) ξ ∂μ) := by
  obtain ⟨B,hB⟩ := hb.subset_closedBall 0
  have hB' : D ⊆ closedBall 0 (max B 1) := hB.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨C,hC,hk⟩ := coercive h ha he (one_pos.trans_le (le_max_right B 1)) hd
  refine ⟨C,hC,fun U hu => ?_⟩
  have hm := ext_meas hD U
  exact (hk hD (ext_L2 hD U) hm (ext_confined hB' U) (ext_zero U)).trans
    (mul_le_mul_of_nonneg_left (axial_energy hd hl hf hm (ext_bound hD hu) h) hC.le)

end NonLocalLib.Application.P19.Horizon
