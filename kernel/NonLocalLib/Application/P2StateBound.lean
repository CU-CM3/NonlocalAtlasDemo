module

public import NonLocalLib.Application.P2OrdinaryMaterial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P2 — the material maps bounded sets of states to bounded sets

The pointwise direction has norm at most one. The only nonlocal
scalar is a weighted first moment controlled by Cauchy–Schwarz.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Constitutive

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.EdgeKernel
open NonLocalLib.Application.P2Isotropy

variable {δ M k α : ℝ} {w : ℝ → ℝ} (a : Radial δ w M) (Y : State δ)

theorem unit_control : ‖WeightedDirection.vector a.weight Y‖ ≤ ‖a.weight‖ := by
  refine le_trans ?_ (one_mul ‖a.weight‖).le
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  simpa only [one_mul] using WeightedDirection.vector_bound a.weight Y

theorem total_control : |weightedLength a Y| ≤ ‖a.weight‖ * ‖Y‖ := by
  have he : weightedLength a Y = ⟪WeightedDirection.vector a.weight Y,Y⟫ := by
    rw [weightedLength,WeightedDirection.total,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [WeightedDirection.vector_ae a.weight Y] with x hx
    rw [hx,real_inner_smul_left,WeightedDirection.unit_self]
  rw [he]
  exact (abs_real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_right (unit_control a Y) (norm_nonneg _))

theorem coefficient_control : ‖a.coefficient.gradient Y‖ ≤ M * ‖Y‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [a.coefficient.gradient_ae Y,a.coefficient.bound] with x hx he
  rw [hx,norm_smul,Real.norm_of_nonneg he.1]
  exact mul_le_mul_of_nonneg_right he.2 (norm_nonneg _)

theorem material_bound (k α r : ℝ) :
    ∃ B : ℝ, ∀ U : State δ, ‖U‖ ≤ r → ‖elastic a k α U‖ ≤ B := by
  let m := mass δ w
  let f := fun t : ℝ => 3*k/m * (3/m*(t-m)) - α*t/m
  have hf : Continuous f := by unfold f; fun_prop
  let R := ‖a.weight‖*r
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=-R) (b:=R)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨C*‖a.weight‖ + ‖α‖*(M*r),fun U hu => ?_⟩
  have hv : weightedLength a U ∈ Icc (-R) R := abs_le.mp
    ((total_control a U).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _)))
  have he : ‖multiplier a U k α‖ ≤ C := by
    rw [multiplier,(extension_formula a U).2]
    exact hC _ hv
  unfold elastic stateForce
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul]
  exact add_le_add (mul_le_mul he (unit_control a U) (norm_nonneg _) ((norm_nonneg _).trans he))
    (mul_le_mul_of_nonneg_left ((coefficient_control a U).trans
      (mul_le_mul_of_nonneg_left hu a.coefficient.nonneg)) (norm_nonneg _))

#print axioms material_bound

end NonLocalLib.Application.P2.Constitutive
