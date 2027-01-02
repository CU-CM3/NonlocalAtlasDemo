module

public import NonLocalLib.Kernel.RegionPoincare
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A bounded initial flux from a mean-zero L² field

Extend the functional from the gradient range without changing its
norm and represent it in the ambient Hilbert space. The sign convention
matches the time integral of the tested evolution.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.RegionField

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase RadialMass

variable {d : ℕ}

variable {D : Region d} {C : ℝ} {w : Field D}

def Represents (w : Field D) (r : Vector D) : Prop :=
  ∀ z p, (grad D).test z p → ⟪w,z⟫ = -⟪r,p⟫

def initialFunctional (h : Poincare D C) (hw : FinitePhase.average (vol D) w = 0) :
    gradients D →ₗ[ℝ] ℝ where
  toFun p := -⟪w,liftField D p⟫
  map_add' := by
    intro p q
    have he := h.independent hw (lift_grad D (p+q))
      (grad_add D (lift_grad D p) (lift_grad D q))
    rw [he,inner_add_right,neg_add]
  map_smul' := by
    intro a p
    have he := h.independent hw (lift_grad D (a • p))
      (grad_smul D a (lift_grad D p))
    rw [he,real_inner_smul_right,RingHom.id_apply,smul_eq_mul,mul_neg]

theorem Poincare.flux (h : Poincare D C) (hw : FinitePhase.average (vol D) w = 0) :
    ∃ r, Represents w r ∧ ‖r‖ ≤ C * ‖w‖ := by
  let L := initialFunctional h hw
  have hs : ∀ p, ‖L p‖ ≤ (C*‖w‖)*‖p‖ := by
    intro p
    change ‖-⟪w,liftField D p⟫‖ ≤ _
    rw [norm_neg,Real.norm_eq_abs]
    exact h.estimate hw (lift_grad D p)
  let F := L.mkContinuous _ hs
  have hf : ‖F‖ ≤ C*‖w‖ :=
    F.opNorm_le_bound (mul_nonneg h.1 (norm_nonneg _)) hs
  obtain ⟨g,hg,hn⟩ := exists_extension_norm_eq (gradients D) F
  let R := InnerProductSpace.toDual ℝ (Vector D)
  refine ⟨R.symm g,?_,by rwa [R.symm.norm_map,hn]⟩
  intro z p hp
  let q : gradients D := ⟨p,⟨z,hp⟩⟩
  have he : g p = -⟪w,liftField D q⟫ := hg q
  rw [InnerProductSpace.toDual_symm_apply,he,neg_neg]
  exact h.independent hw hp (lift_grad D q)

theorem Represents.dual_bound {r : Vector D} (h : Represents w r) : dual D w ≤ ‖r‖ := by
  apply upper
  intro v p hv hn
  rw [h _ _ hv,abs_neg]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (unit_parts D hn).2)

end NonLocalLib.Kernel.RegionField
