module

public import NonLocalLib.Kernel.RegionEvolution
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A mean-zero datum acts on gradients

Assume the Poincaré–Wirtinger inequality on the region. Pairing with
an equal-mean difference is then a well-defined bounded functional on
the gradient range. The range need not be closed for this argument.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.RegionField

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase RadialMass

variable {d : ℕ}

variable (D : Region d)

def Poincare (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ u p, (grad D).test u p →
    ‖u - Const (vol D) (FinitePhase.average (vol D) u)‖ ≤ C * ‖p‖

theorem grad_add {u v : Field D} {p q : Vector D} (hu : (grad D).test u p)
    (hv : (grad D).test v q) : (grad D).test (u+v) (p+q) := by
  intro i a b h
  change ⟪u+v,b⟫ = -⟪p i + q i,a⟫
  rw [inner_add_left,inner_add_left,hu i a b h,hv i a b h,neg_add]

theorem grad_smul (c : ℝ) {u : Field D} {p : Vector D} (hu : (grad D).test u p) :
    (grad D).test (c • u) (c • p) := by
  intro i a b h
  change ⟪c • u,b⟫ = -⟪c • p i,a⟫
  rw [real_inner_smul_left,real_inner_smul_left,hu i a b h,mul_neg]

def gradients : Submodule ℝ (Vector D) where
  carrier := {p | ∃ u, (grad D).test u p}
  add_mem' := by
    rintro _ _ ⟨_,hu⟩ ⟨_,hv⟩
    exact ⟨_,grad_add D hu hv⟩
  zero_mem' := ⟨_,grad_const D 0⟩
  smul_mem' := by
    rintro c _ ⟨_,hu⟩
    exact ⟨_,grad_smul D c hu⟩

def liftField (p : gradients D) : Field D := Classical.choose p.property

theorem lift_grad (p : gradients D) : (grad D).test (liftField D p) p.val :=
  Classical.choose_spec p.property

variable {D} {C : ℝ} {w : Field D}

theorem Poincare.estimate (h : Poincare D C) (hw : FinitePhase.average (vol D) w = 0)
    {u : Field D} {p : Vector D} (hu : (grad D).test u p) :
    |⟪w,u⟫| ≤ C * ‖w‖ * ‖p‖ := by
  have hz : ⟪Const (vol D) 1,w⟫ = 0 := by
    change ((vol D).real univ)⁻¹ * ⟪Const (vol D) 1,w⟫ = 0 at hw
    exact (mul_eq_zero.mp hw).resolve_left (inv_ne_zero (FinitePhase.mass_pos _).ne')
  have he : ⟪w,u - Const (vol D) (FinitePhase.average (vol D) u)⟫ = ⟪w,u⟫ := by
    rw [inner_sub_right,const_smul,real_inner_smul_right,real_inner_comm (Const (vol D) 1),hz,
      mul_zero,sub_zero]
  rw [← he]
  refine (abs_real_inner_le_norm _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left (h.2 u p hu) (norm_nonneg w)).trans_eq (by ring)

theorem Poincare.independent (h : Poincare D C) (hw : FinitePhase.average (vol D) w = 0)
    {u v : Field D} {p : Vector D} (hu : (grad D).test u p) (hv : (grad D).test v p) :
    ⟪w,u⟫ = ⟪w,v⟫ := by
  have he := h.estimate hw ((grad D).sub hu hv)
  rw [inner_sub_right,sub_self,norm_zero,mul_zero,abs_nonpos_iff,sub_eq_zero] at he
  exact he

end NonLocalLib.Kernel.RegionField
