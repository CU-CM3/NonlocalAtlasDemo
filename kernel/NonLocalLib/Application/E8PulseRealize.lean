module

public import NonLocalLib.Application.E8PathsEvolution
public import NonLocalLib.Application.B8JumpSigns
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import NonLocalLib.Application.E8PulseSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E8 · Construction of the isometric energy coordinates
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

theorem realize (ha : 0 < α) (ha' : α < 1) (hc : 0 < c) :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : InnerProductSpace ℝ Y)
      (_ : CompleteSpace Y) (J : Y →L[ℝ] H), Realizes α c J := by
  let _ : CompleteSpace (source α c) :=
    (graph_closed _ _ _).isComplete.completeSpace_coe
  obtain ⟨_,he⟩ := embedding ha hc
  have hcl := he.isClosed_range (gradient α c).uniformContinuous
  let U := ContinuousLinearMap.equivRange he.injective hcl
  let Y := (gradient α c).toLinearMap.range
  let _ : CompleteSpace Y := hcl.isComplete.completeSpace_coe
  let J := (field α c).comp U.symm.toContinuousLinearMap
  refine ⟨Y,inferInstance,inferInstance,inferInstance,J,ha,ha',hc,?_,?_⟩
  · intro u
    rw [V,graph_iff (measurable _ _) (nonneg _ hc)]
    constructor
    · rintro ⟨p,hp⟩
      let z : source α c := ⟨WithLp.toLp 2 (u,p),hp⟩
      refine ⟨U z,?_⟩
      change field α c (U.symm (U z)) = u
      rw [U.symm_apply_apply]
      rfl
    · rintro ⟨x,rfl⟩
      exact ⟨_,belongs (U.symm x)⟩
  · intro x y
    obtain ⟨a,rfl⟩ := U.surjective x
    obtain ⟨b,rfl⟩ := U.surjective y
    change ⟪gradient α c a,gradient α c b⟫ =
      form (kernel α c) (field α c (U.symm (U b))) (field α c (U.symm (U a)))
    rw [U.symm_apply_apply,U.symm_apply_apply]
    exact identify (nonneg _ hc) (belongs b) (belongs a)

#print axioms realize

end NonLocalLib.Application.E8.Pulse
