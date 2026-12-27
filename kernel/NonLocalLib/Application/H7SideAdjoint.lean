module

public import NonLocalLib.Application.H7SideTranslate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adjointness and linearity of the left and right one-sided integrals
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
    {B R W h β δ s α : ℝ} {m : X →ₗ[ℝ] X}
variable [CompleteSpace H] {t p q : ℝ}

namespace Slide
variable (S : Slide H)

def Paired (T : Slide H) : Prop := ∀ t, 0 ≤ t → ∀ u v, ⟪S.move t u,v⟫ = ⟪u,T.move t v⟫

omit [CompleteSpace H] in
theorem Paired.symm {S T : Slide H} (h : S.Paired T) : T.Paired S := by
  intro t ht u v
  rw [real_inner_comm,← h t ht,real_inner_comm]

theorem pairing {T : Slide H} (h : S.Paired T) (hp : 0 < p) (u v : H) :
    ⟪S.potential p u,v⟫ = ⟪u,T.potential p v⟫ := by
  rw [real_inner_comm,potential,potential,← innerSL_apply_apply,← innerSL_apply_apply,
    ← (innerSL ℝ v).intervalIntegral_comp_comm (S.field_int hp u _ _),
    ← (innerSL ℝ u).intervalIntegral_comp_comm (T.field_int hp v _ _)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  simp only [field,innerSL_apply_apply,real_inner_smul_right]
  rw [real_inner_comm (S.move t u),h t ht.1]

def op (hp : 0 < p) : H →ₗ[ℝ] H where
  toFun := S.potential p
  map_add' u v := by
    unfold potential
    rw [← intervalIntegral.integral_add (S.field_int hp u 0 1) (S.field_int hp v _ _)]
    simp only [field,map_add,smul_add]
  map_smul' r u := by
    unfold potential
    rw [RingHom.id_apply,← intervalIntegral.integral_smul]
    simp only [field,map_smul,smul_comm r]

omit [CompleteSpace H] in
theorem op_eq (hp : 0 < p) (u : H) : S.op hp u = S.potential p u := rfl

end Slide

end NonLocalLib.Application.H7.OneSided
