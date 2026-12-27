module

public import NonLocalLib.Application.H7SideInterval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak equation in the derivative variable including the orientation sign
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
variable {L : Direction i m} {Rgt : Direction i (LinearMap.id-m)} {c F : ℝ}
variable {n : X →ₗ[ℝ] X} {T : Direction i n} {P : Response a i V} {e k : H}
open Slide

namespace WeakForm
variable (O : WeakForm a L T s c F)

include O in
theorem derivative (D : Ends L T e) (u v : X) :
    a u v = integralFactor s c * ⟪L.S.potential (1-(2*s-1)) (L.d u),L.d v⟫ := by
  have hp := sub_pos.mpr O.order.2
  rw [O.pairing,L.frac_eq,T.frac_eq,D.sign,
    ← L.S.pairing O.paired hp,L.S.compose hp hp,
    show (1-s)+(1-s) = 1-(2*s-1) by ring,inner_neg_right,real_inner_smul_left,
    integralFactor]
  ring

include O in
theorem load (D : Ends L T e) (f : H) (v : X) :
    ⟪f,i v⟫ = -⟪L.S.potential 1 f,L.d v⟫ := by
  rw [← L.primitive v,real_inner_comm,L.S.pairing O.paired one_pos,
    eq_sub_of_add_eq' (D.primitive f),inner_sub_right,real_inner_smul_right,D.zero,
    mul_zero,zero_sub,real_inner_comm]

omit [CompleteSpace H] in
theorem identify (J : Bounds a i B) (P : Response a i V)
    (f : H) (u : X) (h : ∀ v, a u v = ⟪f,i v⟫) : P.u f = u := by
  let w := P.u f-u
  have he : a w w = 0 := by
    change a (P.u f-u) w = _
    rw [map_sub a,LinearMap.sub_apply,P.weak,h,sub_self]
  have h₀ := J.lower w
  rw [he,mul_zero] at h₀
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm h₀ (sq_nonneg _))))

end WeakForm

end NonLocalLib.Application.H7.OneSided
