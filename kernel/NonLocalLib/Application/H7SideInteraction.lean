module

public import NonLocalLib.Application.H7SideProductRule
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower order of the commutator in the two-sided variational pairing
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

structure Oriented (a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (L : Direction i m)
    (Rgt : Direction i (LinearMap.id-m)) (s c F : ℝ) : Prop where
  order : s ∈ Ioo (0:ℝ) 1
  paired : L.S.Paired Rgt.S
  horizontal : ∀ u v, ⟪L.x u,v⟫ + ⟪u,Rgt.x v⟫ = ⟪u,v⟫
  pairing : ∀ u v, a u v = -c * ⟪L.frac order.2 u,Rgt.frac order.2 v⟫
  left : ∀ u, ‖L.frac order.2 u‖ ≤ F * ‖u‖
  right : ∀ v, ‖Rgt.frac order.2 v‖ ≤ F * ‖v‖

namespace Oriented
variable (O : Oriented a L Rgt s c F)

omit [CompleteSpace H] in
theorem identity (u v : X) :
    a (m u) v - a u (m v) =
    -c * (⟪L.frac O.order.2 (m u) - L.x (L.frac O.order.2 u),Rgt.frac O.order.2 v⟫ +
      ⟪L.frac O.order.2 u,Rgt.frac O.order.2 (v-m v) - Rgt.x (Rgt.frac O.order.2 v)⟫) := by
  rw [O.pairing,O.pairing,inner_sub_left,inner_sub_right,map_sub,inner_sub_right]
  have h := O.horizontal (L.frac O.order.2 u) (Rgt.frac O.order.2 v)
  rw [← h]
  ring

include O in
theorem commutator (hf : 0 ≤ F) (hb : |c| * (s/(1-s)) * F ≤ B) :
    Commutator a i m B := by
  intro u v
  rw [O.identity,abs_mul,abs_neg]
  have hs := O.order
  have hn := hs.1
  have ht := sub_pos.mpr hs.2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (by positivity))
  refine le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)) ?_
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul (L.product_bound hs u) (O.right v)
      (norm_nonneg _) (by positivity)))
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul (O.left u) (Rgt.product_bound hs v)
      (norm_nonneg _) (by positivity)))) (abs_nonneg _)) ?_
  exact le_of_eq (by ring)

#print axioms commutator
end Oriented

end NonLocalLib.Application.H7.OneSided
