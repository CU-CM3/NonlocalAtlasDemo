module

public import NonLocalLib.Application.H7SideOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orientation and first derivative data on a Dirichlet interval

Here e represents the function one. Zero-trace derivatives range over its orthogonal
complement. The arbitrary orientation of the second coordinate avoids a change of
spaces when passing to the adjoint.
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

structure Ends (L : Direction i m) (T : Direction i n) (e : H) : Prop where
  unit : ‖e‖ = 1
  sign : ∀ u, T.d u = - L.d u
  zero : ∀ u, ⟪L.d u,e⟫ = 0
  lift : ∀ v, ⟪v,e⟫ = 0 → ∃ u, L.d u = v
  primitive : ∀ v, L.S.potential 1 v + T.S.potential 1 v = ⟪v,e⟫ • e

structure WeakForm (a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (L : Direction i m) (T : Direction i n)
    (s c F : ℝ) : Prop where
  order : s ∈ Ioo (0:ℝ) 1
  paired : L.S.Paired T.S
  pairing : ∀ u v, a u v = -c * ⟪L.frac order.2 u,T.frac order.2 v⟫
  left : ∀ u, ‖L.frac order.2 u‖ ≤ F * ‖u‖
  right : ∀ v, ‖T.frac order.2 v‖ ≤ F * ‖v‖

omit [CompleteSpace H] in
theorem Ends.reverse (D : Ends L T e) : Ends T L e where
  unit := D.unit
  sign u := by rw [D.sign,neg_neg]
  zero u := by rw [D.sign,inner_neg_left,D.zero,neg_zero]
  lift v hv := by
    obtain ⟨u,h⟩ := D.lift (-v) (by rw [inner_neg_left,hv,neg_zero])
    exact ⟨u,by rw [D.sign,h,neg_neg]⟩
  primitive v := by rw [add_comm,D.primitive]

omit [CompleteSpace H] in
theorem WeakForm.reverse (O : WeakForm a L T s c F) : WeakForm a.flip T L s c F where
  order := O.order
  paired := O.paired.symm
  pairing u v := by rw [LinearMap.flip_apply,O.pairing,real_inner_comm]
  left := O.right
  right := O.left

omit [CompleteSpace H] in
theorem Oriented.weak (O : Oriented a L Rgt s c F) : WeakForm a L Rgt s c F :=
  ⟨O.order,O.paired,O.pairing,O.left,O.right⟩

def integralFactor (s c : ℝ) := c * betaValue (1-s) (1-s)

def slopeFactor (s c : ℝ) := integralFactor s c * betaValue (1-(2*s-1)) (2*s-1)

theorem slopeFactor_pos (hs : s ∈ Ioo (3/4:ℝ) 1) (hc : 0 < c) :
    0 < slopeFactor s c := by
  obtain ⟨h₁,h₂⟩ := hs
  have k : 1-s ∈ Ioc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  exact mul_pos (mul_pos hc (beta_pos k k))
    (beta_pos ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩)

end NonLocalLib.Application.H7.OneSided
