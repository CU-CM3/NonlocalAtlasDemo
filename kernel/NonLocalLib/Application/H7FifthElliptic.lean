module

public import NonLocalLib.Application.H7FifthInverses

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Constructing both elliptic solution operators from the interval data
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open NonLocalLib.Application.H7.OneSided
open Real Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {K d θ α τ t R r φ : ℝ}
open NonLocalLib.Application.H9Continue
open NonLocalLib.Kernel.SectorIntegral
open Direction Power UnitGrid
open NonLocalLib.Application.H7Continue (b)
variable {X H Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
  {B s c F : ℝ} {m : X →ₗ[ℝ] X}
variable {Z : Coordinates H E} {P : Response a i V}
open Slide
variable [CompleteSpace H] {L : Direction i m}
  {Rgt : Direction i (LinearMap.id-m)} {e k : H}
  {m' : X →ₗ[ℝ] X} {M : Direction i m'}


theorem weak_exists (O : WeakForm a L M s c F) (hc : 0 < c)
    (D : Ends L M e) (Z : Power L e k (2*s-1)) (f : H) :
    ∃ u, ∀ v, a u v = ⟪f,i v⟫ := by
  have hs : s ∈ Ioo (3/4:ℝ) 1 := ⟨by linarith [Z.order.1],O.order.2⟩
  have hx := slopeFactor_pos hs hc
  obtain ⟨u,hu⟩ := D.lift ((slopeFactor s c)⁻¹ • adjusted L.S (2*s-1) e k f)
    (by rw [real_inner_smul_left,Z.adjust_zero,mul_zero])
  refine ⟨u,?_⟩
  intro v
  rw [O.derivative D,O.load D,hu,L.S.potential_smul (sub_pos.mpr Z.order.2),
    Z.adjust_integral,real_inner_smul_left,real_inner_smul_left,inner_sub_left,
    real_inner_smul_left,real_inner_comm _ e,D.zero,mul_zero,zero_sub]
  unfold slopeFactor at *
  field_simp
  rw [mul_div_cancel_left₀ _ hx.ne']

def weakResponse (O : WeakForm a L M s c F) (hc : 0 < c)
    (D : Ends L M e) (Z : Power L e k (2*s-1)) (J : Bounds a i B)
    (G : TrialSpace Y i V) : Response a i V where
  u f := (weak_exists O hc D Z f).choose
  uh f := G.inject (G.ritz J (weak_exists O hc D Z f).choose)
  weak f := (weak_exists O hc D Z f).choose_spec
  test f v hv := (G.ritz_member J _ hv).trans ((weak_exists O hc D Z f).choose_spec v)
  member _ := G.member _

-- claim: H7-t4-1@1
/-- Both sides of the nonsymmetric Galerkin theory are now constructed
from the real interval data. Neither response is an independent hypothesis. -/
theorem responses_exist (hs : s ∈ Ioo (3/4:ℝ) 1)
    (O : Oriented a L Rgt s c F) (hc : 0 < c) (J : Bounds a i B)
    (A : Reading L Rgt e) (A' : Reading Rgt L e)
    (sign : ∀ u, Rgt.d u = - L.d u)
    (lift : ∀ v, ⟪v,e⟫ = 0 → ∃ u, L.d u = v)
    (G : TrialSpace Y i V) :
    Nonempty (Response a i V) ∧ Nonempty (Response a.flip i V) := by
  have hp : 2*s-1 ∈ Ioo (1/2:ℝ) 1 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  obtain ⟨k,hk⟩ := A.edge hp
  obtain ⟨l,hl⟩ := A'.edge hp
  have D := A.boundary O.paired sign lift
  exact ⟨⟨weakResponse O.weak hc D hk J G⟩,⟨weakResponse O.weak.reverse hc D.reverse hl J.flip G⟩⟩

#print axioms responses_exist

end NonLocalLib.Application.H7.Fifth
