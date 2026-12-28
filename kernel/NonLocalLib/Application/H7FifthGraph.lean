module

public import NonLocalLib.Application.H7FifthStrong

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Exact correspondence with the domain specified next to (4.4)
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
variable {Z : Coordinates H E}
open Slide
variable [CompleteSpace H] {L : Direction i m}
  {Rgt : Direction i (LinearMap.id-m)} {e k : H}
  {m' : X →ₗ[ℝ] X} {M : Direction i m'}
variable {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {p q a₀ b₀ r₀ : ℝ}
namespace Interval
namespace Physical
variable (hs : s ∈ Ioo (0:ℝ) 1) (hr : 3/4 < s)



include hr
theorem physical_bounds :
    ∃ B F : ℝ, 0 ≤ F ∧ Oriented (interval.form hs) (interval.left hs) (interval.right hs)
      s (Axis.coefficient s) F ∧
      Bounds (interval.form hs) (interval.embed hs) B :=
  Energy.form_bounds (direct hs) (reversed hs) ⟨by linarith,hs.2⟩ (Axis.coefficient_pos hs.2)
    paired (interval.sign hs) (fun _ _ => rfl) (interval.norm_eq hs) horizontal

theorem physical_solve (f : Pivot) :
    ∃ u : interval.domain hs,
      (∀ y, interval.form hs u y = ⟪f,interval.embed hs y⟫) ∧
      EllipticGraph (2*s) (interval.embed hs u) f := by
  obtain ⟨_,_,_,O,_⟩ := physical_bounds hs hr
  have hc := Axis.coefficient_pos hs.2
  have hp : 2*s-1 ∈ Ioo (1/2:ℝ) 1 := ⟨by linarith,by linarith [hs.2]⟩
  obtain ⟨k,Z⟩ := (direct hs).edge hp
  have D := (direct hs).boundary paired (interval.sign hs) (interval.slope_onto hs)
  have hx := slopeFactor_pos (show s ∈ Ioo (3/4:ℝ) 1 from ⟨hr,hs.2⟩) hc
  obtain ⟨u,hu⟩ := D.lift ((slopeFactor s (Axis.coefficient s))⁻¹ •
    Power.adjusted (interval.left hs).S (2*s-1) unit k f)
    (by rw [real_inner_smul_left,Z.adjust_zero,mul_zero])
  refine ⟨u,?_,?_⟩
  · intro v
    rw [O.weak.derivative D,O.weak.load D,hu,(interval.left hs).S.potential_smul (sub_pos.mpr Z.order.2),
      Z.adjust_integral,real_inner_smul_left,real_inner_smul_left,inner_sub_left,
      real_inner_smul_left,real_inner_comm _ unit,D.zero,mul_zero,zero_sub]
    unfold slopeFactor at *
    field_simp
    rw [mul_div_cancel_left₀ _ hx.ne']
  rw [← (interval.left hs).primitive,hu,slope_normalization ⟨hr,hs.2⟩]
  have h := explicit_graph (show 0 < 2*s-1 by linarith) f k Z.primitive.symm
  rw [sub_add_cancel] at h
  exact h

-- claim: H7-t4-1@1
/-- For the explicit one-sided domain in the paper, membership with load f
is equivalent to having a weak representative on the constructed core. -/
theorem graph_iff {v f : Pivot} :
    EllipticGraph (2*s) v f ↔ ∃ u : interval.domain hs,
      interval.embed hs u = v ∧ ∀ y, interval.form hs u y = ⟪f,interval.embed hs y⟫ := by
  obtain ⟨u,hu,he⟩ := physical_solve hs hr f
  constructor
  · intro hv
    exact ⟨u,graph_unique he hv,hu⟩
  rintro ⟨w,rfl,hw⟩
  obtain ⟨_,_,_,_,J⟩ := physical_bounds hs hr
  have h := J.lower (u-w)
  rw [map_sub (interval.form hs),LinearMap.sub_apply,hu,hw,sub_self,mul_zero] at h
  have huw := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (h.antisymm (sq_nonneg _))))
  rw [← huw]
  exact he

#print axioms graph_iff

end Physical

end Interval

end NonLocalLib.Application.H7.Fifth
