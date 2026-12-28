module

public import NonLocalLib.Application.H7FifthSeparation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Density of strong loads by adjoint elliptic inversion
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
theorem dense_solves :
    Dense (Set.range (fun f => interval.embed hs ((elliptic hs hr).u f))) := by
  obtain ⟨B,F,hF,O,J⟩ := physical_bounds hs hr
  let P := elliptic hs hr
  let i := interval.embed hs
  let R := i.comp (inverseMap J P)
  change Dense (R.range : Set Pivot)
  have : CompleteSpace R.range.topologicalClosure := R.range.isClosed_topologicalClosure.completeSpace_coe
  rw [Submodule.dense_iff_topologicalClosure_eq_top,← Submodule.orthogonal_eq_bot_iff]
  apply (Submodule.eq_bot_iff _).mpr
  intro w hw
  have hp : 2*s-1 ∈ Ioo (1/2:ℝ) 1 := ⟨by linarith,by linarith [hs.2]⟩
  obtain ⟨k,hl⟩ := (reversed hs).edge hp
  have D := (direct hs).boundary paired (interval.sign hs) (interval.slope_onto hs)
  obtain ⟨u, hu⟩ := weak_exists O.weak.reverse (Axis.coefficient_pos hs.2) D.reverse hl w
  have hi : i u = 0 := by
    apply ext_inner_left ℝ
    intro f
    rw [inner_zero_right]
    have h₁ := (Submodule.mem_orthogonal _ _).mp hw (R f)
      (R.range.le_topologicalClosure (LinearMap.mem_range.mpr ⟨f,rfl⟩))
    have hx := hu (P.u f)
    rw [LinearMap.flip_apply,P.weak] at hx
    exact hx.trans ((real_inner_comm _ _).trans h₁)
  have hz : u=0 := (embedding_injective O J) (hi.trans i.map_zero.symm)
  apply separates hs
  intro y
  rw [← hu,hz,map_zero]
  rfl

#print axioms dense_solves

end Physical

end Interval

end NonLocalLib.Application.H7.Fifth
