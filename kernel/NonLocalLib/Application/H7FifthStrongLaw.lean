module

public import NonLocalLib.Application.H7FifthTimeLaw
public import NonLocalLib.Application.H7FifthBoundedInverse

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · The operator-domain solution has the Caputo derivative in L²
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



include hs hr

-- claim: H7-t4-1@1
/-- For smooth data, the Caputo primitive of the solution decrement
has derivative Ax. This form of the derivative applies at every t>0. -/
theorem strong_caputo (ha : 0 < α) (ha' : α < 1) {v f : Pivot} {x : ℝ → Pivot}
    (hv : EllipticGraph (2*s) v f) (he : ∀ t, Solution (2*s) α t v x) :
    ∃ y : ℝ → Pivot, Continuous y ∧ ∀ t, 0 < t →
      EllipticGraph (2*s) (x t) (y t) ∧
      HasDerivAt (realFractional (1-α) (fun r => v-x r)) (y t) t := by
  obtain ⟨_,_,_,_,J⟩ := physical_bounds hs hr
  obtain ⟨y,hy,he',_⟩ := rough_exists hs hr ha ha' f
  let L := inverse hs hr J
  have eq (r : ℝ) (hr' : 0 < r) : x r = L (y r) :=
    dist_le_zero.mp ((dependence hs hr ha ha' (he r)
      (operator_solution hs hr ha hv hy he' J r) hr'.le).trans_eq (dist_self v))
  refine ⟨y,hy,?_⟩
  intro t ht
  refine ⟨(invert_weak hs hr J).mpr (eq _ ht).symm,?_⟩
  apply caputo_balance ha ha' hy _ ht
  intro r hr'
  have hi : L f = v := (invert_weak hs hr J).mp hv
  rw [eq r hr',← hi,← map_sub]
  exact (invert_weak hs hr J).mp ((he' r).law r ⟨hr',le_rfl⟩)

#print axioms strong_caputo

end Physical

end Interval

end NonLocalLib.Application.H7.Fifth
