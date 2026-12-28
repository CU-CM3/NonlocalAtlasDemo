module

public import NonLocalLib.Application.H7FifthDerivative

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Differential consequences for every L² initial datum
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
/-- For every real L² solution the complementary fractional integral
of A⁻¹(v−x) has derivative x, pointwise at positive times. -/
theorem inverse_caputo (ha : 0 < α) (ha' : α < 1) {v : Pivot} {x : ℝ → Pivot}
    (hx : Continuous x) (he : ∀ t, Solution (2*s) α t v x) (ht : 0 < t) :
    HasDerivAt (realFractional (1-α)
      (fun r => interval.embed hs ((elliptic hs hr).u (v-x r)))) (x t) t := by
  apply caputo_balance ha ha' hx _ ht
  intro r hr'
  exact graph_unique (elliptic_spec hs hr _) ((he r).law r ⟨hr',le_rfl⟩)

#print axioms inverse_caputo

end Physical

end Interval

end NonLocalLib.Application.H7.Fifth
