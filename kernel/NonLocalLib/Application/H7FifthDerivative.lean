module

public import NonLocalLib.Application.H7FifthPrimitive

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Caputo primitive and its pointwise derivative at every positive time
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


theorem caputo_balance (ha : 0 < α) (ha' : α < 1)
    {x y : ℝ → Pivot} (hx : Continuous x)
    (he : ∀ t, 0 < t → y t = realFractional α x t) (ht : 0 < t) :
    HasDerivAt (realFractional (1-α) y) (x t) t := by
  have heq : realFractional (1-α) y =ᶠ[𝓝 t] fun r => ∫ u in (0:ℝ)..r, x u := by
    filter_upwards [lt_mem_nhds ht] with r hr
    rw [← time_primitive (sub_pos.mpr ha') ha (sub_add_cancel _ _) hx hr]
    unfold realFractional
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    dsimp only
    rw [he _ (sub_pos.mpr hu.2)]
    rfl
  exact (intervalIntegral.integral_hasDerivAt_right (hx.intervalIntegrable 0 t)
    (hx.stronglyMeasurableAtFilter _ _) hx.continuousAt).congr_of_eventuallyEq heq

#print axioms caputo_balance

end Physical

end Interval

end NonLocalLib.Application.H7.Fifth
