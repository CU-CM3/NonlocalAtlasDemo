module

public import NonLocalLib.Application.H7FifthGraph

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · The integrated equation using only the printed strong-domain formula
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



/-- Integrated homogeneous evolution expressed using the explicit domain,
without a choice of a weak test space or a transform representation. -/
structure Solution (β α t : ℝ) (v : Pivot) (x : ℝ → Pivot) : Prop where
  cont : ContinuousOn x (Icc 0 t)
  trace : x 0 = v
  law : ∀ r ∈ Ioc 0 t, EllipticGraph β (realFractional α x r) (v-x r)

include hr in
theorem weak_iff_solution {v : Pivot} {x : ℝ → Pivot} :
    WeakEquation (interval.form hs) (interval.embed hs) α t v x ↔ Solution (2*s) α t v x := by
  constructor
  · intro h
    exact ⟨h.cont,h.trace,fun r h' => (graph_iff hs hr).mpr (h.weak r h')⟩
  intro h
  exact ⟨h.cont,h.trace,fun r h' => (graph_iff hs hr).mp (h.law r h')⟩

#print axioms weak_iff_solution

end Physical

end Interval

end NonLocalLib.Application.H7.Fifth
