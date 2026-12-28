module

public import NonLocalLib.Application.H4FifthSpaceCaputo
public import NonLocalLib.Application.H4FifthWeakSquare
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Testing continuous functions in a complete L² system
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real Modes
namespace Unique
variable {D : Type*} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D] [CompactSpace D]
    {ν : Measure D} [IsFiniteMeasure ν]
    {B : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)} {φ : ℕ → C(D,ℝ)}
    {u v d e : ℝ × D → ℝ} {β t : ℝ} {μ : ℕ → ℝ} {f : ℕ → D → ℝ}

/-- Coordinate functional associated to the L² eigenbasis. -/
def coefficient (B : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)) (n : ℕ) : C(D,ℝ) →L[ℝ] ℝ :=
  (innerSL ℝ (B n)).comp (ContinuousMap.toLp 2 ν ℝ)

theorem coefficient_repr (B : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)) (n : ℕ) (g : C(D,ℝ)) :
    coefficient B n g = B.repr (ContinuousMap.toLp 2 ν ℝ g) n := by
  rw [B.repr_apply_apply]
  rfl

theorem complete [ν.IsOpenPosMeasure] (B : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)) :
    Separates (coefficient B) := by
  intro x y h
  apply ContinuousMap.toLp_injective (p:=2) (μ:=ν) (𝕜:=ℝ)
  apply B.repr.injective
  apply lp.ext
  funext n
  rw [← coefficient_repr,← coefficient_repr,h n]

/-- Continuous representatives of the basis classes. -/
def Represents (B : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)) (φ : ℕ → C(D,ℝ)) :=
  ∀ n, ContinuousMap.toLp 2 ν ℝ (φ n) = B n

namespace Represents
variable (b : Represents B φ)
include b

theorem integral (n : ℕ) (g : C(D,ℝ)) :
    coefficient B n g = ∫ z, φ n z * g z ∂ν := by
  rw [coefficient_repr,B.repr_apply_apply,← b n,MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) ν (φ n),
    ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) ν g] with z hz hg
  rw [hz,hg,Real.inner_apply]

theorem orthogonal (n m : ℕ) :
    coefficient B n (φ m) = if n=m then 1 else 0 := by
  rw [coefficient_repr,b m,B.repr_self]
  by_cases h : n = m
  · subst n
    rw [lp.single_apply_self,ite_eq_left rfl]
  rw [lp.single_apply_ne _ _ _ h,ite_eq_right h]

#print axioms orthogonal

end Represents
end Unique

end NonLocalLib.Application.H4.Fifth
