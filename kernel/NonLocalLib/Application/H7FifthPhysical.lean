module

public import NonLocalLib.Application.H7FifthBilinearForm
public import NonLocalLib.Application.H7FifthReadings

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · A concrete realization of the one-sided weak problem on (0,1)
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


def interval : Axis Pivot where
  S := forward
  R := backward
  e := unit
  x := coord
  y := complement
  plus _ := rfl
  short := prod_short
  short' := complement_short
  paired := paired
  horizontal := horizontal
  translate t _ := translate t
  translate' t _ := translate' t
  primitive := complement_identity
  mean := mean_identity

variable (hs : s ∈ Ioo (0:ℝ) 1)

def direct := reader (interval.left hs) (interval.right hs) rfl rfl rfl

def reversed := reverseReader (interval.left hs) (interval.right hs) rfl rfl rfl

-- claim: H7-t4-1@1
/-- The interval is L² of Lebesgue measure on (0,1], the derivative ranges
over the mean-zero slopes and the form is the negative pairing of the
Gamma-normalized one-sided derivatives. For this realization neither a
coercivity nor a solution-operator premise remains. Both rates are for
the L1 coefficients defined in (1.3). -/
theorem actual_interval (hr : 3/4 < s) :
    Estimates (interval.form hs) (direct hs) s :=
  interval.from_reading hs hr (direct hs) (reversed hs)

#print axioms actual_interval

end Physical

end Interval

end NonLocalLib.Application.H7.Fifth
