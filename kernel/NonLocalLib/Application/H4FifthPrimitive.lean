module

public import NonLocalLib.Application.H4FifthSecond
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Continuous Dirichlet inversion for one spatial coordinate
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real Modes
namespace Interval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b z : ℝ} {ρ u v p : ℝ → ℝ} {y : ℝ → E}

def advance (a : ℝ) (y : ℝ → E) (z : ℝ) := ∫ r in a..z, y r

def shift (a b : ℝ) (ρ : ℝ → ℝ) (y : ℝ → E) :=
  (∫ r in a..b, ρ r)⁻¹ • (∫ r in a..b, ρ r • advance a y r)

def flux (a b : ℝ) (ρ : ℝ → ℝ) (y : ℝ → E) (z : ℝ) :=
  advance a y z - shift a b ρ y

def potential (a b : ℝ) (ρ : ℝ → ℝ) (y : ℝ → E) (z : ℝ) :=
  advance a (fun r => ρ r • flux a b ρ y r) z

theorem advance_deriv (hy : Continuous y) (a z : ℝ) :
    HasDerivAt (advance a y) (y z) z :=
  intervalIntegral.integral_hasDerivAt_right (hy.intervalIntegrable _ _)
    (hy.stronglyMeasurable.stronglyMeasurableAtFilter) hy.continuousAt

theorem advance_cont (hy : Continuous y) (a : ℝ) : Continuous (advance a y) :=
  continuous_iff_continuousAt.mpr fun z => (advance_deriv hy a z).continuousAt

theorem flux_deriv (hy : Continuous y) (a b : ℝ) (ρ : ℝ → ℝ) (z : ℝ) :
    HasDerivAt (flux a b ρ y) (y z) z :=
  (advance_deriv hy a z).sub_const _

theorem flux_cont (hy : Continuous y) (a b : ℝ) (ρ : ℝ → ℝ) : Continuous (flux a b ρ y) :=
  (advance_cont hy a).sub continuous_const

theorem potential_deriv (hy : Continuous y) (a b : ℝ) (hρ : Continuous ρ) (z : ℝ) :
    HasDerivAt (potential a b ρ y) (ρ z • flux a b ρ y z) z :=
  advance_deriv (hρ.smul (flux_cont hy _ _ _)) a z

theorem positive (hab : a < b) (hρ : Continuous ρ) (hp : ∀ z, 0 < ρ z) :
    0 < ∫ r in a..b, ρ r :=
  intervalIntegral.integral_pos hab hρ.continuousOn (fun r _ => (hp r).le)
    ⟨a,left_mem_Icc.mpr hab.le,hp a⟩

#print axioms potential_deriv

end Interval

end NonLocalLib.Application.H4.Fifth
