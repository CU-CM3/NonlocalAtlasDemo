module

public import NonLocalLib.Application.P5Displacement
public import NonLocalLib.Application.P5Potential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P5 · Limits of the nonlinear existence assertion, journal edition (2014)

Every nonempty interior patch admits a nonzero smooth test. Put a
bounded even well on its L² observation and take zero external work.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P5

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.BondMinimum

variable {d : ℕ} {Ω U : Set (V d)} {ρ : ℝ → ℝ}

-- claim: P5-result-1@2
/-- Theorem 4.6, compact branch. Even a smooth bounded potential can
have two different minimizing states at zero load. This uses the graph
closure in (2.4) and does not contradict the existence conclusion. -/
theorem two_states [NeZero d] (h : Region Ω U ρ) (hu : (interior U).Nonempty)
    (hr : Singular d ρ) :
    ∃ (ψ : State Ω U ρ → ℝ) (K : ℝ), (∀ u, -K ≤ ψ u ∧ ψ u ≤ 0) ∧
      ContinuousThrough (J Ω U ρ) ψ ∧ ContDiff ℝ ⊤ ψ ∧
      ∃ u, u ≠ -u ∧ Minimum ψ 0 u ∧ Minimum ψ 0 (-u) :=
  two_physical (S Ω U ρ) (J Ω U ρ) (fun u => energy ρ (J Ω U ρ u))
    h.sq h.coerc (h.compactJ hr) (h.nonzero hu)

#print axioms two_states

end NonLocalLib.Application.P5
