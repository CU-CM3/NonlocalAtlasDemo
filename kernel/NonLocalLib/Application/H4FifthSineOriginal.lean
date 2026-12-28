module

public import NonLocalLib.Application.H4FifthMotion
public import NonLocalLib.Application.H4FifthFormula
public import NonLocalLib.Application.H4FifthBrownianAll
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Interval representation using the pathwise definition of exit
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real Modes NonLocalLib.Application.H4.Fifth.Unique
namespace Interval
namespace Sine
variable {M : ℝ} {ν : Measure (Icc 0 M)} [IsFiniteMeasure ν]
open Stop
variable {Ξ : Type*} [MeasurableSpace Ξ] {R : Measure Ξ} [IsProbabilityMeasure R]
    {τ : Ξ → ℝ} {X : Ξ × ℝ → ℝ} {z : Icc 0 M} {t : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {β : ℝ} {hM : 0 < M}
    {g y : C(Icc 0 M,ℝ)} {v : Icc 0 M → ℝ}
    {B : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)} {u d : ℝ × Icc 0 M → ℝ}

open ProbabilityTheory

omit [IsProbabilityMeasure R] in
theorem actual_exit (hM : 0 < M) (b : Motion R X z.val) :
    ∀ᵐ ω ∂R, ∀ s ≥ 0, s < time M X ω ↔
      NonLocalLib.Application.H4.Fifth.alive (Ioo 0 M) (fun r => X (ω,r)) s := by
  filter_upwards [b.finite hM] with ω he
  exact fun s _ => survives (b.paths ω) he s

omit [IsProbabilityMeasure R] in
theorem marginal_zero (b : Motion R X 0) (ht : 0 < t) :
    R.map (fun ω => X (ω,t)) = gaussianReal 0 (2*t).toNNReal := by
  have hh : (fun ω => X (ω,t)) =ᵐ[R] increment X 0 t := by
    filter_upwards [b.start] with ω hω
    rw [increment,hω,sub_zero]
  rw [Measure.map_congr hh,b.normal 0 t le_rfl ht.le,sub_zero]

def datum (hM : 0 < M) (g : C(Icc 0 M,ℝ)) (r : ℝ) := g (projIcc 0 M hM.le r)

namespace Datum

variable (a : Datum hM ν g v)
include a

-- claim: H4-t3-1@1
/-- The classical interval case of (3.1) from the original Brownian
motion. The first exit is defined as an infimum, and no exit law,
spectral basis or deterministic heat expansion is postulated. -/
theorem classical_fractional (H : Stable P U β) :
    ∃ u d : ℝ × Icc 0 M → ℝ, Wave β u d ∧ FractionalProblem hM ν β g u d ∧
      (∀ r > 0, ∀ w, IntervalIntegrable (fun q => kernel β q • d (r-q,w)) volume 0 r) ∧
      (∀ u' d', FractionalProblem hM ν β g u' d' →
        ∀ r > 0, ∀ w, u' (r,w) = u (r,w)) ∧
      ∀ z : Icc 0 M, ∀ X : Ξ × ℝ → ℝ, Motion R X z.val →
        ∀ t > 0, u (t,z) =
          ∫ p : Ξ × Ω, killed X (time M X) (datum hM g) (p.1,inverse (U p.2) t) ∂R.prod P := by
  obtain ⟨u,d,hq,hp,hi,hu,he⟩ := a.fractional (R:=R) H
  exact ⟨u,d,hq,hp,hi,hu,fun z X b t ht => he z X _ (exit_interval hM b) t ht⟩

#print axioms classical_fractional

end Datum
end Sine
end Interval

end NonLocalLib.Application.H4.Fifth
