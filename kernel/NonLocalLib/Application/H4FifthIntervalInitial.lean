module

public import NonLocalLib.Application.H4FifthIntervalTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Recovering the modal identity for initial data from the actual differential equation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {β a t : ℝ}
open Real Modes NonLocalLib.Application.H4.Fifth.Unique
namespace Interval
variable {a b z : ℝ} {ρ : ℝ → ℝ} {μ : ℕ → ℝ} {φ : ℕ → C(Icc a b,ℝ)}
    {ν : Measure (Icc a b)} [IsFiniteMeasure ν]
    {B : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)}
    {g y : C(Icc a b,ℝ)}

namespace Spectrum

variable (s : Spectrum a b ρ μ φ)

/-- The interval data require no assumption about Fourier coefficients
of the first operator beyond the original uniform absolute series. -/
structure Regular (s : Spectrum a b ρ μ φ) (B : HilbertBasis ℕ ℝ (Lp ℝ 2 ν))
    (g y : C(Icc a b,ℝ)) : Prop where
  measure : ν = domain s.strict
  representative : Represents B φ
  gap : ∃ c > 0, ∀ n, c ≤ μ n
  initial : Profile a b s.strict ρ g y
  absolute : ∃ A : Icc a b → ℝ, TendstoUniformly
    (fun k z => ∑ n ∈ Finset.range k, |coefficient B n y * φ n z|) A atTop

namespace Regular

-- claim: H4-t3-1@1
/-- Initial data for (3.1) on an interval. The Fourier coefficients of
the initial Laplacian follow by Green's formula with ρ identically one.
The same calculation covers a variable divergence coefficient. -/
theorem input {s : Spectrum a b ρ μ φ} (reg : Regular s B g y) :
    Input B φ μ g y := by
  refine ⟨reg.representative,reg.gap,?_,reg.absolute⟩
  intro n
  have ht := s.test reg.initial n
  rw [← reg.measure] at ht
  rw [reg.representative.integral,reg.representative.integral]
  exact ht

#print axioms input

end Regular

end Spectrum
end Interval

end NonLocalLib.Application.H4.Fifth
