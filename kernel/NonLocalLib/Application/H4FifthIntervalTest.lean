module

public import NonLocalLib.Application.H4FifthIntervalMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The exact Green test for a classical interval competitor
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

/-- The continuous profiles and their flux equation inside the
interval, with both endpoint values encoded separately. -/
def Profile (a b : ℝ) (hab : a < b) (ρ : ℝ → ℝ) (u v : C(Icc a b,ℝ)) :=
  let pr := projIcc a b hab.le
  u (pr a) = 0 ∧ u (pr b) = 0 ∧
  ClassicalOn a b ρ (fun r => u (pr r)) (fun r => v (pr r))

namespace Spectrum

variable (s : Spectrum a b ρ μ φ)

theorem test {x v : C(Icc a b,ℝ)} (h : Profile a b s.strict ρ x v)
    (n : ℕ) :
    (∫ z, φ n z * v z ∂domain s.strict) =
      -μ n * (∫ z, φ n z * x z ∂domain s.strict) := by
  let pr := projIcc a b s.strict.le
  obtain ⟨hl,hr,hc⟩ := h
  have hx : Continuous (fun z => x (pr z)) := x.continuous.comp continuous_projIcc
  have hv : Continuous (fun z => v (pr z)) := v.continuous.comp continuous_projIcc
  obtain ⟨p,hp⟩ := hc.system s.cont s.positive hx hv hl hr
  obtain ⟨q,hq⟩ := s.eigen n
  have h₁ : Continuous (fun z => φ n z * v z) := (φ n).continuous.mul v.continuous
  have h₂ : Continuous (fun z => φ n z * x z) := (φ n).continuous.mul x.continuous
  rw [domain_integral s.strict h₁,domain_integral s.strict h₂,hp.green hq s.strict,
    ← intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_of_le s.strict.le,intervalIntegral.integral_of_le s.strict.le]
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro z _
  dsimp only
  ring

#print axioms test

end Spectrum
end Interval

end NonLocalLib.Application.H4.Fifth
