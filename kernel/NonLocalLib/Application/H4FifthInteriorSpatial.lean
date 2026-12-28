module

public import NonLocalLib.Application.H4FifthInteriorGreen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Integrable interior sources against all Sturm–Liouville modes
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
variable {a b z : ℝ} {ρ : ℝ → ℝ} {μ : ℕ → ℝ} {φ : ℕ → C(Icc a b,ℝ)}
    {ν : Measure (Icc a b)} [IsFiniteMeasure ν]

namespace Spectrum

variable (s : Spectrum a b ρ μ φ)

theorem test_interior {x : C(Icc a b,ℝ)} {v : Icc a b → ℝ}
    (h : InteriorProfile a b s.strict ρ x v)
    (n : ℕ) (hi : Integrable (fun z => φ n z * v z) (domain s.strict)) :
    (∫ z, φ n z * v z ∂domain s.strict) =
      -μ n * (∫ z, φ n z * x z ∂domain s.strict) := by
  let pr := projIcc a b s.strict.le
  obtain ⟨hl,hr,hc⟩ := h
  have hx : Continuous (fun z => x (pr z)) := x.continuous.comp continuous_projIcc
  obtain ⟨q,hq⟩ := s.eigen n
  have h₁ : IntervalIntegrable (fun z => φ n (pr z) * v (pr z)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le s.strict.le,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hi.comp_measurable continuous_projIcc.measurable
  have h₂ : Continuous (fun z => φ n z * x z) := (φ n).continuous.mul x.continuous
  have hj : (∫ z, φ n z * v z ∂domain s.strict) =
      ∫ r in a..b, φ n (pr r) * v (pr r) := by
    rw [intervalIntegral.integral_of_le s.strict.le,integral_Ioc_eq_integral_Ioo]
    exact integral_map continuous_projIcc.measurable.aemeasurable hi.aestronglyMeasurable
  rw [hj,domain_integral s.strict h₂,green_integrable s.strict s.cont s.positive hx hl hr hc hq h₁,
    ← intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_of_le s.strict.le,intervalIntegral.integral_of_le s.strict.le]
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro z _
  dsimp only
  ring

#print axioms test_interior

end Spectrum
end Interval

end NonLocalLib.Application.H4.Fifth
