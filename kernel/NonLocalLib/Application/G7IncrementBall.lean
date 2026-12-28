module

public import NonLocalLib.Application.G7IncrementScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrating the signed contribution on its actual support
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G7.Increment
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {X E : Type*} [MeasurableSpace X] [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} {P : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    {Z : ℕ → X → E} {Φ : ℝ → ℝ} {f : E → ℝ} {p h A B C : ℝ}
    {x y : E} {n d : ℕ}

theorem supported_bound (hi : Integrable (term Φ f p h x) μ)
    (hp : 3 ≤ p) (hh : 0 < h) (hh' : h ≤ 1)
    (hc : 0 ≤ C) (ha : 0 ≤ A)
    (hs : ∀ t ≥ 2, Φ t = 0) (hΦ : ∀ t ∈ Icc (0:ℝ) 2, |Φ t| ≤ A)
    (hf : ∀ y ∈ ball x (2*h), |f x-f y| ≤ C * (dist y x)^2)
    (hb : μ.real (ball x (2*h)) ≤ B*h^d) :
    |∫ y, term Φ f p h x y ∂μ| ≤ B*A*(4*C)^(p-1) * h^((d:ℝ)+p+1) := by
  have he := term_bound hp hh hh' hc ha hs hΦ hf
  apply (abs_integral_le_integral_abs).trans
  apply le_trans (integral_mono hi.abs ((integrable_const _).indicator measurableSet_ball) he)
  rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right hb (by positivity))
  rw [add_assoc (d:ℝ) p 1, Real.rpow_add hh (d:ℝ) (p+1), Real.rpow_natCast]
  exact le_of_eq (by ring)

theorem compact_integrable [CompactSpace E] (ht : Continuous Φ) (hf : Continuous f) (hp : 3 ≤ p)
    (h : ℝ) (x : E) : Integrable (term Φ f p h x) μ := by
  exact (continuous_term ht hf hp h x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end NonLocalLib.Application.G7.Increment
