module

public import NonLocalLib.Application.H3FifthJointDensity
public import NonLocalLib.Application.H3FifthTransformed

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Integrating the spatial mixture against a bounded frequency
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Real
namespace Kinetic
variable {g : ℝ → ℝ} {κ a y : ℝ} {z : ℂ}

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {p : ℝ → X → ℝ} {φ : X → ℂ}

def spectral (μ : Measure X) (φ : X → ℂ) (f : X → ℝ) :=
  ∫ x, (f x : ℂ) * φ x ∂μ

def weightedJoint (g : ℝ → ℝ) (β : ℝ) (p : ℝ → X → ℝ)
    (t : ℝ) (φ : X → ℂ) (y : ℝ) (x : X) :=
  (joint g β p t y x : ℂ) * φ x

theorem Stable.weighted_integrable (h : Stable g β κ) (ht : 0 < t) (d : Densities μ p)
    (hm : Measurable φ) (hb : ∀ x, ‖φ x‖ ≤ 1) :
    Integrable (Function.uncurry (weightedJoint g β p t φ)) (ray.prod μ) := by
  have hi : Integrable (fun a : ℝ × X => (joint g β p t a.1 a.2 : ℂ))
      (ray.prod μ) := (h.joint_integrable ht d).ofReal
  have ha : AEStronglyMeasurable (Function.uncurry (weightedJoint g β p t φ)) (ray.prod μ) :=
    hi.aestronglyMeasurable.mul (hm.comp measurable_snd).aestronglyMeasurable
  apply hi.norm.mono' ha
  filter_upwards with a
  exact (norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _) (hb a.2))

theorem Stable.test_density (h : Stable g β κ) (ht : 0 < t) (d : Densities μ p)
    (hm : Measurable φ) (hb : ∀ x, ‖φ x‖ ≤ 1) :
    spectral μ φ (density g β p t) =
      ∫ y in Ioi (0:ℝ), (mixing g β y t : ℂ) * spectral μ φ (p y) := by
  have hi := h.weighted_integrable ht d hm hb
  have hv (x : X) : (density g β p t x : ℂ)*φ x =
      ∫ y in Ioi (0:ℝ), weightedJoint g β p t φ y x := by
    rw [density,← integral_complex_ofReal,← integral_mul_const]
    rfl
  unfold spectral
  simp_rw [hv]
  rw [← integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with y
  rw [← integral_const_mul]
  simp only [weightedJoint,joint,Complex.ofReal_mul,mul_assoc]

/-- A Fourier mode of the operational-time probability densities. -/
structure Mode (μ : Measure X) (p : ℝ → X → ℝ) (φ : X → ℂ) (z : ℂ) : Prop where
  measurable : Measurable φ
  bounded : ∀ x, ‖φ x‖ ≤ 1
  symbol : ∀ y > 0, spectral μ φ (p y) = Complex.exp (-z*y)

theorem Stable.frequency_identity (h : Stable g β κ) (ht : 0 < t) (d : Densities μ p)
    (m : Mode μ p φ z) :
    spectral μ φ (density g β p t) = amplitude g β z t := by
  rw [h.test_density ht d m.measurable m.bounded]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [m.symbol y hy]

#print axioms Stable.frequency_identity

end Kinetic

end NonLocalLib.Application.H3Fifth
