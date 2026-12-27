module

public import NonLocalLib.Application.E6LocalOrderEquation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mollification in physical coordinates
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue.Spectral.LocalOrder
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff RealInnerProductSpace
open E6TimePairing E6Dissipation E6Coercivity E6EulerSpatial
open Variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r m a b h p q K B s d δ ε A D : ℝ} {φ ψ w v u g f : E → ℝ} {ξ z : E}
    {S M H : ℕ → ℝ} {V : ℕ → E → ℝ}

variable {η : E → ℝ} {β : ContDiffBump (0:E)}

def reflectTest (η : E → ℝ) (x y : E) := η (x-y)

def blend (η u : E → ℝ) (x : E) := ∫ y, reflectTest η x y * u y

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem reflectTest_smooth (hd : ContDiff ℝ ∞ η) (x : E) :
    ContDiff ℝ ∞ (reflectTest η x) := hd.comp (contDiff_const.sub contDiff_id)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem reflectTest_compact (hk : HasCompactSupport η) (x : E) :
    HasCompactSupport (reflectTest η x) := hk.comp_homeomorph (Homeomorph.subLeft x)

theorem blend_meas (hm : Measurable η) (hu : Measurable u) :
    Measurable (blend η u) := by
  have hf : Measurable (fun z : E × E => η (z.1-z.2)*u z.2) :=
    (hm.comp (measurable_fst.sub measurable_snd)).mul (hu.comp measurable_snd)
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

theorem blend_int (hi : Integrable η) (hu : Measurable u) (hb : ∀ᵐ x, |u x| ≤ B) (x : E) :
    Integrable (fun y => reflectTest η x y * u y) :=
  (hi.comp_sub_left x).mul_bdd hu.aestronglyMeasurable (c := B) hb

theorem blend_bound (hi : Integrable η) (hb : ∀ᵐ x, |u x| ≤ B) (x : E) :
    |blend η u x| ≤ (∫ z, |η z|) * B := by
  rw [← integral_sub_left_eq_self (fun z => |η z|) volume x,← integral_mul_const,
    ← Real.norm_eq_abs, blend]
  apply norm_integral_le_of_norm_le ((hi.abs.comp_sub_left x).mul_const B)
  filter_upwards [hb] with y hy
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)

theorem unit_blend (β : ContDiffBump (0:E)) (hb : ∀ᵐ x, |u x| ≤ B)
    (x : E) : |blend (β.normed volume) u x| ≤ B := by
  have hi : Integrable (β.normed (volume : Measure E)) :=
    (β.contDiff_normed (n := 1)).continuous.integrable_of_hasCompactSupport β.hasCompactSupport_normed
  have hs (x : E) : |β.normed volume x| = β.normed (volume : Measure E) x :=
    abs_of_nonneg (β.nonneg_normed _)
  simpa only [hs,ContDiffBump.integral_normed,one_mul] using blend_bound hi hb x

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
