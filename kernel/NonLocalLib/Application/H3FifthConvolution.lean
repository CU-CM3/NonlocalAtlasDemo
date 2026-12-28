module

public import NonLocalLib.Application.H3FifthForward

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Fourier transform of the spatial semigroup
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
variable [AddCommGroup X] [MeasurableAdd₂ X] [MeasurableNeg X] [μ.IsAddRightInvariant]
    {k : X →+ ℝ} {f : X → ℝ}

def testLifted (k : X →+ ℝ) (v f : X → ℝ) (x y : X) :=
  (lifted v f x y : ℂ) * wave k x

omit [SFinite μ] [MeasurableNeg X] in
theorem translated_integral
    (k : X →+ ℝ) (v f : X → ℝ) (y : X) :
    (∫ x, testLifted k v f x y ∂μ) = ((v y : ℂ)*wave k y)*spectral μ (wave k) f := by
  rw [← integral_add_right_eq_self (fun x => testLifted k v f x y) y]
  unfold spectral
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [testLifted,lifted,add_sub_cancel_right,wave_add,Complex.ofReal_mul]
  ring

theorem Mode.forward_identity (m : Mode μ p (wave k) z) (d : Densities μ p)
    (hf : Measurable f) (hj : Integrable f μ) (hr : 0 < r) :
    spectral μ (wave k) (forward μ p f r) = Complex.exp (-z*r)*spectral μ (wave k) f := by
  have hm : Measurable (p r) := d.measurable.comp (measurable_const.prodMk measurable_id)
  have hi : Integrable (fun a : X × X => (lifted (p r) f a.1 a.2 : ℂ))
      (μ.prod μ) := (lifted_integrable hm (d.integrable r hr) hf hj).ofReal
  have hb : Integrable (Function.uncurry (testLifted k (p r) f)) (μ.prod μ) :=
    hi.mul_bdd (m.measurable.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun a => m.bounded a.1)
  have he (x : X) : (forward μ p f r x : ℂ)*wave k x =
      ∫ y, testLifted k (p r) f x y ∂μ := by
    rw [forward,← integral_complex_ofReal,← integral_mul_const]
    rfl
  rw [← m.symbol r hr]
  unfold spectral
  simp_rw [he]
  rw [integral_integral_swap hb,← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall (translated_integral (μ := μ) k (p r) f))

#print axioms Mode.forward_identity

end Kinetic

end NonLocalLib.Application.H3Fifth
