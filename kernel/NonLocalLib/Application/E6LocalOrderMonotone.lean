module

public import NonLocalLib.Application.E6LocalOrderSmooth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sign of the second difference paired with a monotone truncation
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

theorem second_nonnegative {G : ℝ → ℝ} (hg : Monotone G) (hu : Measurable u)
    (hb : ∀ x, |u x| ≤ B) (hi : Integrable (G ∘ u)) (z : E) :
    0 ≤ ∫ x, second u x z * G (u x) := by
  let f := G ∘ u
  have h (v : E → ℝ) (hv : Measurable v) (h' : ∀ x, |v x| ≤ B) :
      Integrable (fun x => (v x - u x) * f x) := by
    have he (w : E → ℝ) (hm : Measurable w) (hr : ∀ x, |w x| ≤ B) :
        Integrable (fun x => w x * f x) :=
      hi.bdd_mul hm.aestronglyMeasurable (c := B) (Eventually.of_forall hr)
    simp_rw [sub_mul]
    exact (he v hv h').sub (he u hu hb)
  let A := fun x => (u (x-z)-u x) * f x
  let D := fun x => (u (x+z)-u x) * f x
  have hA : Integrable A :=
    h _ (hu.comp (measurable_id.sub measurable_const)) (fun _ => hb _)
  have hD : Integrable D :=
    h _ (hu.comp (measurable_id.add measurable_const)) (fun _ => hb _)
  have e : (fun x => second u x z * G (u x)) = fun x => -A x - D x := by
    funext x
    simp only [second,A,D,f,Function.comp_apply]
    ring
  erw [e,integral_sub hA.neg hD]
  simp only [Pi.neg_apply,integral_neg]
  rw [← integral_add_right_eq_self A z, ← integral_neg]
  erw [← integral_sub (hA.comp_add_right z).neg hD]
  apply integral_nonneg
  intro x
  simp only [Pi.neg_apply,A,D,f,Function.comp_apply,add_sub_cancel_right]
  rw [show -((u x - u (x+z)) * G (u (x+z))) - (u (x+z) - u x) * G (u x) =
      (u (x+z)-u x)*(G (u (x+z))-G (u x)) by ring]
  rcases le_total (u x) (u (x+z)) with hh|hh
  · exact mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr (hg hh))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hh) (sub_nonpos.mpr (hg hh))

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
