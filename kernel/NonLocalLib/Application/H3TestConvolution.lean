module

public import NonLocalLib.Application.H3ActionLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# H3 · Dual action of the printed convolution

Pair the exact convolution f(x−y)p(r,y) on p. 637 with any test
in the unit ball. Translating and swapping the two integrals gives
the expected value of the translated test. Zero is the identity.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Resolvent

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Application.H3Fifth Kinetic
open Real Function ProbabilityTheory ShiftResolvent

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {A : Ω → ℝ → E} {U : W → ℝ → ℝ} {μ : Measure E} {p : ℝ → E → ℝ}
    {φ : E → ℂ} {g : ℝ → ℝ} {β κ s t r a : ℝ}

variable [SFinite μ] [μ.IsAddRightInvariant] {f : E → ℝ}

omit [IsProbabilityMeasure P] in
theorem forward_test (m : Increments P A) (d : Densities μ p)
    (hd : Marginals P A μ p) (h : Test φ) (hf : Measurable f) (hj : Integrable f μ)
    (hr : 0 < r) : spectral μ φ (forward μ p f r) = spectral μ (next P A r φ) f := by
  let D := fun x y => (lifted (p r) f x y : ℂ) * φ x
  let G := fun x y => (f x : ℂ) * (p r y : ℂ) * φ (x+y)
  have hm : Measurable (p r) := d.measurable.comp (measurable_const.prodMk measurable_id)
  have hi : Integrable (fun a : E × E => (lifted (p r) f a.1 a.2 : ℂ))
      (μ.prod μ) := (lifted_integrable hm (d.integrable r hr) hf hj).ofReal
  have hb : Integrable (uncurry D) (μ.prod μ) :=
    hi.mul_bdd (h.cont.measurable.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun a => h.unit a.1)
  have hg : Integrable (uncurry G) (μ.prod μ) :=
    (hj.ofReal.mul_prod (d.integrable r hr).ofReal).mul_bdd
      (h.cont.measurable.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable
      (Eventually.of_forall fun a => h.unit _)
  have he (x : E) : (forward μ p f r x : ℂ)*φ x = ∫ y, D x y ∂μ := by
    rw [forward,← integral_complex_ofReal,← integral_mul_const]
    rfl
  have ht (y : E) : (∫ x, D x y ∂μ) = ∫ x, G x y ∂μ := by
    rw [← integral_add_right_eq_self (fun x => D x y) y]
    simp only [D,G,lifted,add_sub_cancel_right,Complex.ofReal_mul]
  have hv (x : E) : (∫ y, G x y ∂μ) = (f x:ℂ) * next P A r φ x := by
    have hu : Measurable (fun y => φ (x+y)) :=
      h.cont.measurable.comp (measurable_const.add measurable_id)
    rw [next,hd.integrate m d hu hr,spectral,← integral_const_mul]
    simp only [G,mul_assoc]
  rw [spectral,spectral]
  simp_rw [he]
  rw [integral_integral_swap hb]
  simp_rw [ht]
  rw [← integral_integral_swap hg]
  simp_rw [hv]

theorem duality (m : Increments P A) (d : Densities μ p)
    (hd : Marginals P A μ p) (h : Test φ) (hf : Measurable f) (hj : Integrable f μ)
    (hr : 0 ≤ r) : paired μ p φ f r = spectral μ (next P A r φ) f := by
  rcases hr.eq_or_lt with he|he
  · subst r
    have hz : next P A 0 φ = φ := by
      funext x
      apply Eq.trans _ (show (∫ _ : Ω, φ x ∂P) = φ x by simp)
      apply integral_congr_ae
      filter_upwards [m.start] with ω hω
      simp only [hω,add_zero]
    simp [paired,hz]
  simpa only [paired,he.ne',↓reduceIte] using forward_test m d hd h hf hj he

#print axioms duality

end NonLocalLib.Application.H3.Resolvent
