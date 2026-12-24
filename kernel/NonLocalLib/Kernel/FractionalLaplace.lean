module

public import NonLocalLib.Kernel.FractionalSymbol
public import NonLocalLib.Kernel.Increment
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Whole-space fractional Laplacian

The centered difference is integrated before the normalization is applied.
Absolute integrability on the product justifies exchanging space and increment.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Function Module
open scoped RealInnerProductSpace

namespace NonLocalLib.Kernel.Fractional

open Increment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The two first differences give the positive sign convention. -/
def centered (s : ℝ) (f : E → ℂ) (z x : E) : ℂ :=
  (weight (2*s) z : ℂ) * second f z x

/-- Use a unit vector e to fix the normalization in the denominator. -/
def laplace (s : ℝ) (e : E) (f : E → ℂ) (x : E) : ℂ :=
  (2 * (symbol s e : ℂ))⁻¹ * ∫ z, centered s f z x

variable [Nontrivial E] {s : ℝ} {f : E → ℂ}

/-- Product integrability for C² functions with integrable derivatives. -/
theorem centered_integrable (hs : 0 < s) (hs' : s < 1)
    {df : E → E →L[ℝ] ℂ} {ddf : E → E →L[ℝ] E →L[ℝ] ℂ}
    (hf : Integrable f) (h : ∀ x, HasFDerivAt f (df x) x)
    (hi : Integrable df) (h' : ∀ x, HasFDerivAt df (ddf x) x)
    (hc' : Continuous ddf) (hi' : Integrable (fun x => ‖ddf x‖)) :
    Integrable (uncurry (centered s f)) (volume.prod volume) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (h x).continuousAt
  have hc1 : Continuous df := continuous_iff_continuousAt.mpr fun x => (h' x).continuousAt
  have hmeas : Measurable (uncurry (centered s f)) := by
    have hw : Measurable (fun p : E × E => weight (2*s) p.1) :=
      (weight_measurable _).comp measurable_fst
    unfold uncurry centered second diff
    fun_prop
  rw [integrable_prod_iff hmeas.aestronglyMeasurable]
  constructor
  · filter_upwards with z
    exact (integrable_second hf z).const_mul (weight (2*s) z : ℂ)
  · simp only [uncurry_apply_pair, centered, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (weight_nonneg _ _), integral_const_mul]
    have hn : StronglyMeasurable (uncurry (fun z x => ‖second f z x‖)) := by
      unfold uncurry second diff
      fun_prop
    apply quadratic_integrable hs hs' (integral_nonneg (fun x => norm_nonneg (ddf x)))
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (integral_nonneg (fun x => norm_nonneg (f x))))
      hn.integral_prod_right.aestronglyMeasurable
    · intro z _
      rw [Real.norm_of_nonneg (integral_nonneg (fun x => norm_nonneg _))]
      exact second_order hf h hc1 hi h' hc' hi' z
    · intro z _
      rw [Real.norm_of_nonneg (integral_nonneg (fun x => norm_nonneg _))]
      exact second_bound hf z

/-- No independent Fubini hypothesis is required for a Schwartz function. -/
theorem schwartz_integrable (hs : 0 < s) (hs' : s < 1) (f : SchwartzMap E ℂ) :
    Integrable (uncurry (centered s f)) (volume.prod volume) := by
  let g := SchwartzMap.fderivCLM ℝ E ℂ f
  let h := SchwartzMap.fderivCLM ℝ E (E →L[ℝ] ℂ) g
  exact centered_integrable hs hs' f.integrable f.hasFDerivAt g.integrable
    g.hasFDerivAt h.continuous h.integrable.norm

omit [Nontrivial E] in
theorem laplace_integrable (e : E)
    (h : Integrable (uncurry (centered s f)) (volume.prod volume)) :
    Integrable (laplace s e f) :=
  h.integral_prod_right.const_mul _

end NonLocalLib.Kernel.Fractional
