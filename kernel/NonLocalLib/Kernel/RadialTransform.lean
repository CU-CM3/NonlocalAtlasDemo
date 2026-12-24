module

public import NonLocalLib.Kernel.RadialFourier
public import NonLocalLib.Kernel.FractionalFourier
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From translation differences to angular multipliers

The signed difference is integrated as a whole. Fubini follows from the
integrated derivative estimate, with no separate first-moment hypothesis.
-/

@[expose] public section

noncomputable section

open MeasureTheory Function
open scoped RealInnerProductSpace

namespace NonLocalLib.Kernel.RadialDerivative

open Increment Isotropic
open Fractional (phase transform)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℝ → ℝ} {e : E}

/-- Odd coefficient and its centered edge action. -/
def oddWeight (k : ℝ → ℝ) (e z : E) : ℂ := ((k ‖z‖ * ⟪e, z⟫ : ℝ) : ℂ)

def edge (k : ℝ → ℝ) (e : E) (f : E → ℂ) (z x : E) : ℂ :=
  oddWeight k e z * diff f z x

def derivative (k : ℝ → ℝ) (e : E) (f : E → ℂ) (x : E) : ℂ := ∫ z, edge k e f z x

/-- A Schwartz test supplies the sole spatial derivative needed by Fubini. -/
theorem edge_integrable (hk : Profile E k) (he : ‖e‖ = 1) (f : SchwartzMap E ℂ) :
    Integrable (uncurry (edge k e f)) (volume.prod volume) := by
  let g := SchwartzMap.fderivCLM ℝ E ℂ f
  have hmeas : Measurable (uncurry (edge k e f)) := by
    have hm := hk.measurable
    have hf := f.continuous
    unfold uncurry edge oddWeight diff
    fun_prop
  rw [integrable_prod_iff hmeas.aestronglyMeasurable]
  constructor
  · filter_upwards with z
    exact (integrable_diff f.integrable z).const_mul (oddWeight k e z)
  · apply (hk.finite.mul_const (∫ x, ‖g x‖)).mono'
      hmeas.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
    filter_upwards with z
    change ‖∫ x, ‖edge k e f z x‖‖ ≤ _
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp_rw [edge, norm_mul, integral_const_mul]
    have hz := hk.nonneg _ (norm_nonneg z)
    have ho : ‖oddWeight k e z‖ ≤ k ‖z‖ * ‖z‖ := by
      rw [oddWeight, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hz]
      apply mul_le_mul_of_nonneg_left _ hz
      simpa only [he, one_mul] using abs_real_inner_le_norm e z
    refine (mul_le_mul ho (first_order (df := ⇑g) f.integrable f.hasFDerivAt g.continuous
      g.integrable.norm z) (integral_nonneg fun x => norm_nonneg _) (by positivity)).trans_eq ?_
    ring

theorem transform_integrable (hk : Profile E k) (he : ‖e‖ = 1)
    (f : SchwartzMap E ℂ) (ξ : E) :
    Integrable (fun z => transform (edge k e f z) ξ) := by
  have hi := edge_integrable hk he f
  have hφ : AEStronglyMeasurable (fun p : E × E => phase ξ p.2) (volume.prod volume) :=
    ((Fractional.continuous_phase ξ).comp continuous_snd).aestronglyMeasurable
  have h : Integrable (uncurry (fun z x => phase ξ x * edge k e f z x))
      (volume.prod volume) := by
    apply hi.norm.mono' (hφ.mul hi.1)
    filter_upwards with p
    simp [Fractional.norm_phase]
  exact h.integral_prod_left

/-- Reflection cancels the real part, including the unshifted term. -/
theorem reflected (k : ℝ → ℝ) (e : E) (f : SchwartzMap E ℂ) (ξ z : E) :
    transform (edge k e f z) ξ + transform (edge k e f (-z)) ξ =
      (k ‖z‖ * (⟪e, z⟫ * Real.sin ⟪ξ, z⟫)) • (2 * Complex.I * transform f ξ) := by
  unfold edge
  rw [Fractional.transform_const_mul, Fractional.transform_const_mul,
    Fractional.transform_diff f.integrable, Fractional.transform_diff f.integrable, neg_neg]
  simp only [oddWeight, norm_neg, inner_neg_right, phase, neg_neg, Complex.ofReal_neg,
    Complex.ofReal_mul, Complex.real_smul, Complex.ofReal_sin, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg]
  ring

theorem transform_derivative (hk : Profile E k) (he : ‖e‖ = 1)
    (f : SchwartzMap E ℂ) (ξ : E) :
    transform (derivative k e f) ξ =
      Complex.I * (amplitude k e ξ : ℂ) * transform f ξ := by
  unfold derivative
  rw [Fractional.transform_exchange (edge_integrable hk he f)]
  let g (z : E) := transform (edge k e f z) ξ
  have hg : Integrable g := transform_integrable hk he f ξ
  have hn : Integrable (fun z => g (-z)) :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hg
  have hsum : (∫ z, g z + g (-z)) = (2 : ℂ) * ∫ z, g z := by
    rw [integral_add hg hn, integral_neg_eq_self g volume, two_mul]
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  change 2 * (∫ z, g z) = _
  rw [← hsum]
  unfold g
  simp_rw [reflected]
  rw [integral_smul_const, Complex.real_smul, amplitude]
  ring

/-- When the first moment also exists, the two uncanceled rows have
the same value as the centered derivative. -/
theorem plus_row (hk : Profile E k) (he : ‖e‖ = 1) (hodd : Integrable (oddWeight k e))
    (f : SchwartzMap E ℂ) :
    ∀ᵐ x, (∫ z, oddWeight k e z * (f (x + z) + f x)) = derivative k e f x := by
  have hz : ∫ z, oddWeight k e z = 0 := by
    have hs := integral_neg_eq_self (oddWeight k e) volume
    have hneg (z : E) : oddWeight k e (-z) = -oddWeight k e z := by
      simp [oddWeight]
    simp_rw [hneg, integral_neg] at hs
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
    rw [two_mul, mul_zero]
    exact neg_eq_iff_add_eq_zero.mp hs
  filter_upwards [(edge_integrable hk he f).prod_left_ae] with x hx
  have hs (z : E) : oddWeight k e z * (f (x + z) + f x) =
      edge k e f z x + oddWeight k e z * (2 * f x) := by
    unfold edge diff
    ring
  simp_rw [hs]
  rw [integral_add (show Integrable (fun z => edge k e f z x) volume from hx)
    (hodd.mul_const (2 * f x)),
    integral_mul_const, hz, zero_mul, add_zero]
  rfl

end NonLocalLib.Kernel.RadialDerivative
