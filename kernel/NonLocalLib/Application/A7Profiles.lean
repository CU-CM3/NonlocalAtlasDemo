module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-!
# A7 · Uniform profiles from integral envelopes

Models for the whole-space estimates based on the mathematical
statements in the Atlas. They do not establish the Fourier formula for
solutions or equate the author manuscript and the journal edition.
-/

@[expose] public section

open Filter Topology Real MeasureTheory

noncomputable section

namespace NonLocalLib.Application.A7Profiles

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

-- claim: A7-t2-2@1
/-- Fractional heat comparison model. After rescaling low frequencies,
R is the dissipation exponent and H the limiting A|ξ|^α. Assume
pointwise convergence, an integrable exponential majorant from below
on both exponents, and an inversion bound with an exponentially small
high-frequency tail. Prove decay of the scaled uniform error. R can
equal H outside the growing low-frequency region to encode the cutoff.
The spectral estimates and inversion bound remain hypotheses. -/
theorem fractional (R : ℝ → X → ℝ) (H D : X → ℝ) (M K b p : ℝ)
    (hb : 0 < b) (hR : ∀ᶠ t in atTop, AEStronglyMeasurable (R t) μ)
    (hH : AEStronglyMeasurable H μ) (hD : Integrable (fun x => exp (-D x)) μ)
    (low : ∀ᶠ t in atTop, ∀ᵐ x ∂μ, D x ≤ R t x ∧ D x ≤ H x)
    (limit : ∀ᵐ x ∂μ, Tendsto (fun t => R t x) atTop (𝓝 (H x)))
    (err : ℝ → ℝ)
    (bound : ∀ᶠ t in atTop, 0 ≤ err t ∧ err t ≤
      M * (∫ x, |exp (-R t x) - exp (-H x)| ∂μ) + K * (t ^ p * exp (-b * t))) :
    Tendsto err atTop (𝓝 0) := by
  have hlow : Tendsto (fun t => ∫ x, |exp (-R t x) - exp (-H x)| ∂μ)
      atTop (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => 2 * exp (-D x))
    · filter_upwards [hR] with t ht
      exact ((continuous_exp.comp_aestronglyMeasurable ht.neg).sub
        (continuous_exp.comp_aestronglyMeasurable hH.neg)).norm
    · filter_upwards [low] with t ht
      filter_upwards [ht] with x hx
      rw [Real.norm_eq_abs, abs_abs]
      have hr := exp_le_exp.mpr (neg_le_neg hx.1)
      have hh := exp_le_exp.mpr (neg_le_neg hx.2)
      rw [abs_le]
      constructor <;> linarith [exp_pos (-H x), exp_pos (-R t x), exp_pos (-D x)]
    · exact hD.const_mul _
    · filter_upwards [limit] with x hx
      simpa only [sub_self, abs_zero] using (hx.neg.rexp.sub_const (exp (-H x))).abs
  rw [integral_zero] at hlow
  apply squeeze_zero' (bound.mono fun _ h => h.1) (bound.mono fun _ h => h.2)
  simpa using (hlow.const_mul M).add
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p b hb).const_mul K)

#print axioms fractional

-- claim: A7-t1@1
/-- Uniform heat-profile model with a bounded Lipschitz profile G and
L¹ initial density f. Assume the rescaled comparison error E tends to
zero. A truncated modulus gives a uniform limit with signed mass and no
first-moment assumption on f. Replacing mass by the L¹ norm requires
nonnegative data. Construction of G and the comparison are separate. -/
theorem profile [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X]
    [SecondCountableTopology X] (f G : X → ℝ) (B L : ℝ) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hf : Integrable f μ) (hc : Continuous G) (bounded : ∀ y, |G y| ≤ B)
    (lip : ∀ x y, |G x - G y| ≤ L * ‖x - y‖)
    (s E : ℝ → ℝ) (u : ℝ → X → ℝ) (hs : Tendsto s atTop (𝓝 0))
    (he : Tendsto E atTop (𝓝 0))
    (comparison : ∀ᶠ t in atTop, ∀ y, |u t y - ∫ z, f z * G (y - s t • z) ∂μ| ≤ E t) :
    ∀ ε > 0, ∀ᶠ t in atTop, ∀ y, |u t y - (∫ z, f z ∂μ) * G y| < ε := by
  let F := fun t z => |f z| * min (2 * B) (L * (|s t| * ‖z‖))
  have hi : Integrable (fun z => |f z| * (2 * B)) μ := hf.abs.mul_const _
  have major : ∀ t z, ‖F t z‖ ≤ |f z| * (2 * B) := by
    intro t z
    unfold F
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)
  have meas : ∀ t, AEStronglyMeasurable (F t) μ := by
    intro t
    exact hf.abs.aestronglyMeasurable.mul
      (show Continuous (fun z : X => min (2 * B) (L * (|s t| * ‖z‖))) by fun_prop).aestronglyMeasurable
  have hlim : Tendsto (fun t => ∫ z, F t z ∂μ) atTop (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence _ (.of_forall meas)
      (.of_forall (fun t => ae_of_all _ (major t))) hi
    apply ae_of_all
    intro z
    have h := ((tendsto_const_nhds (x := 2 * B)).min
      ((hs.abs.mul_const ‖z‖).const_mul L)).const_mul |f z|
    simpa [F, min_eq_right (show 0 ≤ 2 * B by positivity)] using h
  rw [integral_zero] at hlim
  intro ε hε
  filter_upwards [comparison, (he.add hlim).eventually_lt_const
    (show (0 : ℝ) + 0 < ε by simpa using hε)] with t ht hsmall
  intro y
  have hfy : Integrable (fun z => f z * G (y - s t • z)) μ := by
    refine (hf.abs.mul_const B).mono'
      (hf.aestronglyMeasurable.mul (show Continuous (fun z => G (y - s t • z)) by
        fun_prop).aestronglyMeasurable) (ae_of_all _ (fun z => ?_))
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (bounded _) (abs_nonneg _)
  have hconv : |(∫ z, f z * G (y - s t • z) ∂μ) - (∫ z, f z ∂μ) * G y| ≤ ∫ z, F t z ∂μ := by
    rw [← integral_mul_const, ← integral_sub hfy (hf.mul_const _), ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hi.mono' (meas t) (ae_of_all _ (major t)))
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply le_min
    · linarith [abs_sub (G (y - s t • z)) (G y), bounded (y - s t • z), bounded y]
    · simpa [sub_sub_cancel_left, norm_smul] using lip (y - s t • z) y
  exact (abs_sub_le _ _ _).trans_lt ((add_le_add (ht y) hconv).trans_lt hsmall)

#print axioms profile

end NonLocalLib.Application.A7Profiles
