module

public import NonLocalLib.Kernel.Translation
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The fractional difference kernel

At order 0 < s < 1 the radial singularity is integrable at the origin
after a Lipschitz difference, and at infinity after a bounded difference.
The scalar jump density is written in increment coordinates (x,z).
-/

@[expose] public section

open MeasureTheory Set Function
open scoped RealInnerProductSpace NNReal

noncomputable section

namespace NonLocalLib.Kernel.Fractional

open Translation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Denote the radial power by a negative exponent. The value assigned by
real powers at the origin agrees with the zero extension for positive order. -/
def weight (s : ℝ) (z : E) : ℝ := ‖z‖ ^ (-(Module.finrank ℝ E : ℝ) - s)

def kernel (c s : ℝ) (z : E) : E := (c * weight s z) • (‖z‖⁻¹ • z)

def jump (s : ℝ) (f : E → ℝ) (p : E × E) : ℝ :=
  |f (p.1 + p.2) - f p.1| * weight s p.2

theorem odd (c s : ℝ) (z : E) : kernel c s (-z) = -kernel c s z := by
  simp only [kernel, weight, norm_neg, smul_neg]

theorem norm_kernel {c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s) (z : E) :
    ‖kernel c s z‖ = c * weight s z := by
  by_cases hz : z = 0
  · have hn : -(Module.finrank ℝ E : ℝ) - s ≠ 0 := by
      have h : 0 ≤ (Module.finrank ℝ E : ℝ) := by positivity
      linarith
    simp [hz, kernel, weight, Real.zero_rpow hn]
  have hw : 0 ≤ weight s z := Real.rpow_nonneg (norm_nonneg _) _
  have hunit : ‖‖z‖⁻¹ • z‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hz
  rw [kernel, norm_smul, Real.norm_of_nonneg (mul_nonneg hc hw),
    hunit, mul_one]

/-- A radial bound with separate near and far regimes. -/
def majorant (n : ℕ) (c s L B r : ℝ) : ℝ :=
  (if r ≤ 1 then L * r else 2 * B) * (c * r ^ (-(n : ℝ) - s))

theorem majorizes {c s B : ℝ} (hc : 0 ≤ c) (hs : 0 < s)
    {φ : E → E} {L : ℝ≥0} (hl : LipschitzWith L φ) (hb : ∀ x, ‖φ x‖ ≤ B)
    (x z : E) : ‖φ (x + z) - φ x‖ * ‖kernel c s z‖ ≤
      majorant (Module.finrank ℝ E) c s L B ‖z‖ := by
  rw [norm_kernel hc hs, majorant]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg hc (Real.rpow_nonneg (norm_nonneg _) _))
  split
  · simpa using hl.norm_sub_le (x + z) x
  · exact (norm_sub_le _ _).trans
      ((add_le_add (hb _) (hb _)).trans_eq (two_mul B).symm)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem measurable_kernel (c s : ℝ) : StronglyMeasurable (kernel c s : E → E) := by
  have hm : Measurable (weight s : E → ℝ) := measurable_norm.pow measurable_const
  exact ((measurable_const.mul hm).smul (measurable_norm.inv.smul measurable_id)).stronglyMeasurable

variable {μ : Measure E} {s c : ℝ} {f : E → ℝ}

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem weighted_integrable (hc : 0 ≤ c) (hs : 0 < s)
    (h : Integrable (jump s f) (μ.prod μ)) :
    Integrable (fun p : E × E => |f (p.1 + p.2) - f p.1| * ‖kernel c s p.2‖) (μ.prod μ) := by
  apply (h.const_mul c).congr
  filter_upwards with p
  rw [norm_kernel hc hs, jump]
  ring

theorem slope_integrable (hc : 0 ≤ c) (hs : 0 < s) (hf : StronglyMeasurable f)
    (h : Integrable (jump s f) (μ.prod μ)) :
    Integrable (uncurry (slope (kernel c s) f)) (μ.prod μ) :=
  integrable_slope hf (measurable_kernel c s) (weighted_integrable hc hs h)

/-- The L¹ estimate has exactly the normalization constant c. -/
theorem l1_bound [SFinite μ] (hc : 0 ≤ c) (hs : 0 < s) (hf : StronglyMeasurable f)
    (h : Integrable (jump s f) (μ.prod μ)) :
    (∫ x, ‖gradient μ (kernel c s) f x‖ ∂μ) ≤ c * ∫ p, jump s f p ∂μ.prod μ := by
  refine (gradient_bound (slope_integrable hc hs hf h)).trans_eq ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  rw [norm_kernel hc hs, jump]
  ring

variable [Nontrivial E] [μ.IsAddHaarMeasure]

/-- Polar coordinates give powers −s near zero and −1−s at infinity. -/
theorem majorant_integrable (hs : 0 < s) (hs' : s < 1) (c L B : ℝ) :
    Integrable (fun z : E => majorant (Module.finrank ℝ E) c s L B ‖z‖) μ := by
  let n := Module.finrank ℝ E
  have hn : 1 ≤ n := Module.finrank_pos
  let g := majorant n c s L B
  change Integrable (fun z : E => g ‖z‖) μ
  rw [integrable_fun_norm_addHaar μ, ← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  apply IntegrableOn.union
  · have hi : Integrable (fun r : ℝ => r ^ (-s)) (volume.restrict (Ioc 0 1)) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -s)).1
    refine IntegrableOn.congr_fun (hi.const_mul (L * c)) ?_ measurableSet_Ioc
    intro r hr
    change L * c * r ^ (-s) = r ^ (n - 1) * majorant n c s L B r
    rw [majorant, ite_eq_left hr.2]
    have hpow : r ^ (n - 1) * r * r ^ (-(n : ℝ) - s) = r ^ (-s) := by
      rw [← Real.rpow_natCast r (n - 1), ← Real.rpow_add_one hr.1.ne', ← Real.rpow_add hr.1]
      congr 1
      rw [Nat.cast_sub hn, Nat.cast_one]
      ring
    rw [← hpow]
    ring
  · have hi : Integrable (fun r : ℝ => r ^ (-1 - s)) (volume.restrict (Ioi 1)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine IntegrableOn.congr_fun (hi.const_mul (2 * B * c)) ?_ measurableSet_Ioi
    intro r hr
    have hr' : 1 < r := hr
    change 2 * B * c * r ^ (-1 - s) = r ^ (n - 1) * majorant n c s L B r
    rw [majorant, ite_eq_right hr'.not_ge]
    have hpow : r ^ (n - 1) * r ^ (-(n : ℝ) - s) = r ^ (-1 - s) := by
      rw [← Real.rpow_natCast r (n - 1), ← Real.rpow_add (zero_lt_one.trans hr')]
      congr 1
      rw [Nat.cast_sub hn, Nat.cast_one]
      ring
    rw [← hpow]
    ring

/-- Fractional integration by parts, with bounded Lipschitz vector tests.
The proof translates the finite differences before integrating in z. -/
theorem parts (hc : 0 ≤ c) (hs : 0 < s) (hs' : s < 1)
    (hf : StronglyMeasurable f) (hi : Integrable f μ)
    (h : Integrable (jump s f) (μ.prod μ)) {φ : E → E} {L : ℝ≥0} {B : ℝ}
    (hl : LipschitzWith L φ) (hb : ∀ x, ‖φ x‖ ≤ B) :
    (∫ x, f x * divergence μ (kernel c s) φ x ∂μ) =
      -(∫ x, ⟪φ x, gradient μ (kernel c s) f x⟫ ∂μ) :=
  Translation.parts hi hl.continuous.stronglyMeasurable hb (measurable_kernel c s)
    (odd c s) (majorant_integrable hs hs' c L B) (majorizes hc hs hl hb)
    (slope_integrable hc hs hf h)

/-- Bound the distributional pairing uniformly over bounded Lipschitz tests
with sup norm at most one. -/
theorem test_bound (hc : 0 ≤ c) (hs : 0 < s) (hs' : s < 1)
    (hf : StronglyMeasurable f) (hi : Integrable f μ)
    (h : Integrable (jump s f) (μ.prod μ)) {φ : E → E} {L : ℝ≥0}
    (hl : LipschitzWith L φ) (hb : ∀ x, ‖φ x‖ ≤ 1) :
    |∫ x, f x * divergence μ (kernel c s) φ x ∂μ| ≤ c * ∫ p, jump s f p ∂μ.prod μ := by
  rw [parts hc hs hs' hf hi h hl hb, abs_neg, ← Real.norm_eq_abs]
  have hg := integrable_gradient (slope_integrable hc hs hf h)
  have hbound : ∀ x, ‖⟪φ x, gradient μ (kernel c s) f x⟫‖ ≤ ‖gradient μ (kernel c s) f x‖ := by
    intro x
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)).trans_eq (one_mul _))
  have htest : Integrable (fun x => ⟪φ x, gradient μ (kernel c s) f x⟫) μ :=
    hg.norm.mono' (hl.continuous.aestronglyMeasurable.inner hg.1) (ae_of_all _ hbound)
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono htest.norm hg.norm hbound).trans (l1_bound hc hs hf h))

end NonLocalLib.Kernel.Fractional
