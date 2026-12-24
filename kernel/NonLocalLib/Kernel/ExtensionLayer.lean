module

public import NonLocalLib.Kernel.ExtensionFlux
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The vertical second derivative in an arbitrary layer

A uniform pointwise bound follows by trading one fractional power in
the Gamma integral against the decaying exponential. No horizontal
or mixed derivative layer estimate is used.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace NonLocalLib.Kernel.Extension

variable {s m y a b β δ : ℝ}

private theorem exp_power (hs : s ∈ Ioo (0 : ℝ) 1) (ha : 0 < a) :
    a ^ (1 - s) * Real.exp (-a) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  rcases le_or_gt a 1 with small | large
  · exact (Real.rpow_le_one ha.le small (complement hs).1.le).trans
      (Real.one_le_exp_iff.mpr ha.le)
  · exact (Real.rpow_le_self_of_one_le large.le (complement hs).2.le).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

theorem profile_decay (hs : s ∈ Ioo (0 : ℝ) 1) (ha : 0 < a) :
    a ^ (1 - s) * profile s a ≤ 1 / Real.Gamma s := by
  rw [profile, ← mul_div_assoc, ← integral_const_mul]
  apply div_le_div_of_nonneg_right _ (Real.Gamma_pos_of_pos hs.1).le
  have g : (∫ t in Ioi (0 : ℝ), weight 1 t) = 1 := by
    rw [show (∫ t in Ioi (0 : ℝ), weight 1 t) = Real.Gamma 1 from
        (Real.Gamma_eq_integral zero_lt_one).symm, Real.Gamma_one]
  apply le_trans _ g.le
  apply integral_mono_ae ((kernel_integrable hs.1 ha.le).const_mul _) (weight_integrable zero_lt_one)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  have h := exp_power hs (div_pos ha ht)
  have pow : (a / t) ^ (1 - s) = a ^ (1 - s) * t ^ (s - 1) := by
    rw [Real.div_rpow ha.le ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le, neg_sub]
  rw [pow, ← neg_div] at h
  simp only [kernel, weight, sub_self, Real.rpow_zero, mul_one]
  exact le_trans (le_of_eq (by ring : a ^ (1 - s) *
    (Real.exp (-t) * t ^ (s - 1) * Real.exp (-a / t)) =
      Real.exp (-t) * (a ^ (1 - s) * t ^ (s - 1) * Real.exp (-a / t))))
    (mul_le_of_le_one_right (Real.exp_pos _).le h)

theorem mode_decay (hs : s ∈ Ioo (0 : ℝ) 1) (hm : 0 < m) (hy : 0 < y) :
    m * mode s m y ≤
      ((4 : ℝ) ^ (1 - s) / Real.Gamma s) * m ^ s * y ^ (2 * s - 2) := by
  have h := profile_decay hs (show 0 < m * y ^ 2 / 4 by positivity)
  rw [Real.div_rpow (by positivity) (by norm_num), Real.mul_rpow hm.le (sq_nonneg _),
    Real.rpow_sub hm, Real.rpow_one] at h
  have pow : (y ^ 2) ^ (1 - s) = (y ^ (2 * s - 2))⁻¹ := by
    rw [← Real.rpow_neg hy.le, show -(2 * s - 2) = 2 * (1 - s) by ring]
    simpa using (Real.rpow_natCast_mul hy.le 2 (1 - s)).symm
  rw [pow] at h
  have pm := Real.rpow_pos_of_pos hm s
  have py := Real.rpow_pos_of_pos hy (2 * s - 2)
  have pg := Real.Gamma_pos_of_pos hs.1
  unfold mode
  field_simp at h ⊢
  exact h

theorem second_formula (hs : s ∈ Ioo (0 : ℝ) 1) (hm : 0 < m) (hy : 0 < y) :
    deriv (deriv (mode s m)) y = m * mode s m y -
      (2 * s - 1) * y ^ (2 * s - 2) * boundary s m y := by
  have eq : deriv (mode s m) =ᶠ[𝓝 y] fun t => -(t ^ (2 * s - 1) * boundary s m t) := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    have p : 0 < t := ht
    rw [boundary, ← flux_formula hs hm p, flux, mul_neg, neg_neg, ← mul_assoc,
      ← Real.rpow_add p, show 2 * s - 1 + (1 - 2 * s) = 0 by ring, Real.rpow_zero, one_mul]
  have h := (((Real.hasDerivAt_rpow_const (p := 2 * s - 1) (Or.inl hy.ne')).mul
    (boundary_deriv hs hm hy)).neg.congr_of_eventuallyEq eq).deriv
  have cancel : y ^ (2 * s - 1) * y ^ (1 - 2 * s) = 1 := by
    rw [← Real.rpow_add hy, show 2 * s - 1 + (1 - 2 * s) = 0 by ring, Real.rpow_zero]
  rw [h, show 2 * s - 1 - 1 = 2 * s - 2 by ring]
  linear_combination m * mode s m y * cancel

def verticalConstant (s : ℝ) :=
  (4 : ℝ) ^ (1 - s) / Real.Gamma s + |2 * s - 1| * constant s

theorem second_bound (hs : s ∈ Ioo (0 : ℝ) 1) (hm : 0 < m) (hy : 0 < y) :
    |deriv (deriv (mode s m)) y| ≤ verticalConstant s * m ^ s * y ^ (2 * s - 2) := by
  have c := constant_pos hs
  have h := mode_range (complement hs).1 hm y
  have pos := (mode_range hs.1 hm y).1
  rw [second_formula hs hm hy]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (mul_nonneg hm.le pos), abs_mul, abs_mul, boundary,
    abs_of_nonneg (mul_nonneg (mul_nonneg c.le (Real.rpow_nonneg hm.le _)) h.1),
    abs_of_nonneg (Real.rpow_nonneg hy.le _)]
  apply (add_le_add (mode_decay hs hm hy) (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (mul_nonneg c.le (Real.rpow_nonneg hm.le s)) h.2)
    (by positivity : 0 ≤ |2 * s - 1| * y ^ (2 * s - 2)))).trans_eq
  unfold verticalConstant
  ring

def vertical (s β m f y : ℝ) :=
  y ^ β * ((f / m ^ s) * deriv (deriv (mode s m)) y) ^ 2

theorem vertical_bound (hs : s ∈ Ioo (0 : ℝ) 1) (hm : 0 < m) (hy : 0 < y)
    (exp : δ = β - 2 * (1 - 2 * s) - 1) (f : ℝ) :
    ‖vertical s β m f y‖ ≤ (verticalConstant s ^ 2 * f ^ 2) * y ^ (δ - 1) := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (second_bound hs hm hy) 2
  rw [sq_abs] at h
  have mpos := Real.rpow_pos_of_pos hm s
  have power : y ^ β * (y ^ (2 * s - 2)) ^ 2 = y ^ (δ - 1) := by
    rw [← Real.rpow_mul_natCast hy.le, ← Real.rpow_add hy, exp]
    norm_num
    congr 1
    ring
  rw [vertical, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hy.le _) (sq_nonneg _)),
    mul_pow, ← mul_assoc, ← power]
  apply (mul_le_mul_of_nonneg_left h (mul_nonneg (Real.rpow_nonneg hy.le β)
    (sq_nonneg (f / m ^ s)))).trans_eq
  field_simp

theorem layer (hs : s ∈ Ioo (0 : ℝ) 1) (hm : 0 < m)
    (ha : 0 ≤ a) (hab : a ≤ b) (hd : 0 < δ)
    (exp : δ = β - 2 * (1 - 2 * s) - 1) (f : ℝ) :
    IntegrableOn (vertical s β m f) (Ioc a b) ∧
      ‖∫ y in Ioc a b, vertical s β m f y‖ ≤
        verticalConstant s ^ 2 * ((b ^ δ - a ^ δ) / δ) * f ^ 2 := by
  have good : -1 < δ - 1 := by linarith only [hd]
  have i : IntegrableOn (fun y => y ^ (δ - 1)) (Ioc a b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (intervalIntegral.intervalIntegrable_rpow' good)
  have j := i.const_mul (verticalConstant s ^ 2 * f ^ 2)
  have m₀ : Measurable (vertical s β m f) := by
    have d := measurable_deriv (deriv (mode s m))
    unfold vertical
    fun_prop
  have bound : ∀ᵐ y ∂volume.restrict (Ioc a b),
      ‖vertical s β m f y‖ ≤ verticalConstant s ^ 2 * f ^ 2 * y ^ (δ - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact vertical_bound hs hm (ha.trans_lt hy.1) exp f
  refine ⟨j.mono' m₀.aestronglyMeasurable bound, ?_⟩
  apply (norm_integral_le_of_norm_le j bound).trans_eq
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hab,
    integral_rpow (Or.inl good), sub_add_cancel]
  ring

theorem layers (hs : s ∈ Ioo (0 : ℝ) 1) {e f : ℕ → ℝ} (he : ∀ n, 0 < e n)
    (ha : 0 ≤ a) (hab : a ≤ b) (hd : 0 < δ)
    (exp : δ = β - 2 * (1 - 2 * s) - 1) (hf : Summable (fun n => f n ^ 2)) :
    Summable (fun n => ∫ y in Ioc a b, vertical s β (e n) (f n) y) ∧
    (∑' n, ∫ y in Ioc a b, vertical s β (e n) (f n) y) ≤
      verticalConstant s ^ 2 * ((b ^ δ - a ^ δ) / δ) * ∑' n, f n ^ 2 := by
  have major := hf.mul_left (verticalConstant s ^ 2 * ((b ^ δ - a ^ δ) / δ))
  have bd (n : ℕ) := (layer hs (he n) ha hab hd exp (f n)).2
  have sum := Summable.of_norm_bounded major bd
  refine ⟨sum, ?_⟩
  rw [← tsum_mul_left]
  exact sum.tsum_le_tsum (fun n => (le_abs_self _).trans (bd n)) major

end NonLocalLib.Kernel.Extension
