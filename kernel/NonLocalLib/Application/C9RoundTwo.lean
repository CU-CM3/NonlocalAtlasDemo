module

public import NonLocalLib.Application.C9
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

noncomputable section

namespace NonLocalLib.Application.C9

open scoped Convolution

variable {n : ℕ} {s : ℝ}

def riesz (n : ℕ) (s C : ℝ) (x : Space n) : ℝ :=
  C * ‖x‖ ^ (-((n : ℝ) - 1 + s))

-- claim: C9-t1-2@1
/-- Theorem 1.2, differentiation in every direction of the potential of
order 1−s. Prove local integrability of the kernel and compute the classical
derivative, for any normalization C. The identification with the paper's
distributional definition remains separate. -/
theorem derivativeRiesz [NeZero n] (hs : s < 1) (C : ℝ) {u : Space n → ℝ}
    (hc : HasCompactSupport u) (hd : ContDiff ℝ 1 u) (x v : Space n) :
    fderiv ℝ (riesz n s C ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) x v =
      (riesz n s C ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun y => fderiv ℝ u y v)) x := by
  have hi : LocallyIntegrable (riesz n s C) volume := by
    apply locallyIntegrable_of_norm_le_rpow Module.finrank_pos
      (C := ‖C‖) (α := (n : ℝ) - 1 + s)
    · simp only [finrank_euclideanSpace_fin]
      linarith
    · filter_upwards with z
      rw [riesz, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    · exact (measurable_const.mul (measurable_norm.pow measurable_const)).aestronglyMeasurable
  rw [(hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hi hd x).fderiv]
  exact convolution_precompR_apply _ hi (hc.fderiv ℝ) (hd.continuous_fderiv one_ne_zero) x v

#print axioms derivativeRiesz

def unitCoord (ξ : Space n) (j : Fin n) : ℝ := ξ j / ‖ξ‖

def derivSymbol (s : ℝ) (ξ : Space n) (j : Fin n) : ℂ :=
  Complex.I * ((2 * Real.pi * ‖ξ‖) ^ s : ℝ) * (unitCoord ξ j : ℂ)

theorem sumUnit (ξ : Space n) (hne : ξ ≠ 0) :
    ∑ j : Fin n, (unitCoord ξ j : ℂ) ^ 2 = 1 := by
  have sq : ∑ j : Fin n, (ξ j) ^ 2 = ‖ξ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs]
  have h : ∑ j : Fin n, unitCoord ξ j ^ 2 = 1 := by
    simp only [unitCoord, div_pow, ← Finset.sum_div]
    rw [sq, div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr hne))]
  simpa using congrArg Complex.ofReal h

-- claim: C9-t1-4@2
/-- Theorem 1.4 with the corrected sign in (7). Footnote 1 uses
the negative exponential, so the derivative contributes positive i.
Combine the ordinary derivative and Riesz potential multipliers
away from zero. Their transform identities are inputs to this step. -/
theorem combineSymbols (ξ : Space n) (hne : ξ ≠ 0) (j : Fin n) (s : ℝ) :
    ((2 * Real.pi * ‖ξ‖) ^ (-(1 - s)) : ℝ) *
      (Complex.I * (2 * Real.pi : ℝ) * (ξ j : ℂ)) =
    derivSymbol s ξ j ∧
    derivSymbol s ξ j = ((2 * Real.pi : ℝ) ^ s : ℝ) * Complex.I * (ξ j : ℂ) *
      (‖ξ‖ ^ (s - 1) : ℝ) := by
  have h := norm_pos_iff.mpr hne
  have hπ : 0 < 2 * Real.pi := by positivity
  have hp : 0 < 2 * Real.pi * ‖ξ‖ := mul_pos hπ h
  rw [show -(1 - s) = s - 1 by ring, Real.rpow_sub_one hp.ne', Real.rpow_sub_one h.ne']
  unfold derivSymbol unitCoord
  rw [Real.mul_rpow hπ.le h.le]
  push_cast
  constructor <;> field_simp

#print axioms combineSymbols

-- claim: C9-t1-3@1
/-- Theorem 1.3 on the Fourier side. The negative sum of the second
compositions has symbol (2π|ξ|)^(2s), including the origin. Applying this
symbol to the iterated derivatives and Fourier inversion remain inputs. -/
theorem laplaceSymbol (ξ : Space n) (hs : 0 < s) :
    -(∑ j : Fin n, derivSymbol s ξ j * derivSymbol s ξ j) =
      ((2 * Real.pi * ‖ξ‖) ^ (2 * s) : ℝ) := by
  by_cases he : ξ = 0
  · simp [he, derivSymbol, unitCoord, Real.zero_rpow hs.ne',
      Real.zero_rpow (mul_pos (by norm_num : (0 : ℝ) < 2) hs).ne']
  have h := norm_pos_iff.mpr he
  have hp : 0 < 2 * Real.pi * ‖ξ‖ := by positivity
  simp only [← sq, derivSymbol, mul_pow]
  rw [← Finset.mul_sum, sumUnit ξ he, mul_one, Complex.I_sq, two_mul s,
    Real.rpow_add hp s s, Complex.ofReal_mul]
  ring

#print axioms laplaceSymbol

-- claim: C9-t1-12@1
/-- Theorem 1.12, reconstruction on nonzero frequencies. Each
positive-i derivative symbol is paired with the negative-i Riesz
transform. The potential multiplier cancels the resulting radial
power. Kernel transforms and physical inversion are separate. -/
theorem recoverSymbol (ξ : Space n) (hne : ξ ≠ 0) (s : ℝ) :
    ((2 * Real.pi * ‖ξ‖) ^ (-s) : ℝ) *
      (∑ j : Fin n, (-Complex.I * (unitCoord ξ j : ℂ)) * derivSymbol s ξ j) = 1 := by
  have h := norm_pos_iff.mpr hne
  have hp : 0 < 2 * Real.pi * ‖ξ‖ := by positivity
  have eq (j : Fin n) : (-Complex.I * (unitCoord ξ j : ℂ)) * derivSymbol s ξ j =
      ((2 * Real.pi * ‖ξ‖) ^ s : ℝ) * (unitCoord ξ j : ℂ) ^ 2 := by
    rw [derivSymbol, show ∀ a b : ℂ, -Complex.I * a * (Complex.I * b * a) =
      -Complex.I ^ 2 * b * a ^ 2 from by intros; ring, Complex.I_sq]
    ring
  simp_rw [eq]
  rw [← Finset.mul_sum, sumUnit ξ hne, mul_one, ← Complex.ofReal_mul,
    ← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero, Complex.ofReal_one]

#print axioms recoverSymbol

def freqSq (ξ : Space n) : ℝ := (2 * Real.pi * ‖ξ‖) ^ 2

-- claim: C9-t1-7@1
/-- Theorem 1.7, Hilbert case in frequency space. The Bessel weight
(1+ρ²)^s and the squared graph weight 1+(ρ²)^s yield exactly the same
integrable spectral densities. Plancherel, the derivative identification
and the cases p ≠ 2 remain separate. -/
theorem besselEquivalent (hs : 0 < s) (hs' : s < 1)
    {F : Space n → ℂ} (hm : Measurable F) :
    Integrable (fun ξ => (1 + freqSq ξ) ^ s * ‖F ξ‖ ^ 2) ↔
      Integrable (fun ξ => (1 + freqSq ξ ^ s) * ‖F ξ‖ ^ 2) := by
  have bound (r : ℝ) (hr : 0 ≤ r) :
      1 + r ^ s ≤ 2 * (1 + r) ^ s ∧ (1 + r) ^ s ≤ 2 * (1 + r ^ s) := by
    constructor
    · have h₁ := Real.one_le_rpow (show 1 ≤ 1 + r by linarith) hs.le
      have h₂ := Real.rpow_le_rpow hr (show r ≤ 1 + r by linarith) hs.le
      linarith
    · have h₂ : (2 : ℝ) ^ s ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hs'.le
      have hp := Real.rpow_nonneg hr s
      rcases le_total r 1 with h | h
      · have := Real.rpow_le_rpow (by linarith : 0 ≤ 1 + r) (by linarith : 1 + r ≤ 2) hs.le
        linarith
      · have h₃ := Real.rpow_le_rpow (by linarith : 0 ≤ 1 + r) (by linarith : 1 + r ≤ 2 * r) hs.le
        rw [Real.mul_rpow (by norm_num) hr] at h₃
        nlinarith [mul_le_mul_of_nonneg_right h₂ hp]
  have hw : Measurable (fun ξ : Space n => freqSq ξ) := by unfold freqSq; fun_prop
  constructor
  · intro h
    apply (h.const_mul 2).mono'
      (((measurable_const.add (hw.pow measurable_const)).mul (hm.norm.pow_const 2)).aestronglyMeasurable)
    filter_upwards with ξ
    have hp : 0 ≤ freqSq ξ := sq_nonneg _
    simp only [Pi.mul_apply, Pi.add_apply]
    rw [Real.norm_of_nonneg (show 0 ≤ (1 + freqSq ξ ^ s) * ‖F ξ‖ ^ 2 by positivity), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (bound _ hp).1 (sq_nonneg _)
  · intro h
    apply (h.const_mul 2).mono'
      ((((measurable_const.add hw).pow measurable_const).mul (hm.norm.pow_const 2)).aestronglyMeasurable)
    filter_upwards with ξ
    have hp : 0 ≤ freqSq ξ := sq_nonneg _
    simp only [Pi.mul_apply, Pi.add_apply]
    rw [Real.norm_of_nonneg (show 0 ≤ (1 + freqSq ξ) ^ s * ‖F ξ‖ ^ 2 by positivity), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (bound _ hp).2 (sq_nonneg _)

#print axioms besselEquivalent

end NonLocalLib.Application.C9
