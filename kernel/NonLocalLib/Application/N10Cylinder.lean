module

public import NonLocalLib.Kernel.Variational
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N10 §7.1 · Energy decay along the extension cylinder

The weighted slice energy e includes both derivatives. A vertical
integration against an exponential test gives the identity in `moment`.
The mixed product comes from the derivative of the test weight.
-/

@[expose] public section

noncomputable section
open MeasureTheory Real
open scoped RealInnerProductSpace

namespace NonLocalLib.Application.N10.Cylinder

def w (k Z z : ℝ) := exp (k * min z (Z/2))

/-- Cross-sectional Poincaré and Cauchy estimates control the flux term.
Here x and y denote the two gradient norms and b the trace-slice norm.
The common positive density may be included in all norms by its square root. -/
theorem mixed {k b x y r : ℝ} (hk : 0 < k) (hy : 0 ≤ y)
    (poincare : k*b ≤ x) (flux : |r| ≤ b*y) :
    2*k*|r| ≤ x^2 + y^2 := by
  have h := (mul_le_mul_of_nonneg_left flux hk.le).trans
    ((mul_assoc k b y).symm.le.trans (mul_le_mul_of_nonneg_right poincare hy))
  nlinarith [sq_nonneg (x-y)]

#print axioms mixed

variable {μ : Measure ℝ} {k Z : ℝ} {e r d : ℝ → ℝ}

/-- A multiplier test with weight w−1 gives zero boundary term at the
base. Its derivative is active only below the halfway height. -/
theorem moment (hk : 0 < k) (_he : Integrable e μ)
    (hw : Integrable (fun z => w k Z z * e z) μ)
    (hr : Integrable (fun z => w k Z z * r z) μ)
    (cross : ∀ᵐ z ∂μ, 2*k*|r z| ≤ e z)
    (test : (∫ z, w k Z z * e z ∂μ) + k * (∫ z, w k Z z * r z ∂μ)
        = ∫ z, e z ∂μ) :
    (∫ z, w k Z z * e z ∂μ) ≤ 2 * ∫ z, e z ∂μ := by
  have h : (∫ z, (-2*k) * (w k Z z * r z) ∂μ) ≤ ∫ z, w k Z z * e z ∂μ := by
    apply integral_mono_ae (hr.const_mul _) hw
    filter_upwards [cross] with z hz
    have h1 := (mul_le_mul_of_nonneg_left (neg_le_abs (r z))
      (show 0 ≤ 2*k by positivity)).trans hz
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ w k Z z from (exp_pos _).le)
    linarith only [h2]
  rw [integral_const_mul] at h
  linarith only [test, h]

#print axioms moment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- claim: N10-result-4@2
/-- Survey preprint §7.1, p. 44. From the exponential test identity
for the weak equation and a cutoff competitor v, derive the quarter
exponent for the Galerkin error with k = √λ₀. The hypotheses retain
the slice flux bound, cutoff cost and global load estimate. Construction
of admissible tests in the weighted Sobolev space remains separate. -/
theorem quarter (hk : 0 < k) {B F : ℝ} (hB : 0 ≤ B) (hF : 0 ≤ F)
    (u uZ v : E) (orth : ⟪u-uZ, uZ-v⟫ = 0)
    (he : Integrable e μ) (hd : Integrable d μ) (hne : ∀ᵐ z ∂μ, 0 ≤ e z)
    (hw : Integrable (fun z => w k Z z * e z) μ)
    (hr : Integrable (fun z => w k Z z * r z) μ)
    (cross : ∀ᵐ z ∂μ, 2*k*|r z| ≤ e z)
    (test : (∫ z, w k Z z * e z ∂μ) + k * (∫ z, w k Z z * r z ∂μ)
        = ∫ z, e z ∂μ)
    (load : (∫ z, e z ∂μ) ≤ F^2)
    (cost : ‖u-v‖^2 = ∫ z, d z ∂μ)
    (cut : ∀ᵐ z ∂μ, (z < Z/2 → d z = 0) ∧ d z ≤ B * e z) :
    ‖u-uZ‖ ≤ √(2*B) * exp (-k*Z/4) * F := by
  have hgal : ‖u-uZ‖^2 ≤ ‖u-v‖^2 := by
    have p := norm_add_sq_real (u-uZ) (uZ-v)
    rw [sub_add_sub_cancel, orth] at p
    linarith [sq_nonneg ‖uZ-v‖]
  have hi : (∫ z, d z ∂μ) ≤ ∫ z, (B * exp (-k*Z/2)) * (w k Z z * e z) ∂μ := by
    refine integral_mono_ae hd (hw.const_mul _) ?_
    filter_upwards [cut,hne] with z hc hz
    rcases lt_or_ge z (Z/2) with h | h
    · rw [hc.1 h]
      unfold w
      positivity
    · unfold w
      rw [min_eq_right h, ← mul_assoc, mul_assoc B, ← exp_add,
        show -k*Z/2 + k*(Z/2) = 0 by ring, exp_zero, mul_one]
      exact hc.2
  rw [integral_const_mul] at hi
  have hm := (moment hk he hw hr cross test).trans
    (mul_le_mul_of_nonneg_left load (by norm_num))
  apply le_of_sq_le_sq _ (by positivity)
  rw [cost] at hgal
  refine (hgal.trans hi).trans ((mul_le_mul_of_nonneg_left hm
    (show 0 ≤ B * exp (-k*Z/2) by positivity)).trans ?_)
  rw [mul_pow, mul_pow, sq_sqrt (by positivity), ← Real.exp_natCast_mul]
  norm_num only [Nat.cast_ofNat]
  apply le_of_eq
  rw [show 2 * (-k*Z/4) = -k*Z/2 by ring]
  ring

#print axioms quarter

end NonLocalLib.Application.N10.Cylinder
