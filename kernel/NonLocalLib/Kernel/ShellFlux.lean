module

public import NonLocalLib.Kernel.PowerPairing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shell growth for sublinear power fluxes

The measure includes the extension variable and may include time. The density
is restricted to a growing shell. We use a scaled two-power estimate directly
at the exponent, avoiding a separate choice of an intermediate Hölder index.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Cutoff
open MeasureTheory Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {A : Set X}
    {W : X → ℝ} {m N K V R : ℝ}

/-- From an order-R bound on the L¹ mass of W^(1/m) and a volume bound on
the shell, obtain the order-R^(1+N(1−m)) integrated flux. -/
theorem shell (hm : 0 < m) (hm1 : m < 1) (hr : 0 < R)
    (hA : μ A ≠ ⊤) (vol : μ.real A ≤ V * R^(N+1))
    (hn : ∀ x, 0 ≤ W x) (hi : IntegrableOn W A μ)
    (hp : IntegrableOn (fun x => W x ^ (1/m)) A μ)
    (growth : (∫ x in A, W x ^ (1/m) ∂μ) ≤ K * R) :
    (∫ x in A, W x ∂μ) ≤ (K+V) * R^(1+N*(1-m)) := by
  let e := R^(-N)
  have he : 0 < e := rpow_pos_of_pos hr _
  have h : (∫ x in A, W x ∂μ) ≤
      ∫ x in A, e^m / e * W x ^ (1/m) + e^m ∂μ := by
    apply integral_mono hi ((hp.const_mul _).add (integrableOn_const hA))
    intro x
    have g := scaledYoung (rpow_nonneg (hn x) (1/m)) zero_le_one he hm hm1
    rw [← rpow_mul (hn x), div_mul_cancel₀ _ hm.ne', rpow_one,
      one_rpow, mul_one, mul_one] at g
    exact g
  rw [integral_add (hp.const_mul _) (integrableOn_const hA), integral_const_mul,
    setIntegral_const, smul_eq_mul] at h
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left growth
    (div_nonneg (rpow_nonneg he.le _) he.le))
    (mul_le_mul_of_nonneg_right vol (rpow_nonneg he.le _))).trans (le_of_eq ?_))
  dsimp only [e]
  rw [← rpow_mul hr.le, ← rpow_sub hr]
  have first : R^(-N*m - -N) * (K * R) = K * R^(1+N*(1-m)) := by
    rw [show 1+N*(1-m) = (-N*m - -N)+1 by ring, rpow_add hr, Real.rpow_one]
    ring
  have second : V * R^(N+1) * R^(-N*m) = V * R^(1+N*(1-m)) := by
    rw [mul_assoc, ← rpow_add hr, show N+1+ -N*m = 1+N*(1-m) by ring]
  rw [first, second, add_mul]

end NonLocalLib.Kernel.Cutoff
