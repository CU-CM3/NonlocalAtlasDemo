module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polar estimates for a singular boundary

The angular integral at the nearer endpoint is estimated by two
different powers. Work with nonnegative integrals to avoid any
prior integrability assumption on the seminorm.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace NonLocalLib.Application.N15.Shell
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {d K ε p q C R : ℝ}

theorem small (hd : 0 < d) (hp : 0 < p) (hc : 0 ≤ C) :
    (∫⁻ r in Ioc (0:ℝ) d, ENNReal.ofReal (C*r^(p-1))) =
      ENNReal.ofReal (C*(d^p/p)) := by
  have i : IntegrableOn (fun r : ℝ => r^(p-1)) (Ioc 0 d) :=
    (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=d) (by linarith : -1 < p-1)).1
  have nonneg : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) d)] fun r => C*r^(p-1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact mul_nonneg hc (Real.rpow_nonneg hr.1.le _)
  rw [← ofReal_integral_eq_lintegral_ofReal (i.const_mul C) nonneg,
    integral_const_mul,← intervalIntegral.integral_of_le hd.le, integral_rpow (.inl (by linarith)),
    sub_add_cancel,Real.zero_rpow hp.ne',sub_zero]

theorem large (hd : 0 < d) (hq : 0 < q) (hc : 0 ≤ C) :
    (∫⁻ r in Ioi d, ENNReal.ofReal (C*r^(-q-1))) =
      ENNReal.ofReal (C*(d^(-q)/q)) := by
  have i := integrableOn_Ioi_rpow_of_lt (by linarith : -q-1 < -1) hd
  have nonneg : 0 ≤ᵐ[volume.restrict (Ioi d)] fun r => C*r^(-q-1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg hc (Real.rpow_nonneg (hd.le.trans (le_of_lt hr)) _)
  rw [← ofReal_integral_eq_lintegral_ofReal (i.const_mul C) nonneg,integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith) hd,sub_add_cancel,neg_div_neg_eq]

def exponent (ε : ℝ) := -1+2*ε

def Split (g : ℝ → ℝ) (C d p q ε : ℝ) : Prop :=
  (∀ᵐ r ∂volume.restrict (Ioc 0 d),
    g r ≤ C*d^(exponent ε-p)*r^(p-1)) ∧
  (∀ᵐ r ∂volume.restrict (Ioi d),
    g r ≤ C*d^(exponent ε+q)*r^(-q-1))

theorem radial {κ : ℝ} {g : ℝ → ℝ} (h : Split g C d p q ε)
    (hd : 0 < d) (hp : κ ≤ p) (hq : κ ≤ q) (hc : 0 ≤ C) (he : 0 < κ) :
    (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (g r)) ≤
      ENNReal.ofReal (2*C/κ * d^(exponent ε)) := by
  have a := lintegral_mono_ae (h.1.mono (fun _ e => ENNReal.ofReal_le_ofReal e))
  have b := lintegral_mono_ae (h.2.mono (fun _ e => ENNReal.ofReal_le_ofReal e))
  have ph := he.trans_le hp
  have qh := he.trans_le hq
  rw [small hd ph (by positivity)] at a
  rw [large hd qh (by positivity)] at b
  have union : Ioi (0:ℝ) = Ioc 0 d ∪ Ioi d := by ext; simp; grind
  rw [union]
  refine (lintegral_union_le _ _ _).trans ((add_le_add a b).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_div_assoc,← mul_div_assoc, mul_assoc C,mul_assoc C,
    ← Real.rpow_add hd,← Real.rpow_add hd,sub_add_cancel,add_neg_cancel_right]
  apply (add_le_add (div_le_div_of_nonneg_left (by positivity) he hp)
    (div_le_div_of_nonneg_left (by positivity) he hq)).trans_eq
  ring

end NonLocalLib.Application.N15.Shell
