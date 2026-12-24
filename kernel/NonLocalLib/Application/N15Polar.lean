module

public import NonLocalLib.Application.N15Shells
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace NonLocalLib.Application.N15.Shell
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {d K ε p q C R : ℝ}

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    {δ : X → ℝ} {g : X → ℝ → ℝ} {F : Z → ℝ}

/-- The polar representation allows overcounting ties in the endpoint
ordering. It is imposed on the nonnegative integral, before any
finiteness or boundary regularity of the density is known. -/
structure Polar (μ : Measure X) (ν : Measure Z) (δ : X → ℝ)
    (F : Z → ℝ) (g : X → ℝ → ℝ) (ε C R : ℝ) : Prop where
  measurable : AEStronglyMeasurable F ν
  nonneg : 0 ≤ᵐ[ν] F
  weight : 0 ≤ C
  cost : 0 ≤ R
  pos : ∀ᵐ x ∂μ, 0 < δ x
  boundary : (∫⁻ x, ENNReal.ofReal ((δ x)^(exponent ε)) ∂μ) ≤
    ENNReal.ofReal (R/ε)
  polar : (∫⁻ z, ENNReal.ofReal (F z) ∂ν) ≤ 2 *
    ∫⁻ x, ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (g x r) ∂volume ∂μ

theorem regular (h : Polar μ ν δ F g ε C R) {κ : ℝ} (he : 0 < ε) (hk : 0 < κ) (hp : κ ≤ p) (hq : κ ≤ q)
    (s : ∀ᵐ x ∂μ, Split (g x) C (δ x) p q ε) :
    Integrable F ν ∧ √(∫ z, F z ∂ν) ≤ 2*√(C*R)/√(κ*ε) := by
  have hc := h.weight
  have hr := h.cost
  have localbound : (∫⁻ x, ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (g x r) ∂volume ∂μ)
      ≤ ENNReal.ofReal (2*C/κ) * ENNReal.ofReal (R/ε) := by
    apply le_trans _ (mul_le_mul_right h.boundary (ENNReal.ofReal (2*C/κ)))
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [h.pos,s] with x hx hs
    simpa only [ENNReal.ofReal_mul (by positivity : 0 ≤ 2*C/κ)] using
      radial hs hx hp hq hc hk
  have bnd : (∫⁻ z, ENNReal.ofReal (F z) ∂ν) ≤ ENNReal.ofReal ((2*√(C*R)/√(κ*ε))^2) := by
    apply (h.polar.trans (mul_le_mul_of_nonneg_left localbound (by positivity : (0:ℝ≥0∞) ≤ 2))).trans_eq
    rw [div_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    rw [show (2:ℝ)^2*(C*R)/(κ*ε) = 2*(2*C/κ*(R/ε)) by ring,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 2*C/κ)]
    norm_num
  have finite := bnd.trans_lt ENNReal.ofReal_lt_top
  have i : Integrable F ν := by
    refine ⟨h.measurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal h.nonneg]
    exact finite
  refine ⟨i, Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
  rw [integral_eq_lintegral_of_nonneg_ae h.nonneg h.measurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top bnd).trans_eq
    (ENNReal.toReal_ofReal (sq_nonneg _))

end NonLocalLib.Application.N15.Shell
