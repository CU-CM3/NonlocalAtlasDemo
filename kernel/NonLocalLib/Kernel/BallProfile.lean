module

public import NonLocalLib.Kernel.RadialPrincipalValue
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A normalized family with uniform second-moment density on the ball

In one dimension its signed directional weight has the size of 1/|z|
near zero. This separates the domain of an ordinary plus row from the
domain of its principal value.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Module Filter Topology Set
open scoped RealInnerProductSpace

namespace NonLocalLib.Kernel.RadialDerivative

open Isotropic

section Rows

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The only obstruction to the ordinary plus row, once the centered
integral exists, is its constant part. -/
theorem plus_integrable_iff {k : ℝ → ℝ} {e : E} {f : E → ℂ} {x : E}
    (hi : Integrable (fun z => edge k e f z x) volume) :
    Integrable (plus k e f x) volume ↔ f x = 0 ∨ Integrable (oddWeight k e) volume := by
  have hsplit : plus k e f x =
      fun z => edge k e f z x + oddWeight k e z * (2 * f x) := by
    funext z
    unfold plus edge Increment.diff
    ring
  rw [hsplit]
  constructor
  · intro h
    by_cases hx : f x = 0
    · exact Or.inl hx
    · right
      apply (((h.sub hi).div_const (2 * f x))).congr
      filter_upwards with z
      rw [Pi.sub_apply, add_sub_cancel_left, mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero hx)]
  · rintro (hx | ho)
    · simpa only [hx, mul_zero, add_zero] using hi
    · exact hi.add (ho.mul_const _)

end Rows

namespace BallProfile

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def density (δ : ℝ) : ℝ := finrank ℝ E / volume.real (ball (0 : E) δ)

def profile (δ r : ℝ) : ℝ := if r < δ then density E δ / r ^ 2 else 0

variable [Nontrivial E] {δ : ℝ}

omit [Nontrivial E] in
theorem volume_pos (hδ : 0 < δ) : 0 < volume.real (ball (0 : E) δ) :=
  ENNReal.toReal_pos (measure_ball_pos volume _ hδ).ne' measure_ball_lt_top.ne

theorem density_pos (hδ : 0 < δ) : 0 < density E δ :=
  div_pos (Nat.cast_pos.mpr (finrank_pos (R := ℝ))) (volume_pos E hδ)

theorem moment_ae (δ : ℝ) :
    (fun z : E => profile E δ ‖z‖ * ‖z‖ ^ 2) =ᵐ[volume]
      (ball (0 : E) δ).indicator (fun _ => density E δ) := by
  filter_upwards [volume.ae_ne (0 : E)] with z hz
  simp only [profile, Set.indicator, mem_ball, dist_zero_right]
  split
  · exact div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))
  · exact zero_mul _

theorem normalized (hδ : 0 < δ) (h₁ : δ ≤ 1) : Profile E (profile E δ) := by
  have hd := density_pos E hδ
  constructor
  · unfold profile
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (by fun_prop) measurable_const
  · intro r _
    unfold profile
    split <;> positivity
  · intro r hr
    exact ite_eq_right (not_lt.mpr (h₁.trans hr.le))
  · have h : Integrable ((ball (0 : E) δ).indicator (fun _ => density E δ)) volume :=
      (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
    exact h.congr (moment_ae E δ).symm
  · rw [integral_congr_ae (moment_ae E δ), integral_indicator_const _ measurableSet_ball,
      smul_eq_mul, density, mul_div_cancel₀ _ (volume_pos E hδ).ne']

theorem shrinking : Shrinking E (profile E) := by
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with δ hδ
  exact ⟨normalized E hδ.1 hδ.2.le, fun _ hr => ite_eq_right (not_lt.mpr hr)⟩

/-- In dimension one, absolute integrability of the odd coefficient would
force integrability of the inverse function on a positive half interval. -/
theorem odd_not_integrable (hδ : 0 < δ) :
    ¬ Integrable (oddWeight (profile ℝ δ) (1 : ℝ)) volume := by
  intro ho
  have hd := density_pos ℝ hδ
  have hi : IntegrableOn (fun r : ℝ => r ^ (-(1 : ℝ))) (Ioo 0 δ) := by
    apply (ho.norm.div_const (density ℝ δ)).integrableOn.congr_fun _ measurableSet_Ioo
    intro r hr
    have hr₀ := hr.1
    change ‖oddWeight (profile ℝ δ) (1 : ℝ) r‖ / density ℝ δ = r ^ (-(1 : ℝ))
    rw [oddWeight, profile, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hr₀, ite_eq_left hr.2, Real.inner_apply, one_mul, Real.rpow_neg_one,
      abs_of_pos (by positivity : 0 < density ℝ δ / r ^ 2 * r)]
    field_simp
  exact lt_irrefl _ ((intervalIntegral.integrableOn_Ioo_rpow_iff hδ).mp hi)

theorem plus_domain (hδ : 0 < δ) (h₁ : δ ≤ 1) (u : Data ℝ) :
    ∀ᵐ x, Integrable (plus (profile ℝ δ) 1 (physical u) x) volume ↔ physical u x = 0 := by
  filter_upwards [row_integrable_ae (normalized ℝ hδ h₁) (e := (1 : ℝ)) norm_one u]
    with x hx
  rw [plus_integrable_iff hx, or_iff_left (odd_not_integrable hδ)]

end BallProfile

end NonLocalLib.Kernel.RadialDerivative
