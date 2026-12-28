module

public import NonLocalLib.Application.H3
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Differentiating the Laplace law of the positive stable density
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Real
namespace Kinetic
variable {g : ℝ → ℝ} {κ a y : ℝ} {z : ℂ}


abbrev ray := (volume : Measure ℝ).restrict (Ioi 0)

/-- Stable waiting-time density with its scale left visible. -/
structure Stable (g : ℝ → ℝ) (β κ : ℝ) : Prop where
  exponent : 0 < β
  below : β < 1
  scale : 0 < κ
  measurable : Measurable g
  positive : ∀ x > 0, 0 ≤ g x
  integrable : Integrable g ray
  mass : (∫ x in Ioi (0:ℝ), g x) = 1
  law : ∀ s > 0, (∫ x in Ioi (0:ℝ), exp (-s*x)*g x) = exp (-κ*s^β)

def weighted (g : ℝ → ℝ) (s x : ℝ) := x*exp (-s*x)*g x

theorem derivative_bound (hs : 0 < s) (ha : s/2 < a) (hx : 0 < x) :
    ‖-weighted g a x‖ ≤ (2/s)*‖g x‖ := by
  rw [norm_neg,weighted,norm_mul,Real.norm_of_nonneg (mul_nonneg hx.le (exp_pos _).le)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) hs]
  nlinarith [Real.add_one_le_exp (a*x)]

theorem Stable.derivative (h : Stable g β κ) (hs : 0 < s) :
    Integrable (weighted g s) ray ∧
    (∫ x in Ioi (0:ℝ), weighted g s x) = κ*β*s^(β-1)*exp (-κ*s^β) := by
  let F (a x : ℝ) := exp (-a*x)*g x
  have hm (a : ℝ) : Measurable (F a) :=
    (continuous_const.mul continuous_id').rexp.measurable.mul h.measurable
  have hi : Integrable (F s) ray := by
    apply h.integrable.norm.mono' (hm s).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    dsimp only [F]
    rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) hx.le))
  have hg := h.measurable
  have hd : Measurable (fun x => -weighted g s x) := by unfold weighted; fun_prop
  have he (x a : ℝ) : HasDerivAt (fun b => F b x) (-weighted g a x) a := by
    have h₁ := ((((hasDerivAt_id' a).neg).mul_const x).exp).mul_const (g x)
    convert h₁ using 1
    simp only [weighted,Pi.neg_apply]
    ring
  obtain ⟨hi',hh⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := fun a x => -weighted g a x) (Ioi_mem_nhds (half_lt_self hs))
    (Eventually.of_forall (fun a => (hm a).aestronglyMeasurable)) hi hd.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono (fun x hx a ha => derivative_bound hs ha hx))
    (h.integrable.norm.const_mul (2/s)) (Eventually.of_forall fun x a _ => he x a)
  have hv := ((((hasDerivAt_id' s).rpow_const (p := β) (Or.inl hs.ne')).const_mul
    (-κ)).exp)
  have hx := hh.unique (hv.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds hs] with a ha
    exact h.law a ha))
  simp only [integral_neg] at hx
  refine ⟨by simpa using hi'.neg,?_⟩
  linarith

#print axioms Stable.derivative

end Kinetic

end NonLocalLib.Application.H3Fifth
