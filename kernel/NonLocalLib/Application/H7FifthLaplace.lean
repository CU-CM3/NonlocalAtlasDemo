module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · A positive Laplace representation of the real Stieltjes transform
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open Real Filter Topology Set MeasureTheory
open scoped NNReal ENNReal
variable {α τ t s r p : ℝ} {x y z : ℂ} {μ : Measure ℝ}

abbrev positiveLine := (volume : Measure ℝ).restrict (Ioi 0)

theorem positive_ae : ∀ᵐ s ∂positiveLine, 0 < s := ae_restrict_mem measurableSet_Ioi

def laplacePair (α r t s : ℝ) := s^(α-1) * exp (-(t*s)) * exp (-(r*t))

theorem laplace_meas (α r : ℝ) :
    Measurable (Function.uncurry (laplacePair α r)) := by
  exact ((measurable_snd.pow_const (α-1)).mul (Real.continuous_exp.measurable.comp
    (measurable_fst.mul measurable_snd).neg)).mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_fst).neg)

theorem laplace_left (ha : 0 < α) (ht : 0 < t) (r : ℝ) :
    (∫ s, laplacePair α r t s ∂positiveLine) =
      Gamma α * (t^(1-α-1)*exp (-(r*t))) := by
  unfold laplacePair positiveLine
  rw [integral_mul_const,Real.integral_rpow_mul_exp_neg_mul_Ioi ha ht,
    one_div,Real.inv_rpow ht.le,← Real.rpow_neg ht.le,show 1-α-1 = -α by ring]
  ring

theorem laplace_right (hr : 0 < r) (hs : 0 < s) (α : ℝ) :
    (∫ t, laplacePair α r t s ∂positiveLine) = s^(α-1)/(r+s) := by
  have h : (fun t => laplacePair α r t s) =
      fun t => s^(α-1) * exp ((-(r+s))*t) := by
    ext t
    rw [laplacePair,mul_assoc,← Real.exp_add,show -(t*s)+-(r*t) = -(r+s)*t by ring]
  rw [h,positiveLine,integral_const_mul,integral_exp_mul_Ioi (by linarith : -(r+s) < 0),
    mul_zero,Real.exp_zero,neg_div_neg_eq,mul_one_div]

theorem gamma_integrability (ha : 0 < α) (hr : 0 < r) :
    Integrable (fun s : ℝ => s^(α-1)*exp (-(r*s))) positiveLine := by
  by_contra h
  have hf := integral_undef h
  rw [positiveLine,Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr] at hf
  exact (mul_pos (Real.rpow_pos_of_pos (by positivity) α) (Gamma_pos_of_pos ha)).ne' hf

theorem laplace_integrability (ha : 0 < α) (ha' : α < 1) (hr : 0 < r) :
    Integrable (Function.uncurry (laplacePair α r)) (positiveLine.prod positiveLine) := by
  apply (integrable_prod_iff (laplace_meas α r).aestronglyMeasurable).mpr
  constructor
  · exact positive_ae.mono fun t ht => (gamma_integrability ha ht).mul_const (exp (-(r*t)))
  · apply ((gamma_integrability (sub_pos.mpr ha') hr).const_mul (Gamma α)).congr
    filter_upwards [positive_ae] with t ht
    rw [← laplace_left ha ht]
    apply integral_congr_ae
    filter_upwards [positive_ae] with s hs
    change laplacePair α r t s = ‖laplacePair α r t s‖
    rw [Real.norm_eq_abs,abs_of_nonneg]
    unfold laplacePair
    positivity

def betaNorm (α : ℝ) := Gamma α * Gamma (1-α)

theorem betaNorm_pos (ha : 0 < α) (ha' : α < 1) : 0 < betaNorm α :=
  mul_pos (Gamma_pos_of_pos ha) (Gamma_pos_of_pos (sub_pos.mpr ha'))

theorem stieltjes_integrable_real (ha : 0 < α) (ha' : α < 1) (hr : 0 < r) :
    Integrable (fun s => s^(α-1)/(r+s)) positiveLine :=
  (laplace_integrability ha ha' hr).integral_prod_right.congr
    (positive_ae.mono fun _ hs => laplace_right hr hs α)

theorem stieltjes_real (ha : 0 < α) (ha' : α < 1) (hr : 0 < r) :
    (∫ s, s^(α-1)/(r+s) ∂positiveLine) = r^(α-1) * betaNorm α := by
  have he := integral_integral_swap (laplace_integrability ha ha' hr)
  have hf : (∫ s, ∫ t, laplacePair α r t s ∂positiveLine ∂positiveLine) =
      ∫ s, s^(α-1)/(r+s) ∂positiveLine :=
    integral_congr_ae (positive_ae.mono fun _ hs => laplace_right hr hs α)
  have hg : (∫ t, ∫ s, laplacePair α r t s ∂positiveLine ∂positiveLine) =
      ∫ t, Gamma α * (t^(1-α-1)*exp (-(r*t))) ∂positiveLine :=
    integral_congr_ae (positive_ae.mono fun t ht => laplace_left ha ht r)
  rw [← hf,← he,hg,integral_const_mul,positiveLine,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (sub_pos.mpr ha') hr,
    one_div,Real.inv_rpow hr.le,← Real.rpow_neg hr.le,neg_sub,betaNorm]
  ring

#print axioms stieltjes_real

end NonLocalLib.Application.H7.Fifth
