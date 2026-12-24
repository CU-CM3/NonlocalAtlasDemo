module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10Laplace
import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional Metric
open scoped RealInnerProductSpace ContDiff NNReal

noncomputable section

namespace NonLocalLib.Application.C10

open scoped FourierTransform Real

namespace Inversion

variable {n : ℕ} {s t : ℝ}

/-- Scalar Gaussian and its directional first moment. -/
def G (t : ℝ) (z : Space n) : ℂ := heat t z

def P (t : ℝ) (v z : Space n) : ℂ := (⟪z,v⟫ : ℝ) * G t z

def amplitude (n : ℕ) (t : ℝ) := t^(-(n:ℝ)/2)

theorem Gform (t : ℝ) (z : Space n) :
    G t z = Complex.exp (-(↑(π*t) : ℂ) * ‖z‖^2) := by
  simp only [G,heat,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow]

theorem Gnorm (t : ℝ) (z : Space n) : ‖G t z‖ = heat t z := by
  unfold G heat
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]

theorem integrableG (n : ℕ) (ht : 0 < t) : Integrable (G t (n:=n)) := by
  have hb : 0 < (↑(π*t) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb 0 (0 : Space n)
  simpa only [← Gform,zero_mul,add_zero] using h

theorem first [NeZero n] (ht : 0 < t) :
    Integrable (fun z : Space n => ‖z‖ * ‖G t z‖) := by
  simp only [Gnorm,heat]
  rw [integrable_fun_norm_addHaar volume (f:=fun y : ℝ => y * Real.exp (-(π*t)*y^2))]
  have h : IntegrableOn (fun y : ℝ => y^((n:ℝ)) * Real.exp (-(π*t)*y^2)) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_sq (by positivity) (by
      have h : 0 ≤ (n:ℝ) := by positivity
      linarith)
  apply h.congr_fun _ measurableSet_Ioi
  intro y _
  simp only [smul_eq_mul,Space,finrank_euclideanSpace_fin,Real.rpow_natCast,
    ← mul_assoc,← pow_succ,Nat.sub_add_cancel (NeZero.one_le : 1 ≤ n)]

theorem integrableP [NeZero n] (ht : 0 < t) (v : Space n) : Integrable (P t v) := by
  refine ((first (n:=n) ht).const_mul ‖v‖).mono' (by unfold P G heat; fun_prop) ?_
  filter_upwards with z
  rw [P,norm_mul,Complex.norm_real]
  have h := norm_inner_le_norm (𝕜:=ℝ) z v
  exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq (by ring)

theorem fourierG (n : ℕ) (ht : 0 < t) :
    𝓕 (G t (n:=n)) = fun x => (amplitude n t : ℂ) * G t⁻¹ x := by
  have hb : 0 < (↑(π*t) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  funext x
  rw [show G t = fun z : Space n => Complex.exp (-(↑(π*t) : ℂ) * ‖z‖^2)
    from funext (Gform t),fourier_gaussian_innerProductSpace hb]
  have he : (π : ℂ) / ↑(π*t) = (↑(t⁻¹) : ℂ) := by
    push_cast
    field_simp
  rw [he,Gform]
  congr 1
  · have ha : amplitude n t = (t⁻¹)^((n:ℝ)/2) := by
      rw [Real.inv_rpow ht.le,← Real.rpow_neg ht.le,← neg_div]
      rfl
    rw [ha,Complex.ofReal_cpow (by positivity)]
    simp [Space]
  · congr 1
    push_cast
    field_simp

theorem Gderiv (t : ℝ) (x v : Space n) :
    fderiv ℝ (G t) x v = -2 * π * t * ⟪x,v⟫ * G t x := by
  have hd := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(π*t))).exp
  have h := (Complex.ofRealCLM.hasFDerivAt.comp x hd).fderiv
  change fderiv ℝ (Complex.ofRealCLM ∘ fun y : Space n => Real.exp (-(π*t)*‖y‖^2)) x v = _
  rw [h]
  simp [G,heat,two_smul]
  ring

theorem ampScale (n : ℕ) (ht : 0 < t) : scale n t = amplitude n t * t⁻¹ := by
  rw [scale,amplitude,Real.rpow_sub_one ht.ne',div_eq_mul_inv]

theorem fourierP [NeZero n] (ht : 0 < t) (v ξ : Space n) :
    𝓕 (P t v) ξ = -Complex.I * scale n t * P t⁻¹ v ξ := by
  let L := innerSL ℝ (E:=Space n)
  have h₀ := integrableG n ht
  have h₁ := first (n:=n) ht
  have hi : Integrable (VectorFourier.fourierSMulRight L (G t)) := by
    refine (h₁.const_mul (2 * π * ‖L‖)).mono' (h₀.1.fourierSMulRight (L:=L)) ?_
    filter_upwards with x
    exact (VectorFourier.norm_fourierSMulRight_le L (G t) x).trans_eq (by ring)
  let c := -(2 * (π:ℂ) * Complex.I)
  have he : fderiv ℝ (𝓕 (G t)) ξ v = c * 𝓕 (P t v) ξ := by
    rw [Real.fderiv_fourier h₀ h₁,Real.fourier_continuousLinearMap_apply hi]
    exact congrFun (VectorFourier.fourierIntegral_const_smul Real.fourierChar volume
      (innerₗ (Space n)) (P t v) c) ξ
  have hd : DifferentiableAt ℝ (G t⁻¹) ξ := by
    have hh := ((hasStrictFDerivAt_norm_sq ξ).hasFDerivAt.const_mul (-(π*t⁻¹))).exp
    exact (Complex.ofRealCLM.hasFDerivAt.comp ξ hh).differentiableAt
  rw [fourierG n ht] at he
  rw [(hd.hasFDerivAt.const_mul (amplitude n t : ℂ)).fderiv] at he
  change (amplitude n t : ℂ) * fderiv ℝ (G t⁻¹) ξ v = _ at he
  rw [Gderiv] at he
  have hc : c ≠ 0 := by unfold c; exact neg_ne_zero.mpr (mul_ne_zero (by positivity) Complex.I_ne_zero)
  apply mul_left_cancel₀ hc
  rw [← he,ampScale n ht]
  unfold c P
  push_cast
  linear_combination -2 * π * ↑(amplitude n t) * (↑t : ℂ)⁻¹ * ↑⟪ξ,v⟫ * G t⁻¹ ξ * Complex.I_sq

#print axioms fourierP

theorem flipPair {f g : Space n → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ z, 𝓕 f z * g z) = ∫ ξ, f ξ * 𝓕 g ξ := by
  have he : (innerₗ (Space n)).flip = innerₗ (Space n) := by
    ext x y
    change ⟪y,x⟫ = ⟪x,y⟫
    exact real_inner_comm _ _
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L:=innerₗ (Space n)) Real.continuous_fourierChar
    (show Continuous (fun p : Space n × Space n => ⟪p.1,p.2⟫) by fun_prop) hf hg
  rw [he] at h
  exact h

theorem invScale (n : ℕ) (ht : 0 < t) :
    scale n t * scale n t⁻¹ = 1 := by
  unfold scale
  rw [Real.inv_rpow ht.le,mul_inv_cancel₀ (Real.rpow_pos_of_pos ht _).ne']

/-- Fourier duality with a directional Gaussian derivative. -/
theorem momentPair [NeZero n] (ht : 0 < t) (v : Space n) {b : Space n → ℂ}
    (hb : Integrable b) :
    (∫ z, P t v z * b z) =
      Complex.I * scale n t * ∫ ξ, P t⁻¹ v ξ * 𝓕 b ξ := by
  rw [← flipPair (integrableP (inv_pos.mpr ht) v) hb,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [fourierP (inv_pos.mpr ht),inv_inv]
  have he : (scale n t : ℂ) * scale n t⁻¹ = 1 := by
    exact_mod_cast invScale n ht
  symm
  calc
    _ = -(Complex.I^2) * ((scale n t : ℂ) * scale n t⁻¹) * (P t v z * b z) := by ring
    _ = _ := by rw [Complex.I_sq,he]; ring

#print axioms momentPair

def phase (ξ z : Space n) : ℂ := Real.fourierChar (-⟪z,ξ⟫)

def plane (ξ v z : Space n) : ℂ := (⟪z,v⟫ : ℝ) * (phase (-ξ) z - 1)

theorem phaseContinuous (ξ : Space n) : Continuous (phase ξ) := by
  unfold phase
  fun_prop

theorem phaseNorm (ξ z : Space n) : ‖phase ξ z‖ = 1 := by
  simp [phase]

theorem phaseNegative (ξ z : Space n) : phase (-ξ) z = (Real.fourierChar ⟪z,ξ⟫ : ℂ) := by
  simp [phase]

theorem phaseIntegral (ξ : Space n) (f : Space n → ℂ) :
    (∫ z, phase ξ z * f z) = 𝓕 f ξ := rfl

theorem phaseInt (ξ : Space n) {f : Space n → ℂ} (hf : Integrable f) :
    Integrable (fun z => phase ξ z * f z) := by
  apply hf.mono ((phaseContinuous ξ).aestronglyMeasurable.mul hf.1)
  filter_upwards with z
  simp [phaseNorm]

theorem shifted (ξ z : Space n) (f : Space n → ℂ) :
    (∫ x, phase ξ x * f (x+z)) = phase (-ξ) z * 𝓕 f ξ := by
  rw [phaseNegative]
  exact congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (innerₗ (Space n)) f z) ξ

theorem planeMoment [NeZero n] (ht : 0 < t) (ξ v : Space n) :
    (∫ z, G t z * plane ξ v z) = Complex.I * scale n t * P t⁻¹ v ξ := by
  have hi := integrableP ht v
  have h₀ : (∫ z, P t v z) = 0 := by
    have h := fourierP ht v 0
    simpa [← phaseIntegral,phase,P] using h
  have he : (fun z => G t z * plane ξ v z) =
      fun z => phase (-ξ) z * P t v z - P t v z := by
    funext z
    unfold plane P
    ring
  rw [he,integral_sub (phaseInt _ hi) hi,h₀,sub_zero,phaseIntegral,fourierP ht]
  simp only [P,G,heat,inner_neg_left,norm_neg,Complex.ofReal_neg]
  ring

#print axioms planeMoment

end Inversion

end NonLocalLib.Application.C10
