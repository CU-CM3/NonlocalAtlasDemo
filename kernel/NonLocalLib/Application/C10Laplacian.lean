module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10Translation
public import NonLocalLib.Application.C10BallTests
public import NonLocalLib.Application.C10Layers
public import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Tactic.FieldSimp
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

/-- Unnormalised fractional Laplacian, with the forward increment sign.
The scalar normalisation needed in the strictness argument is recovered
from its symbol, independently of the Riesz potential calculus. -/
def rad (s : ℝ) (u : Space n → ℝ) (x z : Space n) := (u (x+z)-u x) * weight s z

def frac (s : ℝ) (u : Space n → ℝ) (x : Space n) := ∫ z, rad s u x z

def lapSymbol (s : ℝ) (ξ z : Space n) := (weight s z : ℂ) * (phase (-ξ) z - 1)

def lapConst (n : ℕ) [NeZero n] (s : ℝ) := ∫ z, lapSymbol s (axis n) z

theorem phaseDiff (ξ z : Space n) :
    ‖phase (-ξ) z - 1‖ ≤ 2 ∧ ‖phase (-ξ) z - 1‖ ≤ 2 * (2 * π * ‖ξ‖) * ‖z‖ := by
  have h := norm_sub_le (phase (-ξ) z) 1
  rw [phaseNorm,norm_one,one_add_one_eq_two] at h
  refine ⟨h,?_⟩
  let a := (↑(2 * π * ⟪z,ξ⟫) : ℂ) * Complex.I
  have ha : ‖a‖ ≤ 2 * π * ‖ξ‖ * ‖z‖ := by
    rw [show a = _ from rfl,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*π),mul_assoc (2*π)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_comm]
    exact abs_real_inner_le_norm _ _
  by_cases h' : ‖a‖ ≤ 1
  · rw [phaseNegative,Real.fourierChar_apply]
    exact (Complex.norm_exp_sub_one_le h').trans (by linarith)
  exact h.trans (by linarith)

theorem lapInt [NeZero n] (hs : 0 < s) (hs' : s < 1) (ξ : Space n) :
    Integrable (lapSymbol s ξ) := by
  have hm : Measurable (lapSymbol s ξ) := by
    have hc := phaseContinuous (-ξ)
    unfold lapSymbol weight
    fun_prop
  refine (majorant_integrable (E:=Space n) (μ:=volume) hs hs' 1 (2 * (2 * π * ‖ξ‖)) 1).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with z
  rw [lapSymbol,norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ weight s z by
    unfold weight; positivity),majorant,one_mul,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by unfold weight; positivity)
  split
  · exact (phaseDiff ξ z).2
  · simpa using (phaseDiff ξ z).1

theorem lapNegative [NeZero n] (hs : 0 < s) (hs' : s < 1) : (lapConst n s).re < 0 := by
  let e := axis n
  have hi := lapInt hs hs' e
  let g := fun z => -(lapSymbol s e z).re
  have hr (z) : g z = weight s z * (1-(phase (-e) z).re) := by
    simp [g,lapSymbol,Complex.mul_re]
    ring
  have hn (z) : 0 ≤ g z := by
    rw [hr]
    exact mul_nonneg (by unfold weight; positivity)
      (sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (phaseNorm _ _)))
  have h : 0 < ∫ z, g z := by
    apply (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ hn) hi.re.neg).mpr
    let U := {z | (phase (-e) z).re < 0}
    have hu : IsOpen U := isOpen_lt (phaseContinuous (-e)).re continuous_const
    have hu' : U.Nonempty := by
      refine ⟨(1/2:ℝ) • e,?_⟩
      change (phase (-e) _).re < 0
      rw [phaseNegative,real_inner_smul_left,real_inner_self_eq_norm_sq,show ‖e‖ = 1 from unit n,
        Real.fourierChar_apply,show 2*π*(1/2*1^2) = π by ring,Complex.exp_pi_mul_I]
      norm_num
    refine (hu.measure_pos volume hu').trans_le (measure_mono ?_)
    intro z hz
    change (phase (-e) z).re < 0 at hz
    have hz' : z ≠ 0 := by intro h; norm_num [h,phase] at hz
    show g z ≠ 0
    rw [hr]
    exact (mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz') _) (by linarith)).ne'
  unfold g at h
  have he : (∫ z, (lapSymbol s e z).re) = (lapConst n s).re := integral_re hi
  rwa [integral_neg,he,neg_pos] at h

#print axioms lapNegative

theorem lapScale [NeZero n] (s : ℝ) {ξ : Space n} (hξ : ξ ≠ 0) :
    (∫ z, lapSymbol s ξ z) = (↑(‖ξ‖^s) : ℂ) * lapConst n s := by
  let w := ‖ξ‖⁻¹ • ξ
  have hw : ‖axis n‖ = ‖w‖ := (unit n).trans (norm_smul_inv_norm (𝕜:=ℝ) hξ).symm
  let A := (Submodule.span ℝ {axis n - w})ᗮ.reflection
  have ha : A (axis n) = w := Submodule.reflection_sub hw
  have he : ‖ξ‖ • A (axis n) = ξ := by
    rw [ha,show w = ‖ξ‖⁻¹ • ξ from rfl,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hξ),one_smul]
  have hp := norm_pos_iff.mpr hξ
  let g := fun z => lapSymbol s (axis n) (‖ξ‖ • z)
  let c := ‖ξ‖ ^ (-(n:ℝ)-s)
  have h1 : g ∘ A.symm = fun x => (c:ℂ) * lapSymbol s ξ x := by
    funext x
    have h2 : ⟪‖ξ‖ • A.symm x,axis n⟫ = ⟪x,ξ⟫ := by
      rw [real_inner_smul_left,← A.inner_map_map (A.symm x),A.apply_symm_apply,← real_inner_smul_right,he]
    simp only [g,Function.comp_apply,lapSymbol,phaseNegative,h2,weight,norm_smul,
      A.symm.norm_map,Real.norm_of_nonneg hp.le,Real.mul_rpow hp.le (norm_nonneg x),
      show Module.finrank ℝ (Space n) = n by simp [Space],Complex.ofReal_mul,c,mul_assoc]
  have hi := A.symm.measurePreserving.integral_comp A.symm.toHomeomorph.measurableEmbedding g
  change (∫ x, (g ∘ A.symm) x) = ∫ x, g x at hi
  rw [h1,integral_const_mul] at hi
  unfold g at hi
  rw [volume.integral_comp_smul_of_nonneg (lapSymbol s (axis n)) ‖ξ‖
    (hR:=hp.le),Complex.real_smul,show Module.finrank ℝ (Space n) = n by simp [Space]] at hi
  apply mul_left_cancel₀ (show (c:ℂ) ≠ 0 by exact_mod_cast (Real.rpow_pos_of_pos hp _).ne')
  rw [hi,← mul_assoc,← Complex.ofReal_mul,show c * ‖ξ‖ ^ s = (‖ξ‖ ^ n)⁻¹ by
    rw [show c = _ from rfl,← Real.rpow_add hp,sub_add_cancel,Real.rpow_neg hp.le,Real.rpow_natCast]]
  rfl

variable {u : Space n → ℝ}

theorem radInt (hm : Measurable u) (hj : Integrable (jump s u) (volume.prod volume)) :
    Integrable (Function.uncurry (rad s u)) (volume.prod volume) := by
  have hm' : Measurable (Function.uncurry (rad s u)) := by
    unfold Function.uncurry rad weight
    fun_prop
  apply hj.mono' hm'.aestronglyMeasurable
  filter_upwards with p
  simp only [Function.uncurry,rad,jump,norm_mul,Real.norm_eq_abs,abs_of_nonneg
    (show 0 ≤ weight s p.2 by unfold weight; positivity),le_refl]

/-- Fractional Laplacian symbol on the fractional L¹ jump space.
Fubini only sees the complete difference, which is absolutely integrable. -/
theorem fracSymbol [NeZero n] (hm : Measurable u) (hu : Integrable u)
    (hj : Integrable (jump s u) (volume.prod volume)) {ξ : Space n} (hξ : ξ ≠ 0) :
    𝓕 (toC (frac s u)) ξ = (↑(‖ξ‖^s) : ℂ) * lapConst n s * 𝓕 (toC u) ξ := by
  let F := fun x z => phase ξ x * (rad s u x z : ℂ)
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    have h' := (radInt hm hj).ofReal (𝕜:=ℂ)
    refine h'.mono (((phaseContinuous ξ).comp continuous_fst).aestronglyMeasurable.mul h'.1) ?_
    filter_upwards with p
    simp only [F,Function.uncurry,norm_mul,phaseNorm,one_mul]
    exact le_rfl
  have hi' : Integrable (toC u) := hu.ofReal
  have he (z) : (∫ x, F x z) = lapSymbol s ξ z * 𝓕 (toC u) ξ := by
    have h (x) : F x z = (weight s z : ℂ) *
        (phase ξ x * toC u (x+z) - phase ξ x * toC u x) := by
      simp only [F,rad,toC,Complex.ofReal_mul,Complex.ofReal_sub]
      ring
    simp only [h,integral_const_mul]
    rw [integral_sub (phaseInt ξ (hi'.comp_add_right z)) (phaseInt ξ hi'),
      shifted,phaseIntegral,lapSymbol]
    ring
  rw [← phaseIntegral,← lapScale s hξ,← integral_mul_const]
  have he' (x) : phase ξ x * toC (frac s u) x = ∫ z, F x z := by
    simp [F,frac,toC,integral_const_mul,integral_complex_ofReal]
  simp only [he']
  rw [integral_integral_swap hi]
  exact integral_congr_ae (ae_of_all _ he)

#print axioms fracSymbol

end Inversion

end NonLocalLib.Application.C10
