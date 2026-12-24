module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10Laplacian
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

variable {ψ : Space n → ℝ}

def ordinary (ψ : Space n → ℝ) (v x : Space n) := fderiv ℝ ψ x v

theorem ordinarySmooth (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (v : Space n) :
    ContDiff ℝ ∞ (ordinary ψ v) ∧ HasCompactSupport (ordinary ψ v) := by
  exact ⟨(hd.fderiv_right (by simp)).clm_apply contDiff_const,
    (hc.fderiv ℝ).comp_left (g:=fun l : Space n →L[ℝ] ℝ => l v) rfl⟩

theorem ordinarySymbol (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (v ξ : Space n) :
    𝓕 (toC (ordinary ψ v)) ξ = Complex.I * (↑(2*π) : ℂ) * ⟪ξ,v⟫ * 𝓕 (toC ψ) ξ := by
  have hm : HasCompactSupport (toC ψ) := hc.comp_left (g:=Complex.ofRealCLM) (by simp)
  have h : ContDiff ℝ ∞ (toC ψ) := Complex.ofRealCLM.contDiff.comp hd
  have hi : Integrable (fderiv ℝ (toC ψ)) :=
    (h.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hm.fderiv ℝ)
  have he : toC (ordinary ψ v) = fun x => fderiv ℝ (toC ψ) x v := by
    funext x
    have e := (Complex.ofRealCLM.hasFDerivAt.comp x
      (hd.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [show toC ψ = Complex.ofRealCLM ∘ ψ from rfl,e]
    rfl
  rw [he,← Real.fourier_continuousLinearMap_apply hi,
    Real.fourier_fderiv (h.continuous.integrable_of_hasCompactSupport hm)
      (h.differentiable (by simp)) hi,VectorFourier.fourierSMulRight_apply]
  simp [Complex.real_smul,show innerSL ℝ ξ v = ⟪ξ,v⟫ from rfl]
  ring

theorem smoothContinuous [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    Continuous (grad s ψ) := by
  obtain ⟨L,hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd (by simp)
  obtain ⟨B,hB⟩ := ((hc.isCompact_range hd.continuous).image continuous_norm).bddAbove
  have hb : ∀ x, ‖ψ x‖ ≤ B := fun x => hB ⟨ψ x,⟨x,rfl⟩,rfl⟩
  let c := normalization n s
  let d := fun z : Space n => majorant (Module.finrank ℝ (Space n)) c s L B ‖z‖
  have hi : Integrable d := majorant_integrable hs hs' _ _ _
  have he (x z : Space n) : ‖increment s ψ x z‖ ≤ d z := by
    rw [increment,NonLocalLib.Kernel.Translation.slope,norm_smul]
    have hcp := (normalization_pos n hs hs').le
    unfold d c
    rw [norm_kernel hcp hs,majorant]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hcp (Real.rpow_nonneg (norm_nonneg _) _))
    split
    · simpa using hl.norm_sub_le (x+z) x
    · exact (norm_sub_le _ _).trans ((add_le_add (hb _) (hb _)).trans_eq (two_mul B).symm)
  have hrow := (smoothGradient hs hs' hd hc).2.1
  apply continuous_iff_continuousAt.mpr
  intro x
  exact tendsto_integral_filter_of_dominated_convergence d
    (Eventually.of_forall fun y => (hrow y).1)
    (Eventually.of_forall fun y => ae_of_all _ (he y)) hi (ae_of_all _ fun z => by
      have ht : Continuous (fun y => increment s ψ y z) := by
        have h := hd.continuous
        unfold increment NonLocalLib.Kernel.Translation.slope
        fun_prop
      exact ht.continuousAt)

theorem pairParseval {f g : Space n → ℂ} (hf : Integrable f)
    (hg : Integrable g) (hcg : Continuous g) (hig : Integrable (𝓕 g)) :
    (∫ x, f x * g x) = ∫ ξ, 𝓕 f ξ * 𝓕 g (-ξ) := by
  rw [flipPair hf hig.comp_neg]
  apply integral_congr_ae
  filter_upwards with x
  congr 1
  rw [← hg.fourierInv_fourier_eq hig (hcg.continuousAt (x:=x)),Real.fourierInv_eq_fourier_neg,
    ← phaseIntegral,← phaseIntegral,← integral_neg_eq_self (fun z => phase (-x) z * 𝓕 g z)]
  simp [phase]

#print axioms ordinarySymbol
#print axioms smoothContinuous
#print axioms pairParseval

theorem componentTransform [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (v : Space n) :
    Integrable (𝓕 (component (grad s ψ) v)) := by
  have hm : HasCompactSupport (toC ψ) := hc.comp_left (g:=Complex.ofRealCLM) (by simp)
  have h : ContDiff ℝ ∞ (toC ψ) := Complex.ofRealCLM.contDiff.comp hd
  let f := hm.toSchwartzMap h
  have hg := (smoothGradient hs hs' hd hc).2.2.2.1
  have hi : Integrable (component (grad s ψ) v) := (hg.const_inner (𝕜:=ℝ) v).ofReal
  have hs1 : Integrable (fun ξ => ‖ξ‖ * ‖𝓕 (toC ψ) ξ‖) := by
    change Integrable (fun ξ => ‖ξ‖ * ‖𝓕 ⇑f ξ‖)
    simpa only [SchwartzMap.fourier_coe,pow_one] using
      (𝓕 f : SchwartzMap (Space n) ℂ).integrable_pow_mul volume 1
  have hs2 := ((origin hd hc).1.norm.add hs1).const_mul ((2*π)^s * ‖v‖)
  refine hs2.mono' (continuousTransform hi).aestronglyMeasurable ?_
  filter_upwards [nonzero] with ξ hξ
  have hp := norm_pos_iff.mpr hξ
  have hx : ‖ξ‖ ^ s ≤ 1 + ‖ξ‖ := by
    rcases le_total ‖ξ‖ 1 with h₁|h₁
    · exact (Real.rpow_le_one hp.le h₁ hs.le).trans (by linarith)
    exact (Real.rpow_le_rpow_of_exponent_le h₁ hs'.le).trans (by rw [Real.rpow_one]; linarith)
  simp only [symbol hs hs' hd hc hξ v,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ dual s ‖ξ‖ by unfold dual; positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (norm_inner_le_norm (𝕜:=ℝ) ξ v) (by unfold dual; positivity)) (norm_nonneg _)).trans ?_
  rw [dual,Real.rpow_sub_one hp.ne',mul_assoc ((2*π)^s),← mul_assoc (‖ξ‖^s / ‖ξ‖),
    div_mul_cancel₀ _ hp.ne']
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hx (norm_nonneg _)) (by positivity)) (norm_nonneg _)).trans_eq
    (by dsimp; ring)

/-- This is the analogue of the Riesz potential cancellation in Lemma
3.28 for scalar tests.  It applies to the complete jump class of order
1−s, in particular to characteristic functions of balls. -/
def ratio (n : ℕ) [NeZero n] (s : ℝ) := (lapConst n (1-s)).re * ((2*π)^s/(2*π))

theorem ratioNegative [NeZero n] (hs : 0 < s) (hs' : s < 1) : ratio n s < 0 := by
  exact mul_neg_of_neg_of_pos (lapNegative (by linarith) (by linarith)) (by positivity)

theorem directional [NeZero n] (hs : 0 < s) (hs' : s < 1)
    {u : Space n → ℝ} (hm : Measurable u) (hu : Integrable u)
    (hj : Integrable (jump (1-s) u) (volume.prod volume))
    (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (v : Space n) :
    (∫ x, frac (1-s) u x * ⟪v, grad s ψ x⟫) =
      ratio n s * ∫ x, u x * ordinary ψ v x := by
  let a := lapConst n (1-s) * (↑((2*π)^s/(2*π)) : ℂ)
  have hi : Integrable (toC (frac (1-s) u)) := (radInt hm hj).integral_prod_left.ofReal
  have hg := (smoothGradient hs hs' hd hc).2.2.2.1
  have hgi : Integrable (component (grad s ψ) v) := (hg.const_inner (𝕜:=ℝ) v).ofReal
  have hgc : Continuous (component (grad s ψ) v) :=
    Complex.continuous_ofReal.comp (continuous_const.inner (smoothContinuous hs hs' hd hc))
  obtain ⟨hd',hc'⟩ := ordinarySmooth hd hc v
  have hi' : Integrable (toC (ordinary ψ v)) :=
    (hd'.continuous.integrable_of_hasCompactSupport hc').ofReal
  have he : (↑(∫ x, frac (1-s) u x * ⟪v, grad s ψ x⟫) : ℂ) =
      a * (↑(∫ x, u x * ordinary ψ v x) : ℂ) := by
    rw [← integral_complex_ofReal,← integral_complex_ofReal]
    simp only [Complex.ofReal_mul]
    change (∫ x, toC (frac (1-s) u) x * component (grad s ψ) v x) =
      a * ∫ x, toC u x * toC (ordinary ψ v) x
    rw [pairParseval hi hgi hgc (componentTransform hs hs' hd hc v),
      pairParseval (show Integrable (toC u) from hu.ofReal) hi'
        (Complex.continuous_ofReal.comp hd'.continuous) (origin hd' hc').1,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [nonzero] with ξ hξ
    have hp := norm_pos_iff.mpr hξ
    have hr : ‖ξ‖ ^ (1-s) * dual s ‖ξ‖ = (2*π)^s := by
      rw [dual,mul_left_comm,← Real.rpow_add hp,show 1-s+(s-1) = 0 by ring,Real.rpow_zero,mul_one]
    rw [fracSymbol hm hu hj hξ,symbol hs hs' hd hc (neg_ne_zero.mpr hξ) v,
      ordinarySymbol hd hc,norm_neg]
    unfold a
    rw [← hr]
    push_cast
    field_simp
  have he' := congrArg Complex.re he
  simpa only [a,ratio,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero] using he'

#print axioms directional

end Inversion

end NonLocalLib.Application.C10
