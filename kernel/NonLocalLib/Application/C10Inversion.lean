module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10Symbol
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

variable {f : Space n → ℝ}

def physical (g : Space n → Space n) (x : Space n) : ℂ := ⟪x,g x⟫

def spectral (s : ℝ) (f : Space n → ℝ) (ξ : Space n) : ℂ :=
  -(dual s ‖ξ‖ : ℂ) * ‖ξ‖^2 * 𝓕 (toC f) ξ

theorem contract (g : Space n → Space n) (x : Space n) (t : ℝ) :
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    G t x * physical g x = ∑ i, P t (b i) x * component g (b i) x := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  dsimp only [physical,P,component]
  rw [← b.sum_inner_mul_inner x (g x),Complex.ofReal_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.ofReal_mul]
  change G t x * ((↑⟪x,b i⟫ : ℂ) * ↑⟪b i,g x⟫) = _
  unfold b
  ring

theorem contractSpectrum [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hd : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) {ξ : Space n} (hξ : ξ ≠ 0) (t : ℝ) :
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    G t ξ * spectral s f ξ =
      Complex.I * ∑ i, P t (b i) ξ * 𝓕 (component (grad s f) (b i)) ξ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have he : (‖ξ‖:ℂ)^2 = ∑ i, (↑⟪ξ,b i⟫:ℂ) * ↑⟪ξ,b i⟫ := by
    have h := b.sum_inner_mul_inner ξ ξ
    simp only [real_inner_self_eq_norm_sq,real_inner_comm ξ] at h
    exact_mod_cast h.symm
  dsimp only [spectral]
  rw [he,mul_assoc,Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [symbol hs hs' hd hc hξ]
  unfold b P
  linear_combination -G t ξ * ↑(dual s ‖ξ‖) * (↑⟪ξ,(EuclideanSpace.basisFun (Fin n) ℝ) i⟫:ℂ)^2 *
    𝓕 (toC f) ξ * Complex.I_sq

theorem pairing [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hd : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (ht : 0 < t) :
    (∫ x, G t x * physical (grad s f) x) =
      (scale n t : ℂ) * ∫ ξ, G t⁻¹ ξ * spectral s f ξ := by
  obtain ⟨_,_,_,hi,M,hM⟩ := smoothGradient hs hs' hd hc
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let g := fun i => component (grad s f) (b i)
  have hg (i) : Integrable (g i) := (hi.const_inner (𝕜:=ℝ) (b i)).ofReal
  have h₁ (i) : Integrable (fun x => P t (b i) x * g i x) := by
    refine (integrableP ht _).mul_bdd (hg i).1 (c:=M) ?_
    filter_upwards with x
    rw [show g i x = (↑⟪b i,grad s f x⟫ : ℂ) from rfl,Complex.norm_real]
    exact (norm_inner_le_norm (𝕜:=ℝ) _ _).trans (by
      rw [b.orthonormal.1,one_mul]; exact hM x)
  have h₂ (i) : Integrable (fun ξ => P t⁻¹ (b i) ξ * 𝓕 (g i) ξ) := by
    exact (integrableP (inv_pos.mpr ht) _).mul_bdd
      (continuousTransform (hg i)).aestronglyMeasurable
      (ae_of_all _ (Real.norm_fourier_le_integral_norm (g i)))
  have he : (∫ ξ, G t⁻¹ ξ * spectral s f ξ) =
      Complex.I * ∫ ξ, ∑ i, P t⁻¹ (b i) ξ * 𝓕 (g i) ξ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (nonzero.mono fun _ h => contractSpectrum hs hs' hd hc h _)
  rw [he,integral_finsetSum _ fun i _ => h₂ i]
  have h (x) : G t x * physical (grad s f) x = ∑ i, P t (b i) x * g i x :=
    contract _ x _
  simp only [h]
  rw [integral_finsetSum _ fun i _ => h₁ i,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [momentPair ht _ (hg i)]
  ring

#print axioms pairing

theorem integrated [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hd : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x, (direct n (-s) ‖x‖ : ℂ) * physical (grad s f) x) = -(f 0 : ℂ) := by
  obtain ⟨_,_,hm,hg,M,hM⟩ := smoothGradient hs hs' hd hc
  have hf : Integrable f := hd.continuous.integrable_of_hasCompactSupport hc
  have hF := continuousTransform (hf.ofReal (𝕜:=ℂ))
  have hpm : Measurable (physical (grad s f)) := by unfold physical; fun_prop
  have hsm : Measurable (spectral s f) := by
    have h : Continuous (𝓕 (toC f)) := hF
    unfold spectral dual
    fun_prop
  have hphys (x : Space n) :
      (direct n (-s) ‖x‖ : ℂ) * physical (grad s f) x =
        (↑(normalization n (-s) * ⟪recoveryKernel s x,grad s f x⟫) : ℂ) := by
    rw [← real_inner_smul_left,recoveryDirect,real_inner_smul_left,Complex.ofReal_mul]
    rfl
  have hpi : Integrable (fun x => (direct n (-s) ‖x‖ : ℂ) * physical (grad s f) x) := by
    simp only [hphys]
    have h := recoveryIntegrable hs hs' hg hM 0
    simp only [zero_add] at h
    exact (h.const_mul _).ofReal
  have hspec : (fun ξ => (dual (-s) ‖ξ‖ : ℂ) * spectral s f ξ) =ᵐ[volume]
      fun ξ => -𝓕 (toC f) ξ := by
    filter_upwards [nonzero] with ξ hξ
    have he : (dual (-s) ‖ξ‖ : ℂ) * dual s ‖ξ‖ * ‖ξ‖^2 = 1 := by
      exact_mod_cast dualProduct s (norm_pos_iff.mpr hξ)
    unfold spectral
    calc
      _ = -((dual (-s) ‖ξ‖ : ℂ) * dual s ‖ξ‖ * ‖ξ‖^2) * 𝓕 (toC f) ξ := by ring
      _ = _ := by rw [he]; ring
  obtain ⟨hi,he⟩ := origin hd hc
  have hsi := hi.neg.congr hspec.symm
  have hr := dualExchange (show -s < 1 by linarith) hsm hsi
  rw [integral_congr_ae hspec,integral_neg,he] at hr
  rw [directExchange (by linarith) (by linarith) hpm hpi,hr]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  change (mass n (-s) t : ℂ) * (∫ x, G t x * physical (grad s f) x) =
    ((mass n (-s) t * scale n t : ℝ) : ℂ) * (∫ ξ, G t⁻¹ ξ * spectral s f ξ)
  rw [pairing hs hs' hd hc ht,Complex.ofReal_mul,mul_assoc]

#print axioms integrated

theorem zeroFormula [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hd : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    f 0 = -normalization n (-s) * ∫ z, ⟪recoveryKernel s z,grad s f z⟫ := by
  have h := integrated hs hs' hd hc
  have hp (x : Space n) :
      (direct n (-s) ‖x‖ : ℂ) * physical (grad s f) x =
        (↑(normalization n (-s) * ⟪recoveryKernel s x,grad s f x⟫) : ℂ) := by
    rw [← real_inner_smul_left,recoveryDirect,real_inner_smul_left,Complex.ofReal_mul]
    rfl
  simp only [hp,integral_complex_ofReal,integral_const_mul,← Complex.ofReal_neg,
    Complex.ofReal_inj] at h
  rw [neg_mul,h,neg_neg]

/-- Inversion (3.17) on smooth compact data, with the precise negative
order normalization. No assumed Fourier multiplier or Riesz inversion. -/
theorem inversion [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hd : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : Space n) :
    f x = -normalization n (-s) * ∫ z, ⟪recoveryKernel s z,grad s f (x+z)⟫ := by
  let u := fun y => f (x+y)
  have hd' : ContDiff ℝ ∞ u := hd.comp (contDiff_const.add contDiff_id)
  have hc' : HasCompactSupport u := hc.comp_homeomorph (Homeomorph.addLeft x)
  have he (z) : grad s u z = grad s f (x+z) := by
    simp only [grad,gradient,NonLocalLib.Kernel.Translation.slope,u,add_assoc]
  simpa only [he,show u 0 = f x by simp [u]] using zeroFormula hs hs' hd' hc'

#print axioms inversion

-- claim: C10-t3-12@1
/-- Theorem 3.12, p. 20, (3.18). For any two points and every
smooth compactly supported scalar function, recover the exact
difference from the fractional gradient. Integrability and boundedness
of the gradient, the inverse identity (3.17), and convergence at both
singularities are all proved here or in the imported lemmas. -/
theorem fundamentalTheorem [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hd : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x y : Space n) :
    f y - f x = normalization n (-s) *
      ∫ z, ⟪recoveryKernel s (z-x) - recoveryKernel s (z-y),grad s f z⟫ := by
  obtain ⟨_,_,_,hi,_,hb⟩ := smoothGradient hs hs' hd hc
  exact recoverDifference hs hs' f hi hb (inversion hs hs' hd hc) x y

#print axioms fundamentalTheorem

end Inversion

end NonLocalLib.Application.C10
