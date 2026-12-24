module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10Gaussian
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

/-- Directional Fourier multiplier of the singular kernel.
Integrability is supplied by the jump estimate before taking a
slice, so the arbitrary factor need not be divided out. -/
theorem kernelMoment [NeZero n] (hs : 0 < s) (hs' : s < 1)
    {ξ : Space n} (hξ : ξ ≠ 0) (v : Space n) (a : ℂ)
    (hi : Integrable (fun z => (direct n s ‖z‖ : ℂ) * (plane ξ v z * a))) :
    (∫ z, (direct n s ‖z‖ : ℂ) * (plane ξ v z * a)) =
      Complex.I * dual s ‖ξ‖ * ⟪ξ,v⟫ * a := by
  have hm : Measurable (fun z => plane ξ v z * a) := by
    have hc := phaseContinuous (-ξ)
    unfold plane
    fun_prop
  rw [directExchange (by linarith) hs' hm hi,← dualValue hs' hξ]
  rw [← integral_complex_ofReal,← integral_const_mul,← integral_mul_const,← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hi' : (∫ z, (heat t z : ℂ) * (plane ξ v z * a)) =
      Complex.I * scale n t * P t⁻¹ v ξ * a := by
    simp only [← mul_assoc,integral_mul_const]
    exact congrArg (fun z : ℂ => z * a) (planeMoment ht ξ v)
  dsimp only
  rw [hi']
  unfold P G
  push_cast
  ring

#print axioms kernelMoment

variable {f : Space n → ℝ}

def increment (s : ℝ) (f : Space n → ℝ) :=
  NonLocalLib.Kernel.Translation.slope (kernel (normalization n s) s) f

theorem smoothGradient [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hd : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (Function.uncurry (increment s f)) (volume.prod volume) ∧
    (∀ x, Integrable (increment s f x)) ∧ Measurable (grad s f) ∧
    Integrable (grad s f) ∧ ∃ M : ℝ, ∀ x, ‖grad s f x‖ ≤ M := by
  obtain ⟨L,hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd (by simp)
  obtain ⟨B,hB⟩ := ((hc.isCompact_range hd.continuous).image continuous_norm).bddAbove
  have hb : ∀ x, ‖f x‖ ≤ B := fun x => hB ⟨f x,⟨x,rfl⟩,rfl⟩
  let c := normalization n s
  let d := fun z : Space n => majorant (Module.finrank ℝ (Space n)) c s L B ‖z‖
  have hi : Integrable d := majorant_integrable hs hs' _ _ _
  have hm := hd.continuous.stronglyMeasurable
  have hk := measurable_kernel (E := Space n) c s
  let T := Function.uncurry (NonLocalLib.Kernel.Translation.slope (kernel c s) f)
  have ht : StronglyMeasurable T := measurable_slope hm hk
  have he (x z : Space n) : ‖T (x,z)‖ ≤ d z := by
    have hcp := (normalization_pos n hs hs').le
    unfold T Function.uncurry NonLocalLib.Kernel.Translation.slope d c
    rw [norm_smul,norm_kernel hcp hs,majorant]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hcp (Real.rpow_nonneg (norm_nonneg _) _))
    split
    · simpa using hl.norm_sub_le (x+z) x
    · exact (norm_sub_le _ _).trans ((add_le_add (hb _) (hb _)).trans_eq (two_mul B).symm)
  have hnn (z) : 0 ≤ d z := (norm_nonneg _).trans (he 0 z)
  have hT : Integrable T (volume.prod volume) := by
    let χ := (tsupport f).indicator (fun _ => (1:ℝ))
    have hχ : Integrable χ := (integrable_indicator_iff hc.measurableSet).mpr
      (integrableOn_const hc.measure_lt_top.ne)
    have hf := hχ.mul_prod hi
    have hg := (measurePreserving_add_prod volume volume).integrable_comp_of_integrable hf
    apply (hf.add hg).mono' ht.aestronglyMeasurable
    filter_upwards with p
    obtain ⟨x,z⟩ := p
    change ‖T (x,z)‖ ≤ χ x * d z + χ (x+z) * d z
    by_cases h : x ∈ tsupport f
    · rw [show χ x = 1 from indicator_of_mem h _,one_mul]
      refine (he _ _).trans (le_add_of_nonneg_right (mul_nonneg ?_ (hnn _)))
      exact indicator_nonneg (fun _ _ => zero_le_one) _
    rw [show χ x = 0 from indicator_of_notMem h _,zero_mul,zero_add]
    by_cases h' : x+z ∈ tsupport f
    · rw [show χ (x+z) = 1 from indicator_of_mem h' _,one_mul]
      exact he _ _
    simp [χ,T,NonLocalLib.Kernel.Translation.slope,h',image_eq_zero_of_notMem_tsupport h,image_eq_zero_of_notMem_tsupport h']
  have hrow (x) : Integrable (increment s f x) :=
    hi.mono' (ht.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ (he x))
  refine ⟨hT,hrow,ht.integral_prod_right.measurable,hT.integral_prod_left,∫ z, d z,?_⟩
  intro x
  exact (norm_integral_le_integral_norm _).trans (integral_mono (hrow x).norm hi (he x))

#print axioms smoothGradient

def component (g : Space n → Space n) (v x : Space n) : ℂ := ⟪v,g x⟫

def toC (f : Space n → ℝ) (x : Space n) : ℂ := f x

theorem symbolSlice (s : ℝ) (hf : Integrable f) (ξ v z : Space n) :
    (∫ x, phase ξ x * component (increment s f x) v z) =
      (direct n s ‖z‖ : ℂ) * (plane ξ v z * 𝓕 (toC f) ξ) := by
  have hi : Integrable (toC f) := hf.ofReal
  let c := (direct n s ‖z‖ : ℂ) * ⟪z,v⟫
  have h (x) : phase ξ x * component (increment s f x) v z =
      c * (phase ξ x * toC f (x+z) - phase ξ x * toC f x) := by
    simp only [c,component,increment,NonLocalLib.Kernel.Translation.slope,kernelDirect,
      real_inner_smul_right,real_inner_comm v,toC,Complex.ofReal_mul,Complex.ofReal_sub]
    ring
  simp only [h,integral_const_mul]
  rw [integral_sub (phaseInt ξ (hi.comp_add_right z)) (phaseInt ξ hi),
    shifted,phaseIntegral]
  unfold c plane
  ring

/-- The directed fractional gradient multiplier, including the exact
normalization of (2.1). The singular kernel is never split off a
translation difference in the unregularized integral. -/
theorem symbol [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hd : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {ξ : Space n} (hξ : ξ ≠ 0) (v : Space n) :
    𝓕 (component (grad s f) v) ξ = Complex.I * dual s ‖ξ‖ * ⟪ξ,v⟫ * 𝓕 (toC f) ξ := by
  obtain ⟨hi,hr,_⟩ := smoothGradient hs hs' hd hc
  have hf : Integrable f := hd.continuous.integrable_of_hasCompactSupport hc
  let F := fun x z => phase ξ x * component (increment s f x) v z
  have hit : Integrable (Function.uncurry F) (volume.prod volume) := by
    have h' := (hi.const_inner (𝕜:=ℝ) v).ofReal (𝕜:=ℂ)
    refine h'.mono (((phaseContinuous ξ).comp continuous_fst).aestronglyMeasurable.mul h'.1) ?_
    filter_upwards with p
    simp only [F,Function.uncurry,norm_mul,phaseNorm,one_mul,component]
    exact le_rfl
  have he (x) : phase ξ x * component (grad s f) v x = ∫ z, F x z := by
    simp only [F,component,integral_const_mul,integral_complex_ofReal,integral_inner (hr x)]
    rfl
  have h1 : Integrable (fun z => (direct n s ‖z‖ : ℂ) *
      (plane ξ v z * 𝓕 (toC f) ξ)) := by
    exact hit.integral_prod_right.congr (ae_of_all _ (symbolSlice s hf ξ v))
  rw [← phaseIntegral]
  simp only [he]
  rw [integral_integral_swap hit]
  exact (integral_congr_ae (ae_of_all _ (symbolSlice s hf ξ v))).trans
    (kernelMoment hs hs' hξ v _ h1)

#print axioms symbol

theorem continuousTransform {g : Space n → ℂ} (hg : Integrable g) : Continuous (𝓕 g) :=
  VectorFourier.fourierIntegral_continuous (L:=innerₗ (Space n)) Real.continuous_fourierChar
    (show Continuous (fun p : Space n × Space n => ⟪p.1,p.2⟫) by fun_prop) hg

theorem origin (hd : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (𝓕 (toC f)) ∧ (∫ ξ, 𝓕 (toC f) ξ) = (f 0 : ℂ) := by
  have hm : HasCompactSupport (toC f) := hc.comp_left (g:=Complex.ofRealCLM) (by simp)
  have hs : ContDiff ℝ ∞ (toC f) := Complex.ofRealCLM.contDiff.comp hd
  let g := hm.toSchwartzMap hs
  change Integrable (𝓕 ⇑g) ∧ (∫ ξ, 𝓕 ⇑g ξ) = g 0
  rw [← SchwartzMap.fourier_coe]
  refine ⟨SchwartzMap.integrable _,?_⟩
  have h : 𝓕⁻ (⇑(𝓕 g : SchwartzMap (Space n) ℂ)) 0 = g 0 := by
    rw [← SchwartzMap.fourierInv_coe]
    simp
  simpa [Real.fourierInv_eq] using h

#print axioms origin

end Inversion

end NonLocalLib.Application.C10
