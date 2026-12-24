module

public import NonLocalLib.Application.F7
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Kernel NonLocalLib.Kernel.Fractional Real FourierTransform
open scoped RealInnerProductSpace NNReal ENNReal

noncomputable section

namespace NonLocalLib.Application.F7

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Translation difference as an operator on the Hilbert space. -/
def translateDiff (z : E) (f : Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E) :=
  Lp.compMeasurePreserving (· + z) (measurePreserving_add_right volume z) f - f

theorem diffCoercion (z : E) (f : Lp ℂ 2 (volume : Measure E)) :
    ∀ᵐ x, translateDiff z f x = f (x+z) - f x := by
  unfold translateDiff
  filter_upwards [Lp.coeFn_sub (Lp.compMeasurePreserving (· + z) (measurePreserving_add_right volume z) f) f, Lp.coeFn_compMeasurePreserving f
    (measurePreserving_add_right volume z)] with x hx hy
  simpa only [Pi.sub_apply,hy,Function.comp_apply] using hx

theorem schwartzTranslate (z : E) (f : SchwartzMap E ℂ) :
    ∀ᵐ ξ, (𝓕 (translateDiff z (f.toLp 2 volume)) : Lp ℂ 2 (volume : Measure E)) ξ =
      (phase ((2*π) • ξ) (-z) - 1) * (𝓕 (f.toLp 2 volume) : Lp ℂ 2 (volume : Measure E)) ξ := by
  let g := f.compSubConstCLM ℂ (-z) - f
  have hfg : translateDiff z (f.toLp 2 volume) = g.toLp 2 volume := by
    apply Lp.ext
    have hf := f.coeFn_toLp (by norm_num : (2:ℝ≥0∞) ≠ 0) volume
    filter_upwards [diffCoercion z (f.toLp 2 volume),g.coeFn_toLp (by norm_num :
      (2:ℝ≥0∞) ≠ 0) volume,hf,(measurePreserving_add_right volume z).quasiMeasurePreserving.ae hf]
      with x h hx hx' hx''
    rw [h,hx,hx',hx'']
    change f (x+z) - f x = f (x - -z) - f x
    rw [sub_neg_eq_add]
  rw [hfg,SchwartzMap.toLp_fourier_eq,SchwartzMap.toLp_fourier_eq]
  filter_upwards [(𝓕 g).coeFn_toLp (by norm_num : (2:ℝ≥0∞) ≠ 0) volume,
    (𝓕 f).coeFn_toLp (by norm_num : (2:ℝ≥0∞) ≠ 0) volume] with ξ hg hf
  have hd : (g : E → ℂ) = Increment.diff f z := by
    funext x
    change f (x - -z) - f x = f (x+z) - f x
    rw [sub_neg_eq_add]
  rw [hg,hf,SchwartzMap.fourier_coe,SchwartzMap.fourier_coe,
    ← transform_cycles, ← transform_cycles,hd]
  exact transform_diff f.integrable z _

/-- Pass the translation formula to all of L² by a common subsequence. -/
theorem fourierTranslate (z : E) (f : Lp ℂ 2 (volume : Measure E)) :
    ∀ᵐ ξ, (𝓕 (translateDiff z f) : Lp ℂ 2 (volume : Measure E)) ξ = (phase ((2*π) • ξ) (-z) - 1) * (𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top f)
  have hseq (n : ℕ) : ∀ᵐ ξ, (𝓕 (translateDiff z (u n)) : Lp ℂ 2 (volume : Measure E)) ξ =
      (phase ((2*π) • ξ) (-z) - 1) * (𝓕 (u n) : Lp ℂ 2 (volume : Measure E)) ξ := by
    obtain ⟨v,hv⟩ := hu n
    rw [← hv,SchwartzMap.toLpCLM_apply]
    exact schwartzTranslate z v
  have hc : Continuous (fun v : Lp ℂ 2 (volume : Measure E) => 𝓕 v) :=
    (Lp.fourierTransformₗᵢ E ℂ).continuous
  have hd : Continuous (translateDiff (E:=E) z) :=
    (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_add_right volume z)).continuous.sub
      continuous_id
  obtain ⟨m,hm,h₁⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hc.continuousAt.tendsto.comp ht)).exists_seq_tendsto_ae
  obtain ⟨k,hk,h₂⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((hc.comp hd).continuousAt.tendsto.comp (ht.comp hm.tendsto_atTop))).exists_seq_tendsto_ae
  filter_upwards [h₁,h₂,ae_all_iff.mpr hseq] with ξ hξ hξ' hξ''
  refine tendsto_nhds_unique hξ' ?_
  apply (tendsto_const_nhds.mul (hξ.comp hk.tendsto_atTop)).congr'
  filter_upwards with j
  exact (hξ'' (m (k j))).symm

theorem differencePlancherel (f : Lp ℂ 2 (volume : Measure E)) :
    ∫ ξ, ‖(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖^2 = ∫ x, ‖f x‖^2 := by
  have h := Lp.inner_fourier_eq f f
  rw [L2.inner_def,L2.inner_def] at h
  apply Complex.ofRealLI.injective
  simpa [← LinearIsometry.integral_comp_comm,inner_self_eq_norm_sq_to_K] using h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem phaseGap (ξ z : E) :
    ‖phase ξ (-z) - 1‖ ^ 2 = 2 * Symbol.gap ⟪ξ,z⟫ := by
  have hc : starRingEnd ℂ (phase ξ (-z)) = phase ξ z := by
    simp [phase, ← Complex.exp_conj]
  apply Complex.ofReal_injective
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub,hc,map_one,
    mul_comm,phase_product]
  norm_cast


/-- Squared seminorm and weighted frequency energy, both allowed to be
infinite. Frequencies are in cycles, so angular frequency is 2πξ. -/
def physicalEnergy (s : ℝ) (f : Lp ℂ 2 (volume : Measure E)) :=
  ∫⁻ x, ∫⁻ y, ENNReal.ofReal (weight (2*s) (y-x) * ‖f y - f x‖^2)

def spectralEnergy (s : ℝ) (f : Lp ℂ 2 (volume : Measure E)) :=
  ∫⁻ ξ : E, ENNReal.ofReal (‖(2*π) • ξ‖^(2*s) * ‖(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖^2)

theorem spatialSlices (s : ℝ) (f : Lp ℂ 2 (volume : Measure E)) :
    physicalEnergy s f =
    ∫⁻ z, ∫⁻ x, ENNReal.ofReal (weight (2*s) z * ‖translateDiff z f x‖^2) := by
  have hf := (Lp.stronglyMeasurable f).measurable
  let g := fun (x z : E) => ENNReal.ofReal (weight (2*s) z * ‖f (x+z) - f x‖^2)
  have hg : Measurable (Function.uncurry g) := by
    unfold g Function.uncurry
    exact (((weight_measurable _).comp measurable_snd).mul
      (((hf.comp (measurable_fst.add measurable_snd)).sub
        (hf.comp measurable_fst)).norm.pow_const 2)).ennreal_ofReal
  have he : physicalEnergy s f = ∫⁻ x, ∫⁻ z, g x z := by
    unfold physicalEnergy
    apply lintegral_congr
    intro x
    rw [← lintegral_add_left_eq_self _ x]
    simp [g]
  rw [he,lintegral_lintegral_swap hg.aemeasurable]
  apply lintegral_congr
  intro z
  apply lintegral_congr_ae
  filter_upwards [diffCoercion z f] with x hx
  simp [g,hx]

theorem spectralSlices (s : ℝ) (f : Lp ℂ 2 (volume : Measure E)) (z : E) :
    (∫⁻ x, ENNReal.ofReal (weight (2*s) z * ‖translateDiff z f x‖^2)) =
    ∫⁻ ξ : E, ENNReal.ofReal (density s ((2*π) • ξ) z *
      (2 * ‖(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖^2)) := by
  have he (v : Lp ℂ 2 (volume : Measure E)) :
      (∫⁻ x, ENNReal.ofReal (weight (2*s) z * ‖v x‖^2)) =
      ENNReal.ofReal (weight (2*s) z * ∫ x, ‖v x‖^2) := by
    rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal
      (((Lp.memLp v).norm.integrable_sq).const_mul _)]
    filter_upwards with x
    exact mul_nonneg (weight_nonneg _ _) (sq_nonneg _)
  rw [he,← differencePlancherel,← he]
  apply lintegral_congr_ae
  filter_upwards [fourierTranslate z f] with ξ h
  rw [h,norm_mul,mul_pow,phaseGap,density]
  congr 1
  ring

variable [Nontrivial E] {s : ℝ} {e : E}

/-- Integrating the frequency slices computes the exact normalizing constant. -/
theorem energyIdentity (hs : 0 < s) (hs' : s < 1) (he : ‖e‖ = 1)
    (f : Lp ℂ 2 (volume : Measure E)) :
    physicalEnergy s f = ENNReal.ofReal (2 * symbol s e) * spectralEnergy s f := by
  rw [spatialSlices]
  simp_rw [spectralSlices]
  let u := (𝓕 f : Lp ℂ 2 (volume : Measure E))
  have hm := (Lp.stronglyMeasurable u).measurable
  let g := fun z (ξ : E) => ENNReal.ofReal
    (density s ((2*π) • ξ) z * (2 * ‖u ξ‖^2))
  have hg : Measurable (Function.uncurry g) := by
    unfold Function.uncurry g density Symbol.gap
    have hw := weight_measurable (E:=E) (2*s)
    fun_prop
  change (∫⁻ z, ∫⁻ ξ, g z ξ) = _
  rw [lintegral_lintegral_swap hg.aemeasurable,spectralEnergy,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro ξ
  have hn (z : E) : 0 ≤ density s ((2*π) • ξ) z :=
    mul_nonneg (weight_nonneg _ _) (Symbol.nonneg _)
  unfold g
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((density_integrable hs hs' ((2*π) • ξ)).mul_const (2 * ‖u ξ‖^2))
    (ae_of_all _ fun z => mul_nonneg (hn z) (by positivity)), integral_mul_const,
    ← ENNReal.ofReal_mul (mul_pos two_pos (symbol_unit_pos hs hs' he)).le]
  change ENNReal.ofReal (symbol s ((2*π) • ξ) * (2 * ‖u ξ‖^2)) =
    ENNReal.ofReal (2 * symbol s e * (‖(2*π) • ξ‖^(2*s) * ‖u ξ‖^2))
  rw [symbol_eq hs he ((2*π) • ξ)]
  congr 1
  ring

-- claim: F7-result-1@1
/-- Proposition 3.4, p. 16. For every L² class the physical and Fourier
energies agree up to the exact factor 2 C(n,s)⁻¹ and are finite together.
Use the unitary cycles convention, with angular frequency 2πξ. The
translation formula is extended from Schwartz functions by L² density
before using Plancherel and Tonelli. No finite-energy hypothesis is needed. -/
theorem fractionalSobolevEquivalence (hs : 0 < s) (hs' : s < 1) (he : ‖e‖ = 1)
    (f : Lp ℂ 2 (volume : Measure E)) :
    physicalEnergy s f = ENNReal.ofReal (2 * symbol s e) * spectralEnergy s f ∧
    (physicalEnergy s f < ∞ ↔ spectralEnergy s f < ∞) := by
  have hp := ENNReal.ofReal_pos.mpr (mul_pos two_pos (symbol_unit_pos hs hs' he))
  have hi := energyIdentity hs hs' he f
  refine ⟨hi, ?_⟩
  rw [hi]
  constructor
  · intro h
    by_contra! ht
    have heq := top_unique ht
    rw [heq,ENNReal.mul_top hp.ne'] at h
    exact lt_irrefl _ h
  · intro h
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h

#print axioms fractionalSobolevEquivalence

end NonLocalLib.Application.F7
