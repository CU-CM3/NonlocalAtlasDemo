module

public import NonLocalLib.Kernel.MixturePrimitive
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integrability of a complex mixture forces an inverse moment

Integrate the complex orbit over finite windows. Positivity of its
rotated primitive allows Fatou's lemma, without a density or a sign
assumption on the original Fourier transform.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.MixtureOrbit

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {z : ℂ} {b y r : ℝ}

def mix (P : Measure Ω) (Y : Ω → ℝ) (z : ℂ) (r : ℝ) :=
  ∫ ω, mode z (Y ω) r ∂P

theorem rectangle (hy : Measurable Y) (hp : ∀ᵐ ω ∂P, 0 < Y ω) (hz : 0 < z.re)
    (hb : 0 ≤ b) :
    Integrable (fun ω => primitive z b (Y ω)) P ∧
    (∫ ω, primitive z b (Y ω) ∂P) =
      (z * ∫ r in Ioc (0:ℝ) b, mix P Y z r).re := by
  let D := Ioc (0:ℝ) b
  let F (ω : Ω) (r : ℝ) := z * mode z (Y ω) r
  have hi : Integrable (Function.uncurry F) (P.prod (volume.restrict D)) := by
    apply (integrable_const ‖z‖).mono'
    · have hm : Measurable (Function.uncurry F) := by
        unfold Function.uncurry F mode
        fun_prop
      exact hm.aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp,Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (show MeasurableSet D from measurableSet_Ioc))] with a ha hd
    change ‖z * mode z (Y a.1) a.2‖ ≤ ‖z‖
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (bound hz ha hd.1.le)
  have he : (fun ω => primitive z b (Y ω)) =ᵐ[P]
      (fun ω => (∫ r in D, F ω r).re) := hp.mono (fun _ h => (formula hz h hb).symm)
  have ha : Integrable (fun ω => ∫ r in D, F ω r) P := hi.integral_prod_left
  refine ⟨ha.re.congr he.symm,?_⟩
  rw [integral_congr_ae he]
  refine (integral_re ha).trans ?_
  change (∫ ω, (∫ r in D, F ω r) ∂P).re = _
  rw [integral_integral_swap hi,← integral_const_mul]
  apply congrArg Complex.re
  apply integral_congr_ae
  filter_upwards with r
  exact integral_const_mul z _

theorem inverse_integrable (hy : Measurable Y) (hp : ∀ᵐ ω ∂P, 0 < Y ω)
    (hz : 0 < z.re) (hi : Integrable (mix P Y z) (volume.restrict (Ioi 0))) :
    Integrable (fun ω => (Y ω)⁻¹) P := by
  let F (n : ℕ) (ω : Ω) := ENNReal.ofReal (primitive z n (Y ω))
  have hm (n) : Measurable (F n) := by unfold F primitive mode; fun_prop
  refine ⟨hy.inv.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (hp.mono fun ω h => (inv_pos.mpr h).le)).mpr ?_⟩
  let C := ‖z‖ * ∫ r in Ioi (0:ℝ), ‖mix P Y z r‖
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C))
  refine le_trans ?_ (le_trans (lintegral_liminf_le (μ := P) (u := atTop) hm)
    ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans (limsup_le_of_le (by isBoundedDefault) ?_)))
  · apply lintegral_mono_ae
    filter_upwards [hp] with ω hω
    exact (ENNReal.tendsto_ofReal (limit hz hω)).liminf_eq.ge
  refine Eventually.of_forall fun n => ?_
  obtain ⟨h₁,h₂⟩ := rectangle hy hp hz (Nat.cast_nonneg n)
  have h₃ : 0 ≤ᵐ[P] (fun ω => primitive z n (Y ω)) :=
    hp.mono fun _ h => nonneg hz h (Nat.cast_nonneg n)
  unfold F
  rw [← ofReal_integral_eq_lintegral_ofReal h₁ h₃,h₂]
  apply ENNReal.ofReal_le_ofReal
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_integral_le_integral_norm _).trans
  exact setIntegral_mono_set hi.norm (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ h => h.1)

#print axioms inverse_integrable

end NonLocalLib.Kernel.MixtureOrbit
