module

public import NonLocalLib.Application.E6ContinueAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Mollifying bounded compactly supported finite-energy tests

Convolution with a normalized smooth bump does not increase the
uniform bound or the jump energy. Lebesgue differentiation gives a.e.
convergence, sufficient for the spatial test identity.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Density

open E6TimePairing E6Conservation E12Energy Module Metric
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {σ c K B : ℝ} {f w : E → ℝ}
    {G H : Energy (jumps μ σ c)}

theorem jensen {X : Type*} [MeasurableSpace X] {ν : Measure X} {b g : X → ℝ}
    (hb : Integrable b ν) (hn : ∀ x, 0 ≤ b x) (he : (∫ x, b x ∂ν) = 1)
    (hg : Measurable g) (hk : ∀ x, |g x| ≤ K) :
    (∫ x, b x*g x ∂ν)^2 ≤ ∫ x, b x*(g x)^2 ∂ν := by
  have hi : Integrable (fun x => b x*g x) ν :=
    hb.mul_bdd hg.aestronglyMeasurable
      (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hk x))
  have hj : Integrable (fun x => b x*(g x)^2) ν :=
    hb.mul_bdd (hg.pow_const _).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hk x) 2)
  let A := ∫ x, b x*g x ∂ν
  have h : (∫ x, 2*A*(b x*g x) ∂ν) ≤ ∫ x, b x*(g x)^2 + b x*A^2 ∂ν := by
    apply integral_mono (hi.const_mul _) (hj.add (hb.mul_const _))
    intro x
    simp only [Pi.add_apply]
    linarith only [mul_nonneg (hn x) (sq_nonneg (g x-A))]
  rw [integral_add hj (hb.mul_const _),integral_mul_const,integral_const_mul,he] at h
  unfold A at h
  linarith only [h]

def smooth (μ : Measure E) (β : ContDiffBump (0:E)) (w : E → ℝ) :=
  convolution (β.normed μ) w (ContinuousLinearMap.lsmul ℝ ℝ) μ

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem smooth_eq (β : ContDiffBump (0:E)) (x : E) :
    smooth μ β w x = ∫ y, β.normed μ y * w (x-y) ∂μ := rfl

theorem smooth_meas (β : ContDiffBump (0:E)) (hw : Measurable w)
    (hb : ∀ x, |w x| ≤ B) (x : E) :
    Integrable (fun y => β.normed μ y * w (x-y)) μ ∧ |smooth μ β w x| ≤ B := by
  have hi : Integrable (fun y => β.normed μ y * w (x-y)) μ :=
    β.integrable_normed.mul_bdd (hw.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun y => (Real.norm_eq_abs _).trans_le (hb (x-y)))
  refine ⟨hi,?_⟩
  rw [smooth_eq,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply le_trans (integral_mono hi.norm (β.integrable_normed.mul_const B) ?_)
  · rw [integral_mul_const,β.integral_normed,one_mul]
  intro y
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (β.nonneg_normed _)]
  exact mul_le_mul_of_nonneg_left (hb (x-y)) (β.nonneg_normed _)

theorem smooth_sq (β : ContDiffBump (0:E)) (hw : Measurable w)
    (hb : ∀ x, |w x| ≤ B) (z : E × E) :
    (inc (smooth μ β w) z)^2 ≤ avg μ β w z := by
  rw [inc,smooth_eq,smooth_eq,← integral_sub (smooth_meas β hw hb _).1 (smooth_meas β hw hb _).1]
  simp_rw [← mul_sub]
  let g := fun y => w (z.1-y)-w (z.2-y)
  have hm : Measurable g := by unfold g; fun_prop
  have hK (y : E) : |g y| ≤ B+B :=
    (abs_sub _ _).trans (add_le_add (hb _) (hb _))
  exact jensen β.integrable_normed β.nonneg_normed β.integral_normed hm hK

theorem smooth_lift (β : ContDiffBump (0:E)) (hw : Lift (jumps μ σ c) w G)
    (hb : ∀ x, |w x| ≤ B) (hi : Integrable w μ) :
    ContDiff ℝ ∞ (smooth μ β w) ∧
      ∃ P, Lift (jumps μ σ c) (smooth μ β w) P ∧ ‖P‖^2 ≤ ‖G‖^2 := by
  have hd : ContDiff ℝ ∞ (smooth μ β w) :=
    β.hasCompactSupport_normed.contDiff_convolution_left _ β.contDiff_normed hi.locallyIntegrable
  have hm : Measurable (inc (smooth μ β w)) :=
    (hd.continuous.measurable.comp measurable_fst).sub (hd.continuous.measurable.comp measurable_snd)
  obtain ⟨ha,he⟩ := average β hw
  have hs := smooth_sq (μ := μ) β hw.meas hb
  have hj : Integrable (fun z => inc (smooth μ β w) z ^ 2) (jumps μ σ c) :=
    ha.mono' (hm.pow_const _).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hs z)
  have hp := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hj
  have hl : Lift (jumps μ σ c) (smooth μ β w) (hp.toLp _) :=
    ⟨hd.continuous.measurable,hp.coeFn_toLp⟩
  exact ⟨hd,_,hl,(square hl).2.symm.trans_le ((integral_mono hj ha hs).trans_eq he)⟩

theorem compact (h : SmoothIdentity μ (jumps μ σ c) f H)
    (hf : Integrable f μ) (hw : Lift (jumps μ σ c) w G)
    (hb : ∀ x, |w x| ≤ B) (hk : HasCompactSupport w) :
    E5Tests.dual μ f w = ⟪H,G⟫ := by
  have hi : Integrable w μ := by
    have h' : IntegrableOn w (tsupport w) μ := (integrableOn_const hk.measure_lt_top.ne (C := B)).mono'
      hw.meas.aestronglyMeasurable (Eventually.of_forall fun x =>
        (Real.norm_eq_abs _).trans_le (hb x))
    apply (h'.integrable_indicator (isClosed_tsupport _).measurableSet).congr
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ tsupport w
    · rw [indicator_of_mem hx]
    rw [indicator_of_notMem hx,image_eq_zero_of_notMem_tsupport hx]
  let β := fun n => (⟨E6Dissipation.ε n,2*E6Dissipation.ε n,E6Dissipation.ε_pos n,
    by linarith only [E6Dissipation.ε_pos n]⟩ : ContDiffBump (0:E))
  have ht : Tendsto (fun n => (β n).rOut) atTop (𝓝 0) := by
    simpa only [mul_zero] using (E6Dissipation.ε_lim.const_mul 2)
  have hl := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    ht (K := 2) (Eventually.of_forall fun _ => le_rfl) hi.locallyIntegrable
  choose P hp he using fun n => (smooth_lift (β n) hw hb hi).2
  apply pass (withDensity_absolutelyContinuous _ _) hf hw hp
    (fun n x => (smooth_meas (μ := μ) (β n) hw.meas hb x).2) he hl
  intro n
  exact h _ (smooth_lift (β n) hw hb hi).1 ((β n).hasCompactSupport_normed.convolution _ hk)
    _ (hp n)

#print axioms compact

end Density

end NonLocalLib.Application.E6Continue
