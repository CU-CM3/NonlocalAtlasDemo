module

public import NonLocalLib.Application.H3ProjectionStrict
public import NonLocalLib.Kernel.MixtureOrbit
import Mathlib.Tactic.Positivity

/-!
# H3 · Decay on a scaling orbit forces an inverse moment

Use the full complex transform and its finite-interval integral. A
stretched exponential envelope anywhere beyond a finite cutoff suffices.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Projection

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Application.H3Fifth
open Kinetic Orbit ProbabilityTheory
open MixtureOrbit Real

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A : Ω → ℝ → E} {U : W → ℝ → ℝ} {β t : ℝ}

variable {Y : W → ℝ} {z : ℂ}

theorem orbit_forces {p b : ℝ} (hm : Measurable Y) (hy : ∀ᵐ w ∂Q, 0 < Y w)
    (hz : 0 < z.re) (hp : 0 < p) (hb : 0 < b)
    (h : ∀ᶠ r : ℝ in atTop, ‖mix Q Y z r‖ ≤ exp (-b*r^p)) :
    Integrable (fun w => (Y w)⁻¹) Q := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℝ)).and h)
  have hRp := (hR R le_rfl).1
  have hc : 1 ≤ exp (b*R^p) := Real.one_le_exp_iff.mpr (by positivity)
  have hi : Integrable (fun r : ℝ => exp (-b*r^p)) positive := by
    simpa only [IntegrableOn,positive,Real.rpow_zero,one_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1:ℝ) < 0) hp hb
  have hd : Measurable (fun a : ℝ × W => MixtureOrbit.mode z (Y a.2) a.1) := by
    unfold MixtureOrbit.mode
    fun_prop
  apply inverse_integrable hm hy hz
  apply (hi.const_mul (exp (b*R^p))).mono' (hd.stronglyMeasurable.integral_prod_right' (ν := Q)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr' : 0 < r := hr
  by_cases hge : R ≤ r
  · exact (hR r hge).2.trans (le_mul_of_one_le_left (exp_pos _).le hc)
  have hu : ‖mix Q Y z r‖ ≤ 1 := by
    have := norm_integral_le_of_norm_le (integrable_const (μ := Q) (1:ℝ))
      (f := fun w => MixtureOrbit.mode z (Y w) r) (hy.mono fun _ e => bound hz e hr'.le)
    simpa [mix] using this
  refine hu.trans ?_
  rw [← exp_add,Real.one_le_exp_iff,neg_mul,← sub_eq_add_neg,sub_nonneg]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr'.le (le_of_not_ge hge) hp.le) hb.le

variable [FiniteDimensional ℝ E] [Nontrivial (Freq E)]
    {ψ φ : Freq E → ℂ}

omit [MeasurableSpace E] [BorelSpace E] in
theorem orbit_fast (hy : Measurable Y) (hpY : ∀ᵐ w ∂Q, 0 < Y w)
    (hm : ∀ v, φ v = mix Q Y (ψ v) 1)
    (h : Scales (fun v => (ψ v).re))
    (hs : ∀ r : ℝ, 0 < r → ∃ T : Freq E ≃L[ℝ] Freq E, ∀ v, ψ (T v) = (r:ℂ)*ψ v)
    (ho : OperatorForm φ) : Integrable (fun w => (Y w)⁻¹) Q := by
  obtain ⟨G,hG,hf⟩ := ho
  obtain ⟨b,p,R,hb,hp,hh⟩ := hG.fast hf
  obtain ⟨_,_,C,a,_,_,hc,ha,hc'⟩ := h.growth
  obtain ⟨v,hv⟩ := exists_ne (0:Freq E)
  have hz : 0 < (ψ v).re := h.positive v hv
  have h₁ (r : ℝ) : ∃ u : Freq E, 0 < r → ψ u = (r:ℂ)*ψ v := by
    by_cases hr : 0 < r
    · obtain ⟨T,hT⟩ := hs r hr
      exact ⟨T v,fun _ => hT _⟩
    exact ⟨0,fun h' => (hr h').elim⟩
  choose k hk using h₁
  refine orbit_forces hy hpY hz (div_pos hp ha)
    (mul_pos hb (Real.rpow_pos_of_pos (div_pos hz hc) (p/a))) ?_
  filter_upwards [eventually_gt_atTop 0,ray_escapes h hz hk 1,
    ray_escapes h hz hk R] with r hr hl hR
  have he : φ (k r) = mix Q Y (ψ v) r := by
    rw [hm,hk _ hr]
    apply integral_congr_ae
    filter_upwards with w
    rw [MixtureOrbit.mode,MixtureOrbit.mode,Complex.ofReal_one]
    congr 1
    ring
  rw [← he]
  apply (hh _ hR).trans
  have hu := (hc' _ hl).2
  rw [hk r hr,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hu
  rw [Real.exp_le_exp,neg_mul,neg_mul,mul_assoc,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (power_lower hz ha hp hr (norm_nonneg _) hu hc) hb.le

#print axioms orbit_fast

end NonLocalLib.Application.H3.Projection
