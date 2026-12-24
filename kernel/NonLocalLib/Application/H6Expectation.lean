module

public import NonLocalLib.Application.H6Generator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

/-!
# H6 · stochastic averaging along an inverse clock

Strict increase implies continuity of the inverse even at clock jumps.
The average remains in the generator graph. Its Laplace transform
comes from the exponentially weighted image measure, without a density
for the law at a fixed time.
-/

namespace NonLocalLib.Application.H6Expectation
open MeasureTheory NonLocalLib.Kernel.InverseClock Real Set Filter Topology
open NonLocalLib.Application.H6Slope NonLocalLib.Application.H6Discount NonLocalLib.Application.H6Laplace NonLocalLib.Application.H6Generator
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U S : Ω → ℝ → ℝ}
    {φ : ℝ → ℝ} {a t : ℝ}

theorem continuous_inverse {A : ℝ → ℝ} (h : Path A) : Continuous (inverse A) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_order.mpr
  constructor
  · intro b hb
    rcases lt_or_ge b 0 with h₀|h₀
    · exact Eventually.of_forall fun t => h₀.trans_le (h.inverse_nonneg _)
    have hh : A b < x := lt_of_not_ge fun he => hb.not_ge ((h.inverse_le_iff h₀).mpr he)
    exact (lt_mem_nhds hh).mono fun _ ht => lt_of_not_ge fun he =>
      (not_le.mpr ht) ((h.inverse_le_iff h₀).mp he)
  intro b hb
  obtain ⟨r,hx,hr⟩ := exists_between hb
  have hn := h.inverse_nonneg x
  have ht : x < A r := ((h.inverse_le_iff hn).mp le_rfl).trans_lt
    (h.rising hn (hn.trans hx.le) hx)
  exact (gt_mem_nhds ht).mono fun _ h' => ((h.inverse_le_iff (hn.trans hx.le)).mpr
    (le_of_lt h')).trans_lt hr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ → E →L[ℝ] E} {x y : E} {v : ℝ → E}

def mix (P : Measure Ω) (U : Ω → ℝ → ℝ) (v : ℝ → E) (t : ℝ) :=
  ∫ ω, v (inverse (U ω) t) ∂P

omit [CompleteSpace E] in
theorem same (he : S =ᵐ[P] U) (v : ℝ → E) : mix P S v = mix P U v := by
  ext t
  refine integral_congr_ae ?_
  filter_upwards [he] with ω h
  rw [h]

variable [IsProbabilityMeasure P]
variable (h : Clock P U φ)
include h

omit [CompleteSpace E] [NormedSpace ℝ E] [IsProbabilityMeasure P] in
theorem slice_meas (hv : Continuous v) (t : ℝ) :
    AEStronglyMeasurable (fun ω => v (inverse (U ω) t)) P := by
  have hm : Measurable (fun ω => inverse (U ω) t) :=
    h.read_meas.comp (measurable_id.prodMk measurable_const)
  exact (hv.stronglyMeasurable.comp_measurable hm).aestronglyMeasurable

omit [CompleteSpace E] [NormedSpace ℝ E] in
theorem slice_int (hv : Curve v) (t : ℝ) :
    Integrable (fun ω => v (inverse (U ω) t)) P := by
  obtain ⟨M,_,hb⟩ := hv.bounded
  exact (integrable_const M).mono' (slice_meas h hv.cont t)
    (Eventually.of_forall fun _ => hb _)

omit [CompleteSpace E] in
theorem curve (hv : Curve v) : Curve (mix P U v) := by
  obtain ⟨M,hM,hb⟩ := hv.bounded
  refine ⟨?_,M,hM,fun t => ?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro x
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M)
      (Eventually.of_forall fun t => slice_meas h hv.cont t)
      (Eventually.of_forall fun t => Eventually.of_forall fun _ => hb _)
      (integrable_const M) (Eventually.of_forall fun ω => ?_)
    exact (hv.cont.comp (continuous_inverse (h.paths ω))).continuousAt
  simpa [mix] using (norm_integral_le_of_norm_le_const
    (μ := P) (f := fun ω => v (inverse (U ω) t)) (Eventually.of_forall fun ω => hb _))

theorem start (v : ℝ → E) (ht : t ≤ 0) : mix P U v t = v 0 := by
  have he (ω : Ω) : inverse (U ω) t = 0 :=
    le_antisymm (((h.paths ω).inverse_le_iff le_rfl).mpr (ht.trans_eq (h.paths ω).start.symm))
      ((h.paths ω).inverse_nonneg _)
  simp [mix,he]

theorem lift (hT : Action T) (hg : graph T x y) (t : ℝ) :
    graph T (mix P U (orbit T x) t) (mix P U (orbit T y) t) :=
  hT.average (slice_int h (hT.curve x) t) (slice_int h (hT.curve y) t)
    (Eventually.of_forall fun ω => hT.commutes hg ((h.paths ω).inverse_nonneg t))

omit [CompleteSpace E] in
theorem joint_int (hv : Curve v) (ha : 0 < a) :
    Integrable (fun p : Ω × ℝ => exp (-a*p.2) • v (read U p)) (P.prod time) := by
  obtain ⟨M,_,hb⟩ := hv.bounded
  have hj := hv.cont.stronglyMeasurable.comp_measurable h.read_meas
  have hi : Integrable (fun p : Ω × ℝ => exp (-a*p.2)) (P.prod time) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).comp_snd P
  exact hi.smul_bdd M hj.aestronglyMeasurable (Eventually.of_forall fun _ => hb _)

omit [CompleteSpace E] in
theorem image_integral (hv : Curve v) (ha : 0 < a) :
    lap a (mix P U v) = (φ a / a) • lap (φ a) v := by
  have H := integral_map (μ := source P a) h.read_meas.aemeasurable
    hv.cont.aestronglyMeasurable
  rw [image h ha,source,target,
    integral_withDensity_eq_integral_toReal_smul (tilt_meas φ a) (Eventually.of_forall
      fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (md_snd a)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at H
  have he (b r : ℝ) : (discount b r).toReal = exp (-b*r) :=
    ENNReal.toReal_ofReal (exp_pos _).le
  have ht (r : ℝ) : (tilted φ a r).toReal = (φ a/a) * exp (-φ a*r) := by
    rw [tilted,ENNReal.toReal_mul,ENNReal.toReal_ofReal (div_pos (h.pos ha) ha).le,he]
  simp_rw [ht,he] at H
  rw [integral_prod_symm _ (joint_int h hv ha)] at H
  simp_rw [integral_smul,mul_smul,integral_smul] at H
  exact H.symm

#print axioms image_integral

end NonLocalLib.Application.H6Expectation
