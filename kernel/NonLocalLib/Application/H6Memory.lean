module

public import NonLocalLib.Application.H6Laplace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

@[expose] public section
noncomputable section

/-!
# H6 · the memory term with a Lévy tail

Use positive-time convolution. Exponential integrability gives both the
Laplace product and absolute convergence on finite intervals. No density
of the subordinator law or of its Lévy measure is assumed.
-/

namespace NonLocalLib.Application.H6Memory
open MeasureTheory Real Set Filter Topology NonLocalLib.Application.H6Laplace
open scoped Interval ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u v : ℝ → E} {a t : ℝ} {w : ℝ → ℝ}

def conv (w : ℝ → ℝ) (u : ℝ → E) (t : ℝ) := ∫ r in (0:ℝ)..t, w r • u (t-r)
def prim (v : ℝ → E) (t : ℝ) := ∫ r in (0:ℝ)..t, v r

omit [CompleteSpace E] in
theorem conv_one (v : ℝ → E) : conv (fun _ => 1) v = prim v := by
  ext t
  unfold conv prim
  simp only [one_smul]
  rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]

omit [CompleteSpace E] in
theorem product_eq (a : ℝ) (w : ℝ → ℝ) (u : ℝ → E) (t : ℝ) :
    weighted a (conv w u) t =
      ∫ r in (0:ℝ)..t, (ContinuousLinearMap.lsmul ℝ ℝ) (weighted a w r) (weighted a u (t-r)) := by
  rw [weighted,conv,← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro r _
  change exp (-a*t) • (w r • u (t-r)) =
    (exp (-a*r)*w r) • exp (-a*(t-r)) • u (t-r)
  rw [smul_smul,smul_smul,mul_right_comm, ← exp_add,
    show -a*r + -a*(t-r) = -a*t by ring]

omit [CompleteSpace E] in
theorem good_conv (hw : Good w) (hu : Good u) : Good (conv w u) := by
  intro a ha
  rw [← integrable_indicator_iff measurableSet_Ioi]
  have eq : weighted a (conv w u) = fun t => ∫ r in (0:ℝ)..t,
      (ContinuousLinearMap.lsmul ℝ ℝ) (weighted a w r) (weighted a u (t-r)) :=
    funext (product_eq a w u)
  rw [eq]
  exact integrable_posConvolution (hw a ha) (hu a ha) (ContinuousLinearMap.lsmul ℝ ℝ)

theorem lap_conv (hw : Good w) (hu : Good u) (ha : 0 < a) :
    lap a (conv w u) = lap a w • lap a u := by
  unfold lap
  simp_rw [product_eq]
  exact integral_posConvolution (hw a ha) (hu a ha) (ContinuousLinearMap.lsmul ℝ ℝ)

theorem lap_const (ha : 0 < a) (x : E) : lap a (fun _ => x) = (1/a) • x := by
  unfold lap weighted
  rw [integral_smul_const,integral_exp_mul_Ioi (neg_neg_of_pos ha)]
  simp [one_div]

omit [CompleteSpace E] in
theorem good_prim (hu : Good u) : Good (prim u) := by
  rw [← conv_one]
  exact good_conv (curve_const _).good hu

theorem lap_prim (hu : Good u) (ha : 0 < a) :
    lap a (prim u) = (1/a) • lap a u := by
  rw [← conv_one, lap_conv (curve_const _).good hu ha,lap_const ha]
  simp

theorem prim_deriv (hc : Continuous v) (t : ℝ) : HasDerivAt (prim v) (v t) t :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem prim_cont (hc : Continuous v) : Continuous (prim v) :=
  continuous_iff_continuousAt.mpr fun t => (prim_deriv hc t).continuousAt

omit [CompleteSpace E] in
theorem kernel_finite (hw : Good w) (t : ℝ) : IntegrableOn w (Ioc 0 t) := by
  have hi : IntegrableOn (weighted 1 w) (Ioc 0 t) :=
    (hw _ zero_lt_one).mono_set Ioc_subset_Ioi_self
  have he : w = fun r => exp r * weighted 1 w r := by
    ext r
    rw [weighted,smul_eq_mul,← mul_assoc,← exp_add,show r + -1*r = 0 by ring, exp_zero,one_mul]
  rw [he]
  exact hi.bdd_mul (continuous_exp.aestronglyMeasurable)
    (Eventually.mono (ae_restrict_mem measurableSet_Ioc) (fun r hr =>
      show ‖exp r‖ ≤ exp t by rw [Real.norm_of_nonneg (exp_pos _).le]; exact exp_le_exp.mpr hr.2))

omit [CompleteSpace E] in
theorem absolute (hw : Good w) (hu : Curve u) (t : ℝ) :
    IntegrableOn (fun r => w r • u (t-r)) (Ioc 0 t) := by
  obtain ⟨M,hM,hb⟩ := hu.bounded
  have hc : Continuous (fun r => u (t-r)) := hu.cont.comp (continuous_const.sub continuous_id)
  exact (kernel_finite hw t).smul_bdd M hc.aestronglyMeasurable
    (Eventually.of_forall fun _ => hb _)

omit [CompleteSpace E] in
theorem window (hw : ∀ t, t ≤ 0 → w t = 0) (hu : ∀ t, t ≤ 0 → u t = 0)
    {T : ℝ} (ht : t ≤ T) :
    conv w u t = ∫ r in Ioc 0 T, w r • u (t-r) := by
  unfold conv
  rcases le_total 0 t with h|h
  · rw [intervalIntegral.integral_of_le h,← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    by_cases hr : r ∈ Ioc 0 t
    · rw [indicator_of_mem hr,indicator_of_mem (show r ∈ Ioc 0 T from ⟨hr.1,hr.2.trans ht⟩)]
    rw [indicator_of_notMem hr]
    by_cases hr' : r ∈ Ioc 0 T
    · rw [indicator_of_mem hr',hu _ (sub_nonpos.mpr
        (le_of_not_gt fun h => hr ⟨hr'.1,h.le⟩)),smul_zero]
    rw [indicator_of_notMem hr']
  rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le h]
  have h₁ : (∫ r in Ioc t 0, w r • u (t-r)) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [hw _ hr.2,zero_smul]
    rfl
  rw [h₁,neg_zero,eq_comm]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [hu _ (sub_nonpos.mpr (h.trans hr.1.le)),smul_zero]
  rfl

omit [CompleteSpace E] in
theorem conv_cont (hw : Good w) (hw₀ : ∀ t, t ≤ 0 → w t = 0)
    (hc : Curve u) (hu : ∀ t, t ≤ 0 → u t = 0) : Continuous (conv w u) := by
  obtain ⟨M,hM,hb⟩ := hc.bounded
  apply continuous_iff_continuousAt.mpr
  intro x
  let T := x+1
  have ht : x < T := lt_add_one _
  have hi := kernel_finite hw T
  have H : Tendsto (fun t => ∫ r in Ioc 0 T, w r • u (t-r)) (𝓝 x)
      (𝓝 (∫ r in Ioc 0 T, w r • u (x-r))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun r => ‖w r‖ * M)
      (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ?_)
      (hi.norm.mul_const M) (Eventually.of_forall fun r => ?_)
    · exact hi.aestronglyMeasurable.smul (hc.cont.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
    · filter_upwards with r
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
    exact (hc.cont.continuousAt.tendsto.comp
      (tendsto_id.sub_const r)).const_smul _
  rw [ContinuousAt,window hw₀ hu ht.le]
  exact H.congr' ((eventually_lt_nhds ht).mono fun _ h => (window hw₀ hu h.le).symm)

theorem lap_primitive_iff (hu : Good u) (hv : Good v) (hc : Continuous u)
    (hd : Continuous v) (hz : u 0 = 0) :
    (∀ t > 0, HasDerivAt u (v t) t) ↔
      ∀ a > 0, lap a u = (1/a) • lap a v := by
  constructor
  · intro h a ha
    rw [← lap_prim hv ha,lap,lap]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have H := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (le_of_lt ht)
      hc.continuousOn (fun r hr => (h r hr.1).hasDerivWithinAt) (hd.intervalIntegrable _ _)
    rw [hz,sub_zero] at H
    rw [weighted,weighted,prim,H]
  intro h t ht
  have he : u =ᶠ[𝓝 t] prim v := (lt_mem_nhds ht).mono fun _ hr =>
    unique hu (good_prim hv) hc (prim_cont hd) (fun a ha => by rw [h _ ha,lap_prim hv ha]) hr
  exact (prim_deriv hd t).congr_of_eventuallyEq he

end NonLocalLib.Application.H6Memory
