module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10EmbeddingsBV
public import NonLocalLib.Application.C10RoundTwoStrict
public import NonLocalLib.Application.C10Isoperimetric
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

open Derivative NonLocalLib.Kernel.Increment

variable {f : Space n → ℝ}

/-- The potential of the smooth datum is an ordinary primitive of the
fractional gradient. No ordinary integrability of this primitive at
infinity is needed. -/
def primitive (s : ℝ) (f : Space n → ℝ) (x : Space n) :=
  factor n s * ∫ z, riesz s z * f (x+z)

theorem primitiveMeas (s : ℝ) (hd : ContDiff ℝ ∞ f) : Measurable (primitive s f) := by
  have hm : Measurable (fun p : Space n × Space n => riesz s p.2 * f (p.1+p.2)) := by
    have := hd.continuous
    unfold riesz
    fun_prop
  exact measurable_const.mul hm.stronglyMeasurable.integral_prod_right'.measurable

theorem primitiveDerivative [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hd : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x v : Space n) (t : ℝ) :
    HasDerivAt (fun r : ℝ => primitive s f (x + r • v))
      ⟪v,grad s f (x+t • v)⟫ t := by
  let F := fun (r : ℝ) z => riesz s z * f (x + r • v + z)
  let H := fun (r : ℝ) z => riesz s z * ordinary f v (x + r • v + z)
  obtain ⟨hd',hc'⟩ := ordinarySmooth hd hc v
  obtain ⟨M,hM⟩ := hc'.exists_bound_of_continuous hd'.continuous
  obtain ⟨B,hB⟩ := IsCompact.isBounded hc' |>.subset_ball 0
  let K := ball (0:Space n) (B+‖x‖+(‖t‖+1)*‖v‖)
  have hk : Integrable (charField K) :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
  have hb : ∀ᵐ z, ∀ r ∈ ball t 1, ‖H r z‖ ≤ smallPart s n z * M + charField K z * M := by
    filter_upwards with z
    intro r hr
    rw [show H r z = _ from rfl,norm_mul,Real.norm_of_nonneg (rieszPos _ _)]
    have hp : 0 ≤ smallPart s n z := indicator_nonneg (fun _ _ => rieszPos _ _) _
    have hp' : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    by_cases hz : z ∈ K
    · rw [show charField K z = 1 from indicator_of_mem hz _,← add_mul]
      exact mul_le_mul (smallBound hs z) (hM _) (norm_nonneg _) (by positivity)
    have hz' : x + r • v + z ∉ tsupport (ordinary f v) := by
      intro h
      have h₁ := mem_ball_zero_iff.mp (hB h)
      have h₂ : ‖r‖ ≤ ‖t‖ + 1 := by
        rw [mem_ball,dist_eq_norm] at hr
        linarith [norm_sub_norm_le r t]
      have h₃ := norm_sub_le (x+r • v+z) (x+r • v)
      rw [add_sub_cancel_left] at h₃
      have h₄ := norm_add_le x (r • v)
      rw [norm_smul] at h₄
      apply hz
      apply mem_ball_zero_iff.mpr
      linarith [mul_le_mul_of_nonneg_right h₂ (norm_nonneg v)]
    rw [image_eq_zero_of_notMem_tsupport hz',norm_zero,mul_zero,
      show charField K z = 0 from indicator_of_notMem hz _]
    positivity
  have hdiff : ∀ᵐ z, ∀ r ∈ ball t 1, HasDerivAt (fun u => F u z) (H r z) r := by
    filter_upwards with z
    intro r _
    have hl : HasDerivAt (fun u : ℝ => x + u • v + z) v r := by
      simpa using (((hasDerivAt_id' r).smul_const v).const_add x).add_const z
    exact (((hd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hl).const_mul (riesz s z))
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=H)
    (ball_mem_nhds t one_pos) (Eventually.of_forall fun r =>
      (rieszSlice hs hs' hd.continuous hc (x+r • v)).1)
    (rieszSlice hs hs' hd.continuous hc (x+t • v))
    (rieszSlice hs hs' hd'.continuous hc' (x+t • v)).1 hb
    (((smallInt hs').mul_const M).add (hk.mul_const M)) hdiff).2
  rw [potentialSmooth hs hs' hd hc]
  exact h.const_mul _

theorem pathPrimitive [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hd : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x v : Space n) :
    primitive s f (x+v) - primitive s f x =
      ∫ r in Ioc (0:ℝ) 1, ⟪v,grad s f (x+r • v)⟫ := by
  have hh : Continuous (fun r : ℝ => ⟪v,grad s f (x+r • v)⟫) := by
    have := smoothContinuous hs hs' hd hc
    fun_prop
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => primitiveDerivative hs hs' hd hc x v r) (hh.intervalIntegrable _ _)]
  simp

#print axioms pathPrimitive

theorem primitiveTail [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hd : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    volume {x | ε ≤ ‖primitive s f x‖} ≠ ⊤ := by
  let a := (n:ℝ)+s-1
  have ha : 0 < a := denomPos hs
  let M := ‖factor n s‖ * (∫ z, ‖f z‖)
  have hm : 0 ≤ M := mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
  let R := (M/ε+1)^(a⁻¹)
  have hp : 0 < R := by unfold R; positivity
  have hr : M * R^(-a) < ε := by
    rw [Real.rpow_neg hp.le,← div_eq_mul_inv,div_lt_iff₀ (by positivity),
      show R^a = M/ε+1 from Real.rpow_inv_rpow (by positivity) ha.ne',mul_add]
    field_simp
    linarith
  obtain ⟨B,hB⟩ := IsCompact.isBounded hc |>.subset_ball 0
  apply ne_of_lt
  apply lt_of_le_of_lt _ (measure_ball_lt_top (μ:=volume) (x:=(0:Space n)) (r:=B+R))
  apply measure_mono
  intro x hx
  by_contra h
  have h' : B+R ≤ ‖x‖ := not_lt.mp fun h' => h (mem_ball_zero_iff.mpr h')
  have hi : Integrable f := hd.continuous.integrable_of_hasCompactSupport hc
  have hb : ‖∫ z, riesz s z * f (x+z)‖ ≤ R^(-a) * (∫ z, ‖f z‖) := by
    rw [← integral_add_left_eq_self (fun z => ‖f z‖) x,← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono
      (rieszSlice hs hs' hd.continuous hc x).norm ((hi.comp_add_left x).norm.const_mul _) ?_)
    intro z
    dsimp only
    by_cases hz : x+z ∈ tsupport f
    · have hl := mem_ball_zero_iff.mp (hB hz)
      have ht := norm_sub_le (x+z) z
      rw [add_sub_cancel_right] at ht
      rw [norm_mul,Real.norm_of_nonneg (rieszPos _ _),riesz,show 1-(n:ℝ)-s = -a by unfold a; ring]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hp (by linarith) (by linarith)) (norm_nonneg _)
    simp [image_eq_zero_of_notMem_tsupport hz]
  apply (not_lt.mpr (show ε ≤ ‖primitive s f x‖ from hx))
  rw [primitive,norm_mul]
  exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_lt
    ((show ‖factor n s‖ * (R^(-a)*(∫ z, ‖f z‖)) = M * R^(-a) by unfold M; ring).trans_lt hr)

def cost (u : Space n → ℝ) (z : Space n) := ∫ x, ‖diff u z x‖

theorem primitiveTranslation [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hd : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (v : Space n) :
    Integrable (diff (primitive s f) v) ∧
    cost (primitive s f) v ≤ ‖v‖ * ∫ x, ‖grad s f x‖ := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let F := fun (x : Space n) (r : ℝ) => ⟪v,grad s f (x+r • v)⟫
  have hg := (smoothGradient hs hs' hd hc).2.2.2.1
  have hG := smoothContinuous hs hs' hd hc
  have hm : Continuous (Function.uncurry F) := by unfold F Function.uncurry; fun_prop
  let H := fun (p : Space n × ℝ) => ‖v‖ * ‖grad s f (p.1+p.2 • v)‖
  let _ : IsFiniteMeasure μ := by unfold μ; infer_instance
  have hx : Continuous H := by unfold H; fun_prop
  have he (r) : (∫ x, ‖H (x,r)‖) = ‖v‖ * ∫ x, ‖grad s f x‖ := by
    simp only [H,Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),integral_const_mul]
    rw [integral_add_right_eq_self (fun x => ‖grad s f x‖) (r • v)]
  have hhi : Integrable H (volume.prod μ) := by
    rw [integrable_prod_iff' hx.aestronglyMeasurable]
    exact ⟨ae_of_all _ (fun r => (hg.norm.comp_add_right (r • v)).const_mul _),
      (integrable_const _).congr (ae_of_all _ fun r => (he r).symm)⟩
  have hl (x r) : ‖F x r‖ ≤ H (x,r) := norm_inner_le_norm _ _
  have hi : Integrable (Function.uncurry F) (volume.prod μ) :=
    hhi.mono' hm.aestronglyMeasurable (ae_of_all _ fun p => hl _ _)
  have h (x) : diff (primitive s f) v x = ∫ r, F x r ∂μ := pathPrimitive hs hs' hd hc x v
  have hi' : Integrable (diff (primitive s f) v) :=
    hi.integral_prod_left.congr (ae_of_all _ fun x => (h x).symm)
  refine ⟨hi',?_⟩
  have hh : cost (primitive s f) v ≤ ∫ p, ‖H p‖ ∂volume.prod μ := by
    rw [integral_prod _ hhi.norm]
    apply integral_mono_ae hi'.norm hhi.norm.integral_prod_left
    filter_upwards [hi.prod_right_ae,hhi.prod_right_ae] with x hx hy
    rw [h]
    refine (norm_integral_le_integral_norm _).trans (integral_mono hx.norm hy.norm ?_)
    intro r
    exact (hl _ _).trans (le_abs_self _)
  rw [integral_prod_symm _ hhi.norm] at hh
  simp only [he] at hh
  simpa [μ] using hh

#print axioms primitiveTail
#print axioms primitiveTranslation

theorem timeSlice {t : ℝ} (ht : 0 < t) (s : ℝ) (g : Space n → Space n)
    (x z : Space n) :
    weight (1-s) z * ⟪z,g (x+t • z)⟫ =
      t^((n:ℝ)-s) * ⟪recoveryKernel s (t • z),g (x+t • z)⟫ := by
  rw [recoveryKernel,real_inner_smul_left,real_inner_smul_left,norm_smul,
    Real.norm_of_nonneg ht.le,Real.mul_rpow ht.le (norm_nonneg _),weight,
    show Module.finrank ℝ (Space n) = n by simp [Space],
    show -(n:ℝ)-(1-s) = -(n:ℝ)-1+s by ring]
  have he : t^((n:ℝ)-s)*t^(-(n:ℝ)-1+s)*t = 1 := by
    rw [← Real.rpow_add ht,← Real.rpow_add_one ht.ne',show (n:ℝ)-s+(-(n:ℝ)-1+s)+1=0 by ring,
      Real.rpow_zero]
  linear_combination -‖z‖^(-(n:ℝ)-1+s)*⟪z,g (x+t • z)⟫ * he

theorem scaleTime (t s : ℝ) (ht : 0 < t) (H : Space n → ℝ) :
    (∫ z, t^((n:ℝ)-s) * H (t • z)) = t^(-s) * ∫ z, H z := by
  rw [integral_const_mul,volume.integral_comp_smul_of_nonneg _ _ (hR:=ht.le),
    show Module.finrank ℝ (Space n) = n by simp [Space],smul_eq_mul,← mul_assoc,← Real.rpow_natCast,
    ← Real.rpow_neg ht.le,← Real.rpow_add ht,show (n:ℝ)-s + -(n:ℝ) = -s by ring]

theorem primitiveBound [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hd : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : Space n) :
    ‖f x‖ ≤ normalization n (-s) * (1-s) *
      ∫ z, jump (1-s) (primitive s f) (x,z) ∧
    Integrable (fun z => jump (1-s) (primitive s f) (x,z)) := by
  obtain ⟨_,_,_,hg,_,hb⟩ := smoothGradient hs hs' hd hc
  let H := fun z => ⟪recoveryKernel s z,grad s f (x+z)⟫
  have hH : Integrable H := recoveryIntegrable hs hs' hg hb x
  let F := fun (z : Space n) (r : ℝ) => weight (1-s) z * ⟪z,grad s f (x+r • z)⟫
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  have hm : Measurable (Function.uncurry F) := by
    have := smoothContinuous hs hs' hd hc
    unfold Function.uncurry F weight
    fun_prop
  have hs₁ : -1 < -s := by linarith
  have h₁ : Integrable (fun r : ℝ => r^(-s)) μ :=
    (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=1) hs₁).1
  have hi : Integrable (Function.uncurry F) (volume.prod μ) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      apply (((integrable_comp_smul_iff volume H hr.1.ne').mpr hH).const_mul
        (r^((n:ℝ)-s))).congr
      exact ae_of_all _ fun z => (timeSlice hr.1 s _ _ z).symm
    apply (h₁.mul_const (∫ z, ‖H z‖)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    change _ = ∫ z, ‖F z r‖
    have he (z) : ‖F z r‖ = r^((n:ℝ)-s) * ‖H (r • z)‖ := by
      unfold F H
      rw [timeSlice hr.1,norm_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _)]
    simp only [he]
    exact (scaleTime _ _ hr.1 (fun z => ‖H z‖)).symm
  have he (z) : (∫ r, F z r ∂μ) = rad (1-s) (primitive s f) x z := by
    unfold F μ rad
    rw [integral_const_mul,← pathPrimitive hs hs' hd hc,mul_comm]
  have hrad : Integrable (rad (1-s) (primitive s f) x) :=
    hi.integral_prod_left.congr (ae_of_all _ he)
  have he' (z) : ‖rad (1-s) (primitive s f) x z‖ = jump (1-s) (primitive s f) (x,z) := by
    rw [rad,norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (by unfold weight; positivity)]
    rfl
  refine ⟨?_,hrad.norm.congr (ae_of_all _ he')⟩
  have hh : (∫ z, rad (1-s) (primitive s f) x z) = (1-s)⁻¹ * ∫ z, H z := by
    simp only [← he]
    rw [integral_integral_swap hi]
    have ht : (1-s)⁻¹ = ∫ r : ℝ, r^(-s) ∂μ := by
      unfold μ
      rw [← intervalIntegral.integral_of_le zero_le_one,integral_rpow (Or.inl hs₁),
        Real.one_rpow,Real.zero_rpow (by linarith : -s+1 ≠ 0),sub_zero,one_div,sub_eq_neg_add]
    rw [ht,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    simp only [F,timeSlice hr.1]
    exact scaleTime _ _ hr.1 H
  have h₀ : 0 < 1-s := by linarith
  have hn := normPos n (by linarith : -1 < -s) (by linarith : -s < 1)
  have h := norm_integral_le_integral_norm (μ:=volume) (rad (1-s) (primitive s f) x)
  rw [hh,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr h₀.le)] at h
  simp only [he'] at h
  rw [inversion hs hs' hd hc,norm_mul,norm_neg,Real.norm_of_nonneg hn.le,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ h₀).mp h) hn.le

#print axioms primitiveBound

end Inversion

end NonLocalLib.Application.C10
