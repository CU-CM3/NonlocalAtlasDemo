module

public import NonLocalLib.Application.E7GatePressure
public import NonLocalLib.Application.E7TailPath
public import NonLocalLib.Application.E7TailTime
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Integrating the discounted excess in time
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ l j R : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {W H : ℝ → E → ℝ} {Gw Zw Jw : ℝ → E → E} {S : Set E}

def surface (L A η C : ℝ) (e : E) (t : ℝ) (x : E) :=
  wall L (A+C*t) e x + growing C t η

def surplus (L A η C : ℝ) (e : E) (W : ℝ → E → ℝ) (t : ℝ) (x : E) :=
  exp (-3*C*t) * max (W t x - surface L A η C e t x) 0 ^ 3

def workRate (L A η C : ℝ) (e : E) (W H : ℝ → E → ℝ) (t : ℝ) (x : E) :=
  (3*exp (-3*C*t)) * (gapSq L (A+C*t) (growing C t η) e (W t) x *
    (H t x - C*billAt L (A+C*t) e (W t) x))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem surface_ac (L A η C : ℝ) (e x : E) :
    AbsolutelyContinuousOnInterval (fun t => surface L A η C e t x) 0 T := by
  have hl : AbsolutelyContinuousOnInterval (fun t => level (A+C*t) e x) 0 T := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    unfold level; fun_prop
  have hp : AbsolutelyContinuousOnInterval (fun t => ramp (level (A+C*t) e x)) 0 T :=
    (LipschitzWith.id.max_const 0).comp_absolutelyContinuousOnInterval hl
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => L) 0 T := by
    apply ContDiffOn.absolutelyContinuousOnInterval; fun_prop
  have hg : AbsolutelyContinuousOnInterval (fun t => growing C t η) 0 T := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    unfold growing; fun_prop
  convert (hc.mul (hp.mul hp)).add hg using 1
  funext t
  simp only [surface,wall,quad,sq,Pi.add_apply,Pi.mul_apply]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem surface_rate (L A η C : ℝ) (e x : E) (t : ℝ) :
    HasDerivAt (fun s => surface L A η C e s x)
      (C*(rise L (A+C*t) e x + growing C t η)) t := by
  have h : HasDerivAt (fun s => level (A+C*s) e x) C t := by
    unfold level
    simpa using ((((hasDerivAt_id' t).const_mul C).const_add A).add_const ⟪e,x⟫)
  have hp := ((square_over _).comp t h).const_mul L
  have hg := (((hasDerivAt_id' t).const_mul C).exp.mul_const η)
  convert hp.add hg using 1
  · rfl
  unfold rise speed ramp growing
  ring

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem surplus_ac (hw : AbsolutelyContinuousOnInterval (fun t => W t x) 0 T)
    (L A η C : ℝ) (e : E) :
    AbsolutelyContinuousOnInterval (fun t => surplus L A η C e W t x) 0 T := by
  have he : AbsolutelyContinuousOnInterval (fun t => exp (-3*C*t)) 0 T := by
    apply ContDiffOn.absolutelyContinuousOnInterval; fun_prop
  have hv : AbsolutelyContinuousOnInterval (fun t => max (W t x - surface L A η C e t x) 0) 0 T :=
    (LipschitzWith.id.max_const 0).comp_absolutelyContinuousOnInterval
      (hw.sub (surface_ac L A η C e x))
  convert he.mul ((hv.mul hv).mul hv) using 1
  funext t; simp only [surplus,pow_succ,pow_zero,one_mul,Pi.mul_apply]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem surplus_nn (L A η C : ℝ) (e : E) (U : ℝ → E → ℝ) (t : ℝ) (x : E) :
    0 ≤ surplus L A η C e U t x :=
  mul_nonneg (exp_pos _).le (pow_nonneg (le_max_right _ _) _)

#print axioms surface_ac
#print axioms surface_rate
#print axioms surplus_ac
#print axioms surplus_nn

end NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy

namespace NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ l j R : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {W H : ℝ → E → ℝ} {Gw Zw Jw : ℝ → E → E} {S : Set E}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem surplus_rate (hw : HasDerivAt (fun t => W t x) (H t x) t)
    (L A η C : ℝ) (e : E) :
    HasDerivAt (fun t => surplus L A η C e W t x) (workRate L A η C e W H t x) t := by
  have hz := surface_rate L A η C e x t
  have ht := (((hasDerivAt_id' t).const_mul (-3*C)).exp).mul
    ((cube_over _).comp t (hw.sub hz))
  convert ht using 1
  · funext t; simp only [surplus,Pi.mul_apply,Function.comp_apply,Pi.sub_apply]
  simp only [Function.comp_apply,Pi.sub_apply]
  unfold workRate gapSq gap excess
  change (3*exp (-3*C*t))*(max (W t x-surface L A η C e t x) 0 ^ 2 *
    (H t x-C*billAt L (A+C*t) e (W t) x)) = _
  rcases le_total (W t x - surface L A η C e t x) 0 with hh|hh
  · simp only [max_eq_right hh]; ring
  · simp only [max_eq_left hh]
    unfold surface wall billAt load rise
    ring

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem surplus_change (ht : 0 ≤ T)
    (hw : AbsolutelyContinuousOnInterval (fun t => W t x) 0 T)
    (hd : ∀ᵐ t ∂volume.restrict (Ioc 0 T), HasDerivAt (fun s => W s x) (H t x) t)
    (L A η C : ℝ) (e : E) :
    (∫ t in Ioc (0:ℝ) T, workRate L A η C e W H t x) =
      surplus L A η C e W T x - surplus L A η C e W 0 x := by
  have hf := (surplus_ac hw L A η C e).integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le ht] at hf
  refine Eq.trans (integral_congr_ae ?_) hf
  exact hd.mono fun t h => (surplus_rate h L A η C e).deriv.symm

omit [Nontrivial E] in
theorem rate_bound (hu : Slice L M (W t)) (hp : |H t x| ≤ d)
    (hL : 0 < L) (hη : 0 < η) (hc : 0 < C) (ht : 0 ≤ t) (A : ℝ) (e : E) :
    ‖workRate L A η C e W H t x‖ ≤ (3*L*(d+C*(3*L)))* W t x := by
  have hw := hu.bounds x
  have he := (growing_pos hη C t).le
  have hv : gap L (A+C*t) (growing C t η) e (W t) x ∈ Icc 0 (W t x) :=
    excess_mem hw.1 (quad_nonneg hL.le _) he
  have hp' := (abs_nonneg _).trans hp
  have hw' := hw.1
  by_cases h : gap L (A+C*t) (growing C t η) e (W t) x = 0
  · rw [workRate,gapSq,h]
    simp only [zero_pow (by decide : 2 ≠ (0:ℕ)),zero_mul,mul_zero,norm_zero]
    positivity
  obtain ⟨_,hb,_,hb'⟩ := live_load hL hw he (rfl : gap L (A+C*t) (growing C t η) e (W t) x = _) h
  have hh : |H t x - C*billAt L (A+C*t) e (W t) x| ≤ d + C*(3*L) := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos hc,abs_of_nonneg (show 0 ≤ billAt L (A+C*t) e (W t) x from hw.1.trans hb)]
    exact add_le_add hp (mul_le_mul_of_nonneg_left hb' hc.le)
  have hk : gapSq L (A+C*t) (growing C t η) e (W t) x ≤ L * W t x := by
    rw [gapSq,sq]
    exact mul_le_mul (hv.2.trans hw.2) hv.2 hv.1 hL.le
  rw [workRate,Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < 3*exp _ by positivity),
    abs_mul,abs_of_nonneg (show 0 ≤ gapSq _ _ _ _ _ _ from sq_nonneg _)]
  apply le_trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (discount hc ht) (show (0:ℝ) ≤ 3 by norm_num))
    (mul_le_mul hk hh (abs_nonneg _) (mul_nonneg hL.le hw.1))
    (mul_nonneg (sq_nonneg _) (abs_nonneg _)) (by norm_num))
  exact le_of_eq (by ring)

#print axioms surplus_rate
#print axioms surplus_change
#print axioms rate_bound

end NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy

namespace NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ l j R : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {W H : ℝ → E → ℝ} {Gw Zw Jw : ℝ → E → E} {S : Set E}

omit [Nontrivial E] in
theorem front_rate_int (h : WeakPath L M T W H)
    (hL : 0 < L) (A : ℝ) (hη : 0 < η) (hc : 0 < C) (e : E) :
    Integrable (Function.uncurry (workRate L A η C e W H)) (strip T E) := by
  let f := workRate L A η C e W H
  obtain ⟨d,hd,hD⟩ := h.bound
  have hm : Measurable (Function.uncurry f) := by
    have hw : Measurable (fun p : ℝ × E => W p.1 p.2) := h.meas
    have hh : Measurable (fun p : ℝ × E => H p.1 p.2) := h.deriv
    unfold Function.uncurry f workRate gapSq gap excess wall billAt load speed quad ramp level growing
    fun_prop
  have hf : ∀ᵐ t ∂during T, Integrable (f t) := by
    filter_upwards [hD,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht ht'
    have hu := h.slice t (Ioc_subset_Icc_self ht')
    apply (hu.int.const_mul (3*L*(d t+C*(3*L)))).mono'
      ((hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    exact Eventually.of_forall fun x => rate_bound hu (ht x) hL hη hc ht'.1.le A e
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨hf,?_⟩
  have hb : Integrable (fun t => (3*L*(d t+C*(3*L)))*M) (during T) :=
    ((hd.add (integrable_const (C*(3*L)))).const_mul (3*L)).mul_const M
  refine hb.mono' hm.norm.aestronglyMeasurable.integral_prod_right' ?_
  filter_upwards [hf,hD,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t hi ht ht'
  have hu := h.slice t (Ioc_subset_Icc_self ht')
  have hl := hu.nn.1
  have hn := (abs_nonneg _).trans (ht 0)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  apply (integral_mono hi.norm (hu.int.const_mul (3*L*(d t+C*(3*L))))
    (fun x => rate_bound hu (ht x) hL hη hc ht'.1.le A e)).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hu.mass (by positivity)

omit [Nontrivial E] in
theorem front_endpoint (h : WeakPath L M T W H) (ht : t ∈ Icc 0 T)
    (he : W t =ᵐ[volume] recovered W H t) (A η C : ℝ) (e : E) :
    ∀ᵐ x ∂volume, surplus L A η C e W t x - surplus L A η C e W 0 x =
      ∫ s in Ioc (0:ℝ) t, workRate L A η C e W H s x := by
  filter_upwards [he] with x hx
  have hg := (h.finite x).mono_measure (prefix_le ht.2)
  have ha := restore_ac ht.1 hg (fun s => W s x)
  have hw := surplus_change (W:=recovered W H) (H:=H) (x:=x) ht.1 ha.1 ha.2 L A η C e
  have h₀ : W 0 x = recovered W H 0 x := (restore_zero (fun s => W s x) (fun s => H s x)).symm
  have h₁ : surplus L A η C e W t x = surplus L A η C e (recovered W H) t x := by simp [surplus,hx]
  have h₂ : surplus L A η C e W 0 x = surplus L A η C e (recovered W H) 0 x := by simp [surplus,h₀]
  rw [h₁,h₂,← hw]
  apply integral_congr_ae
  filter_upwards [ae_mono (prefix_le ht.2) (h.by_point (ht.1.trans ht.2) x)] with s hs
  simp only [workRate,gapSq,gap,billAt,hs]

omit [Nontrivial E] in
theorem front_stock_int (h : WeakPath L M T W H) (ht : t ∈ Icc 0 T)
    (hL : 0 < L) (A : ℝ) (hη : 0 < η) (C : ℝ) (e : E) :
    Integrable (surplus L A η C e W t) := by
  have hw := h.slice t ht
  apply compact_test hw hL (growing_pos hη C t) (A+C*t) e
  · have hs := hw.cont
    unfold surplus surface wall quad ramp level; fun_prop
  · intro x hx
    change exp _ * (gap L (A+C*t) (growing C t η) e (W t) x) ^ 3 = 0
    rw [hx,zero_pow (by decide),mul_zero]

omit [Nontrivial E] in
theorem front_history (h : WeakPath L M T W H) (ht : t ∈ Icc 0 T)
    (he : W t =ᵐ[volume] recovered W H t)
    (hL : 0 < L) (A : ℝ) (hη : 0 < η) (hc : 0 < C) (e : E) :
    (∫ x, surplus L A η C e W t x) - (∫ x, surplus L A η C e W 0 x) =
      ∫ s in Ioc (0:ℝ) t, ∫ x, workRate L A η C e W H s x := by
  rw [← integral_sub (front_stock_int h ht hL A hη C e)
    (front_stock_int h ⟨le_rfl,ht.1.trans ht.2⟩ hL A hη C e),
    integral_integral_swap ((front_rate_int h hL A hη hc e).mono_measure (substrip ht.2))]
  exact integral_congr_ae (front_endpoint h ht he A η C e)

#print axioms front_rate_int
#print axioms front_endpoint
#print axioms front_stock_int
#print axioms front_history

end NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy

namespace NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ l j R : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {W H : ℝ → E → ℝ} {Gw Zw Jw : ℝ → E → E} {S : Set E}

omit [Nontrivial E] in
theorem front_control (h : WeakFlow s c k L M δ 0 T W H Gw Zw Jw)
    (hu : t ∈ Icc 0 T) (hd : 0 < δ) (hL : 0 < L) (A : ℝ)
    (hη : 0 < η) (he : ‖e‖ ≤ ρ) (hC : Budget E s c k L M ρ C)
    (heq : W t =ᵐ[volume] recovered W H t) :
    (∫ x, surplus L A η C e W t x) - (∫ x, surplus L A η C e W 0 x) ≤
      2*(3*(L/δ) * ∫ p, defect W Zw Jw p ∂strip t E) + δ*(24*L^2*ρ^2*M*t) := by
  have hw := ((front_rate_int h.path hL A hη hC.pos e).mono_measure
    (substrip hu.2)).integral_prod_left
  have hi := h.finite.mono_measure (substrip hu.2)
  let f := fun s => ∫ x, defect W Zw Jw (s,x)
  have hf : Integrable f (during t) := hi.integral_prod_left
  have hb := (hf.const_mul (6*(L/δ))).add
    (integrable_const (μ:=during t) (24*δ*L^2*ρ^2*M))
  rw [front_history h.path hu heq hL A hη hC.pos e,integral_prod _ hi]
  refine le_trans (integral_mono_ae hw hb ?_) ?_
  · filter_upwards [ae_mono (prefix_le hu.2) h.space,hi.prod_right_ae,
      ae_restrict_mem (μ:=volume) measurableSet_Ioc] with r hr ht' htime
    have hwork := tested_front hr hd ht' hL (growing_pos hη C r) (A+C*r) he hC
    let q := ∫ x, ‖error (W r) (Zw r) (Jw r) x‖^2
    have hq : 0 ≤ q := integral_nonneg fun _ => sq_nonneg _
    have hM := hr.slice.nn.2
    change (∫ x, workRate L A η C e W H r x) ≤ 6*(L/δ)*q+24*δ*L^2*ρ^2*M
    unfold workRate
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hwork (by positivity : 0 ≤ 3*exp _)).trans ?_
    have hpos : 0 ≤ 2*(L/δ)*q+8*δ*L^2*ρ^2*M := by positivity
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (discount hC.pos htime.1.le) (by norm_num : (0:ℝ) ≤ 3)) hpos).trans_eq
    ring
  simp only [Pi.add_apply]
  rw [integral_add (hf.const_mul _) (integrable_const _),integral_const_mul]
  unfold during f
  rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left hu.1,smul_eq_mul]
  exact le_of_eq (by ring)

#print axioms front_control

end NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
