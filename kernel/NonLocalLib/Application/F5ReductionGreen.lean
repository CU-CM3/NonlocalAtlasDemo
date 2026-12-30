module

public import NonLocalLib.Application.F5ReductionGreenTests
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, flux on truncated layers
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

variable {J : Test n}

def tilt (s t : ℝ) (z : X) := t^2 / (t^2+‖z‖^2) * bulk s t z

theorem order_balance (s : ℝ) (ht : 0 < t) (x y : X) :
    t^(1-s) * poissonAt s t (y-x) = t * bulk s t (x-y) := by
  rw [poisson_bulk,bulk_symm s t x y,← mul_assoc,← Real.rpow_add ht,sub_add_cancel,Real.rpow_one]

theorem weight_vertical (s : ℝ) (ht : 0 < t) (x y : X) :
    t^(1-s) * verticalK s x t y =
      s * bulk s t (x-y) - ((n:ℝ)+s)*tilt s t (x-y) := by
  rw [verticalK,← mul_assoc,order_balance s ht,rayFactor,inner_zero_right,sub_zero,
    norm_sub_rev y x,tilt]
  have hk : 0 < t^2+‖x-y‖^2 := by positivity
  field_simp

theorem weight_horizontal (s : ℝ) (ht : 0 < t) (x y z : X) :
    t^(1-s) * ⟪z,horizontalK s x t y⟫ =
      -(((n:ℝ)+s)*tilt s t (x-y)) * ⟪z,t⁻¹ • (x-y)⟫ := by
  rw [horizontalK,real_inner_smul_right,real_inner_smul_right,norm_sub_rev y x,
    show ⟪z,y-x⟫ = -⟪z,x-y⟫ by rw [← inner_neg_right,neg_sub],tilt]
  have h := order_balance s ht x y
  have hk : 0 < t^2+‖x-y‖^2 := by positivity
  field_simp
  linear_combination -(((n:ℝ)+s) * ⟪z,x-y⟫) * h

theorem tilt_ray (s : ℝ) (ht : 0 < t) (v : X) :
    t^n * tilt s t (t • v) = t^(-s) * lever s v := by
  have h := poisson_scale ht v s
  rw [poisson_bulk] at h
  rw [tilt,norm_smul_of_nonneg ht.le,mul_pow,
    show t^2 + t^2*‖v‖^2 = t^2*(1+‖v‖^2) by ring,lever,Real.rpow_neg ht.le]
  field_simp at h ⊢
  linear_combination h

#print axioms order_balance
#print axioms weight_vertical
#print axioms weight_horizontal
#print axioms tilt_ray

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

variable {J : Test n}

theorem Test.work_rest (J : Test n) (s : ℝ) (ht : 0 < t) (x y : X) :
    s * J.plumbD s y t x - J.work s y t x =
      ((n:ℝ)+s)*tilt s t (x-y) *
        (⟪J.dx x t,t⁻¹ • (x-y)⟫ + J.dt x t - s/t * J.val x t) := by
  rw [work,mul_add,weight_horizontal s ht,mul_left_comm (t^(1-s)) (J.dt x t),
    weight_vertical s ht,plumbD]
  have e : s/t * tilt s t (x-y) = s*t/(t^2+‖x-y‖^2) * bulk s t (x-y) := by
    rw [tilt]
    field_simp
  linear_combination ((n:ℝ)+s)*J.val x t * e

theorem Test.flow_rest (J : Test n) (s : ℝ) (ht : 0 < t) (x y : X) :
    s * J.plumb s y t x - J.flow s y t x =
      ((n:ℝ)+s)*tilt s t (x-y) * J.val x t := by
  rw [flow,weight_vertical s ht,plumb]
  ring

theorem Test.flow_ray (J : Test n) (s : ℝ) (ht : 0 < t) (y v : X) :
    t^n * (s * J.plumb s y t (y+t • v) - J.flow s y t (y+t • v)) =
      ((n:ℝ)+s) * J.slant s y t v := by
  rw [J.flow_rest s ht,add_sub_cancel_left,← mul_assoc,mul_left_comm (t^n),
    tilt_ray s ht,slant,mul_assoc]

theorem Test.work_ray (J : Test n) (s : ℝ) (ht : 0 < t) (y v : X) :
    t^n * (s * J.plumbD s y t (y+t • v) - J.work s y t (y+t • v)) =
      ((n:ℝ)+s) * J.slantD s y t v := by
  rw [J.work_rest s ht,add_sub_cancel_left,inv_smul_smul₀ ht.ne',← mul_assoc,
    mul_left_comm (t^n),tilt_ray s ht,slantD,mul_assoc]

#print axioms Test.work_rest
#print axioms Test.flow_rest
#print axioms Test.flow_ray
#print axioms Test.work_ray

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

variable {J : Test n}

theorem transfer_flux {F G H : X → ℝ} (ht : 0 < t) (y : X)
    (hf : Integrable F vol) (hg : Integrable G vol)
    (hr : ∀ v, t^n * (s * F (y+t • v) - G (y+t • v)) = ((n:ℝ)+s) * H v) :
    (∫ x, G x) = s * (∫ x, F x) - ((n:ℝ)+s) * ∫ v, H v := by
  let U := fun x => s*F x-G x
  have h₁ := Measure.integral_comp_smul vol (fun x => U (y+x)) t
  rw [show Module.finrank ℝ X = n by simp [Space],abs_of_pos (by positivity),
    smul_eq_mul,integral_add_left_eq_self] at h₁
  have h₂ : (∫ x, U x) = ((n:ℝ)+s) * ∫ v, H v := by
    rw [← integral_const_mul]
    calc
      _ = t^n * (∫ v, U (y+t • v)) := by
        rw [h₁,mul_inv_cancel_left₀ (by positivity)]
      _ = _ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ hr)
  unfold U at h₂
  rw [integral_sub (hf.const_mul s) hg,integral_const_mul] at h₂
  linarith

theorem Test.d_source [NeZero n] (J : Test n) (hs : 0 < s) (y : X) (ht : 0 < t) :
    HasDerivAt (fun a => ∫ x, J.flow s y a x) (∫ x, J.work s y t x) t := by
  have h₁ := J.plumb_d hs y ht
  have h₂ := J.slant_d hs y ht
  rw [transfer_flux ht y h₁.1 (J.flow_int hs y ht).2 (J.work_ray s ht y)]
  apply HasDerivAt.congr_of_eventuallyEq ((h₁.2.const_mul s).sub (h₂.2.const_mul ((n:ℝ)+s)))
  exact (lt_mem_nhds ht).mono fun u hu => transfer_flux hu y (J.plumb_int hs y hu)
    (J.flow_int hs y hu).1 (J.flow_ray s hu y)

#print axioms transfer_flux
#print axioms Test.d_source

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

variable {J : Test n}

def nearMass (s a : ℝ) (B : Set X) (p : X × X) :=
  B.indicator (fun x => bulk s a (x-p.1)) p.2

theorem nearMass_int [NeZero n] (hs : 0 < s) (ha : 0 < a) (hb : MeasurableSet B)
    (hfin : vol E < ∞ ∨ vol B < ∞) :
    Integrable (nearMass s a B) (((vol).restrict E).prod vol) := by
  have h : Measurable (fun p : X × X => bulk s a (p.2-p.1)) := by
    unfold bulk
    fun_prop
  have heq : nearMass s a B = (Prod.snd ⁻¹' B).indicator
      (fun p : X × X => bulk s a (p.2-p.1)) := by
    ext p
    simp [nearMass,indicator]
  rw [heq]
  rcases hfin with he|hf
  · apply Integrable.indicator _ (hb.preimage measurable_snd)
    have : IsFiniteMeasure ((vol).restrict E) := ⟨by simpa using he⟩
    rw [integrable_prod_iff h.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun y => bulk_int hs ha y,?_⟩
    have e (y : X) : (∫ x, ‖bulk s a (x-y)‖) = ∫ x : X, ‖bulk s a x‖ :=
      integral_sub_right_eq_self (fun x => ‖bulk s a x‖) y
    simp_rw [e]
    exact integrable_const _
  have : IsFiniteMeasure ((vol).restrict B) := ⟨by simpa using hf⟩
  have hi : Integrable (fun p : X × X => bulk s a (p.2-p.1))
      ((vol).prod ((vol).restrict B)) := by
    rw [integrable_prod_iff' h.aestronglyMeasurable]
    constructor
    · apply ae_of_all
      intro x
      exact (bulk_int hs ha x).congr (ae_of_all _ fun y => bulk_symm _ _ _ _)
    have e (x : X) : (∫ y, ‖bulk s a (x-y)‖) = ∫ y : X, ‖bulk s a y‖ :=
      integral_sub_left_eq_self (fun y => ‖bulk s a y‖) vol x
    simp_rw [e]
    exact integrable_const _
  apply Integrable.mono_measure _ (Measure.prod_mono (Measure.restrict_le_self) le_rfl)
  rw [integrable_indicator_iff (hb.preimage measurable_snd),IntegrableOn,
    show (Prod.snd ⁻¹' B : Set (X × X)) = univ ×ˢ B by ext; simp,
    ← Measure.prod_restrict,Measure.restrict_univ]
  exact hi

#print axioms nearMass_int

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

variable {J : Test n}

theorem Test.localIn.bounds (hc : J.localIn B) (hs : 0 < s) (ha : 0 < a) (hu : a ≤ t)
    (h : J.atHeight t M) (y x : X) :
    ‖J.flow s y t x‖ ≤ (M*costK n s) * nearMass s a B (y,x) ∧
    ‖J.work s y t x‖ ≤ (2*M*costK n s) * nearMass s a B (y,x) := by
  by_cases hx : x ∈ B
  · simpa only [nearMass,indicator_of_mem hx] using flow_bounds hs ha hu h y x
  obtain ⟨hz,hd,ht⟩ := hc x hx t (ha.trans_le hu)
  simp [work,flow,nearMass,hx,hz,hd,ht]

theorem Test.localIn.pair_int [NeZero n] (hc : J.localIn B)
    (hs : 0 < s) (ht : 0 < t) (hb : MeasurableSet B) (hf : vol E < ∞ ∨ vol B < ∞) :
    Integrable (fun p : X × X => J.flow s p.1 t p.2) (((vol).restrict E).prod vol) ∧
    Integrable (fun p : X × X => J.work s p.1 t p.2) (((vol).restrict E).prod vol) := by
  obtain ⟨M,_,h⟩ := J.fixed ht
  have hi := nearMass_int hs ht hb hf
  have hm := J.flux_meas s ht
  exact ⟨(hi.const_mul (M*costK n s)).mono' hm.1.aestronglyMeasurable
    (ae_of_all _ fun p => (hc.bounds hs ht le_rfl h p.1 p.2).1),
    (hi.const_mul (2*M*costK n s)).mono' hm.2.aestronglyMeasurable
    (ae_of_all _ fun p => (hc.bounds hs ht le_rfl h p.1 p.2).2)⟩

theorem Test.localIn.work_le [NeZero n] (hc : J.localIn B) (hs : 0 < s)
    (ha : 0 < a) (hu : a ≤ t) (h : J.atHeight t M) (hb : MeasurableSet B) (y : X) :
    ‖∫ x, J.work s y t x‖ ≤ (2*M*costK n s) * ∫ x, nearMass s a B (y,x) := by
  have h₁ : Integrable (fun x => nearMass s a B (y,x)) vol :=
    (bulk_int hs ha y).indicator hb
  rw [← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono (J.flow_int hs y (ha.trans_le hu)).2.norm (h₁.const_mul _)
      (fun x => (hc.bounds hs ha hu h y x).2))

#print axioms Test.localIn.bounds
#print axioms Test.localIn.pair_int
#print axioms Test.localIn.work_le

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

variable {J : Test n}

theorem Test.integrate_flow (J : Test n) (E : Set X) (s t : ℝ) (x : X) :
    (∫ y in E, J.flow s y t x) = t^(1-s) * gradT s E x t * J.val x t := by
  rw [gradT,← integral_const_mul,← integral_mul_const]
  rfl

theorem Test.integrate_work [NeZero n] (J : Test n) (E : Set X) (hs : 0 < s)
    (ht : 0 < t) (x : X) : (∫ y in E, J.work s y t x) = J.dot s E x t := by
  have h := (horizontal_int hs ht x).restrict (s:=E)
  have h' := (vertical_int hs ht x).restrict (s:=E)
  rw [dot,gradX,gradT,← integral_inner h,← integral_const_mul,
    ← integral_add (h.const_inner _) (h'.const_mul _),← integral_const_mul]
  rfl

theorem Test.localIn.total_work [NeZero n] (hc : J.localIn B)
    (hs : 0 < s) (ht : 0 < t) (hb : MeasurableSet B) (hf : vol E < ∞ ∨ vol B < ∞) :
    Integrable (fun x => J.dot s E x t) vol := by
  apply (hc.pair_int hs ht hb hf).2.integral_prod_right.congr
  exact ae_of_all _ (J.integrate_work E hs ht)

theorem Test.localIn.flux_eq [NeZero n] (hc : J.localIn B)
    (hs : 0 < s) (ht : 0 < t) (hb : MeasurableSet B) (hf : vol E < ∞ ∨ vol B < ∞) :
    J.flux s E t = ∫ y in E, ∫ x, J.flow s y t x := by
  have h := (hc.pair_int hs ht hb hf).1
  rw [integral_integral_swap (f:=fun y x => J.flow s y t x) h]
  exact (integral_congr_ae (ae_of_all _ fun x => J.integrate_flow E s t x)).symm

#print axioms Test.integrate_flow
#print axioms Test.integrate_work
#print axioms Test.localIn.total_work
#print axioms Test.localIn.flux_eq

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

variable {J : Test n}

/-- Differentiation of the boundary flux at a positive height gives
the weighted interior work. The source may have infinite measure when
the test is localized, and the test may be global for a finite source. -/
theorem Test.localIn.green [NeZero n] (hc : J.localIn B) (hs : 0 < s) (ht : 0 < t)
    (hb : MeasurableSet B) (hf : vol E < ∞ ∨ vol B < ∞) :
    HasDerivAt (J.flux s E) (∫ x, J.dot s E x t) t := by
  have ha := half_pos ht
  have hj : Icc (t/2) (2*t) ∈ 𝓝 t := Icc_mem_nhds (half_lt_self ht) (by linarith)
  obtain ⟨M,_,h⟩ := J.slab _ ha _ (show 0 < 2*t by positivity)
  have hi := hc.pair_int hs ht hb hf
  have hval : J.flux s E =ᶠ[𝓝 t] fun a => ∫ y in E, ∫ x, J.flow s y a x :=
    (lt_mem_nhds ht).mono fun a h' => hc.flux_eq hs h' hb hf
  have hd : (∫ x, J.dot s E x t) = ∫ y in E, ∫ x, J.work s y t x := by
    rw [integral_integral_swap (f:=fun y x => J.work s y t x) hi.2]
    exact (integral_congr_ae (ae_of_all _ fun x => J.integrate_work E hs ht x)).symm
  rw [hd]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hval
  let F (a : ℝ) (y : X) := ∫ x, J.flow s y a x
  let F' (a : ℝ) (y : X) := ∫ x, J.work s y a x
  have hm : ∀ᶠ a in 𝓝 t, AEStronglyMeasurable (F a) ((vol).restrict E) :=
    (lt_mem_nhds ht).mono fun a h' => (hc.pair_int hs h' hb hf).1.integral_prod_left.aestronglyMeasurable
  have hu := (nearMass_int hs ha hb hf).integral_prod_left.const_mul (2*M*costK n s)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=F')
    hj hm hi.1.integral_prod_left hi.2.integral_prod_left.aestronglyMeasurable
    (ae_of_all _ fun y z hz => hc.work_le hs ha hz.1 (fun x => h x z hz) hb y)
    hu (ae_of_all _ fun y z hz => J.d_source hs y (ha.trans_le hz.1))).2

#print axioms Test.localIn.green

end NonLocalLib.Application.F5.Reduction
