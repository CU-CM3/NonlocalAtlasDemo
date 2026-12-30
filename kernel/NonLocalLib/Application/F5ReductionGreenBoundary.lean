module

public import NonLocalLib.Application.F5ReductionGreenBoundaryTests
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, boundary traces and comparison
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

variable {J H : Test n}

theorem surface_int [NeZero n] (hs : 0 < s) (ht : 0 < t) (x : X) :
    Integrable (fun y => surface s t (x,y)) vol :=
  (vertical_int hs ht x).const_mul _

theorem surface_delta_int [NeZero n] (hs : 0 < s) (ht : 0 < t) (x : X) (he : MeasurableSet E) :
    Integrable (fun y => surface s t (x,y) * stepBit E (x,y)) vol := by
  have hi := surface_int hs ht x
  apply ((hi.indicator he).sub (hi.mul_const (bit E x))).congr
  refine ae_of_all _ fun y => ?_
  by_cases hy : y ∈ E <;> simp [stepBit,bit,indicator,hy,mul_sub]

theorem surface_delta [NeZero n] (hs : 0 < s) (ht : 0 < t) (x : X)
    (he : MeasurableSet E) :
    (∫ y, surface s t (x,y) * stepBit E (x,y)) = t^(1-s) * gradT s E x t := by
  have hi := surface_int hs ht x
  have h : (fun y => surface s t (x,y) * stepBit E (x,y)) =
      fun y => E.indicator (fun z => surface s t (x,z)) y - surface s t (x,y) * bit E x := by
    ext y
    by_cases hy : y ∈ E <;> simp [stepBit,bit,indicator,hy,mul_sub]
  rw [h,integral_sub (hi.indicator he) (hi.mul_const _),integral_indicator he,integral_mul_const]
  simp only [surface,integral_const_mul,gradT,vert_cancel hs ht,mul_zero,zero_mul,sub_zero]

theorem Test.localIn.integral_flow [NeZero n] (hc : J.localIn B) (hs : 0 < s)
    (ht : 0 < t) (hb : MeasurableSet B) (hf : vol E < ∞ ∨ vol B < ∞) :
    Integrable (fun x => t^(1-s)*gradT s E x t * J.val x t) vol := by
  apply (hc.pair_int hs ht hb hf).1.integral_prod_right.congr
  exact ae_of_all _ (J.integrate_flow E s t)

theorem Test.everywhere (J : Test n) : J.localIn univ := by
  intro x hx
  exact (hx (mem_univ _)).elim

#print axioms surface_int
#print axioms surface_delta_int
#print axioms surface_delta
#print axioms Test.localIn.integral_flow
#print axioms Test.everywhere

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

variable {J H : Test n}

def current (s : ℝ) (B E F : Set X) (J H : Test n) (t : ℝ) :=
  2 * J.flux s F t - (H.flux s (F ∩ B) t - H.flux s (E ∩ B) t)

theorem PairIn.smallE (h : PairIn s B E F) : vol (E ∩ B) < ∞ :=
  (measure_mono inter_subset_right).trans_lt h.bounded.measure_lt_top

theorem PairIn.smallF (h : PairIn s B E F) : vol (F ∩ B) < ∞ :=
  (measure_mono inter_subset_right).trans_lt h.bounded.measure_lt_top

theorem PairIn.bill_inner [NeZero n] (h : PairIn s B E F)
    (hs : 0 < s) (ht : 0 < t) (J H : Test n) (x : X) :
    (∫ y, bill s E F J H t (x,y)) =
      2 * (t^(1-s)*gradT s F x t * J.val x t) -
        (t^(1-s)*gradT s (F ∩ B) x t * H.val x t -
          t^(1-s)*gradT s (E ∩ B) x t * H.val x t) := by
  let u (D : Set X) (y : X) := surface s t (x,y) * stepBit D (x,y)
  have h₀ : (fun y => bill s E F J H t (x,y)) = fun y =>
      2 * (u F y * J.val x t) -
        (u (F ∩ B) y * H.val x t - u (E ∩ B) y * H.val x t) := by
    ext y
    dsimp only [bill,testsAt,u]
    rw [← h.steps (x,y)]
    ring
  have hi : ∀ D, MeasurableSet D → Integrable (u D) vol :=
    fun _ => surface_delta_int hs ht x
  have hm := h.finish.inter h.region
  have hn := h.start.inter h.region
  have hd : Integrable (fun y => u (F ∩ B) y * H.val x t - u (E ∩ B) y * H.val x t) vol :=
    ((hi _ hm).mul_const _).sub ((hi _ hn).mul_const _)
  rw [h₀,integral_sub (((hi F h.finish).mul_const _).const_mul _)
    hd,
    integral_sub ((hi _ hm).mul_const _) ((hi _ hn).mul_const _),integral_const_mul]
  simp only [u,integral_mul_const,surface_delta hs ht x h.finish,surface_delta hs ht x hm,
    surface_delta hs ht x hn]

#print axioms PairIn.smallE
#print axioms PairIn.smallF
#print axioms PairIn.bill_inner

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

variable {J H : Test n}

def workSum (s : ℝ) (B E F : Set X) (J H : Test n) (t : ℝ) (x : X) :=
  2 * J.dot s F x t - (H.dot s (F ∩ B) x t - H.dot s (E ∩ B) x t)

theorem Traces.current_eq [NeZero n] (h : Traces s B E F J H) (hp : PairIn s B E F)
    (hs : 0 < s) (ht : 0 < t) :
    current s B E F J H t = ∫ p, bill s E F J H t p ∂pvol := by
  have h₁ := h.localJ.integral_flow (E:=F) hs ht hp.region (.inr hp.bounded.measure_lt_top)
  have h₂ := H.everywhere.integral_flow hs ht MeasurableSet.univ (.inl hp.smallF)
  have h₃ := H.everywhere.integral_flow hs ht MeasurableSet.univ (.inl hp.smallE)
  rw [integral_prod _ (h.bill_int hp hs ht)]
  simp_rw [hp.bill_inner hs ht J H]
  erw [integral_sub (h₁.const_mul 2) (h₂.sub h₃)]
  simp only [Pi.sub_apply]
  rw [integral_const_mul,integral_sub h₂ h₃]
  rfl

theorem Traces.current_d [NeZero n] (h : Traces s B E F J H) (hp : PairIn s B E F)
    (hs : 0 < s) (ht : 0 < t) :
    Integrable (workSum s B E F J H t) vol ∧
    HasDerivAt (current s B E F J H) (∫ x, workSum s B E F J H t x) t := by
  have h₁ := h.localJ.total_work (E:=F) hs ht hp.region (.inr hp.bounded.measure_lt_top)
  have h₂ := H.everywhere.total_work hs ht MeasurableSet.univ (.inl hp.smallF)
  have h₃ := H.everywhere.total_work hs ht MeasurableSet.univ (.inl hp.smallE)
  refine ⟨(h₁.const_mul 2).sub (h₂.sub h₃),?_⟩
  unfold workSum
  erw [integral_sub (h₁.const_mul 2) (h₂.sub h₃)]
  simp only [Pi.sub_apply]
  rw [integral_const_mul,integral_sub h₂ h₃]
  exact ((h.localJ.green hs ht hp.region (.inr hp.bounded.measure_lt_top)).const_mul 2).sub
    ((H.everywhere.green hs ht MeasurableSet.univ (.inl hp.smallF)).sub
    (H.everywhere.green hs ht MeasurableSet.univ (.inl hp.smallE)))

#print axioms Traces.current_eq
#print axioms Traces.current_d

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

variable {J H : Test n}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem PairIn.restrict_diff (h : PairIn s B E F) {u : X → V} (hi : Integrable u vol) :
    (∫ x in F ∩ B, u x) - (∫ x in E ∩ B, u x) =
    (∫ x in F, u x) - (∫ x in E, u x) := by
  have hm := h.finish.inter h.region
  have hn := h.start.inter h.region
  rw [← integral_indicator hm,← integral_indicator hn,
    ← integral_indicator h.finish,← integral_indicator h.start,
    ← integral_sub (hi.indicator hm) (hi.indicator hn),
    ← integral_sub (hi.indicator h.finish) (hi.indicator h.start)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ B
  · simp [indicator,hx]
  simp [indicator,hx,h.agree x hx]

def sameGradient (s : ℝ) (E F : Set X) (H : Test n) : Prop :=
  ∀ x t, 0 < t →
    H.dx x t = gradX s F x t - gradX s E x t ∧ H.dt x t = gradT s F x t - gradT s E x t

theorem PairIn.self_work [NeZero n] (h : PairIn s B E F) (hs : 0 < s) (ht : 0 < t)
    (hH : sameGradient s E F H) (x : X) :
    H.dot s (F ∩ B) x t - H.dot s (E ∩ B) x t =
      t^(1-s) * (‖H.dx x t‖^2 + H.dt x t ^ 2) := by
  have h₁ : gradX s (F ∩ B) x t - gradX s (E ∩ B) x t = H.dx x t :=
    (h.restrict_diff (horizontal_int hs ht x)).trans (hH x t ht).1.symm
  have h₂ : gradT s (F ∩ B) x t - gradT s (E ∩ B) x t = H.dt x t :=
    (h.restrict_diff (vertical_int hs ht x)).trans (hH x t ht).2.symm
  rw [Test.dot,Test.dot,← mul_sub,add_sub_add_comm,← inner_sub_right,← mul_sub,h₁,h₂,
    real_inner_self_eq_norm_sq,sq (H.dt x t)]

#print axioms PairIn.restrict_diff
#print axioms PairIn.self_work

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

variable {J H : Test n}

def ownCost (s : ℝ) (J : Test n) (x : X) (t : ℝ) := t^(1-s) * (‖J.dx x t‖^2 + J.dt x t ^ 2)

def changeAt (s : ℝ) (E : Set X) (J : Test n) (p : Z) :=
  if 0 < p.2 then 2*J.dot s E p.1 p.2 + ownCost s J p.1 p.2 else 0

theorem change_eq (E : Set X) (J : Test n) (s : ℝ) (ht : 0 < t) (x : X) :
    changeAt s E J (x,t) =
      t^(1-s)*(‖J.dx x t + gradX s E x t‖^2 + (J.dt x t + gradT s E x t)^2) -
        weightDensity s E x t := by
  rw [changeAt,ite_eq_left ht]
  simp only [Test.dot,ownCost,weightDensity,gradientSize,norm_add_sq_real]
  ring

theorem PairIn.work_le [NeZero n] (h : PairIn s B E F) (hs : 0 < s) (ht : 0 < t)
    (hH : sameGradient s E F H) (J : Test n) (x : X) :
    workSum s B E F J H t x ≤ changeAt s E J (x,t) := by
  rw [workSum,h.self_work hs ht hH,changeAt,ite_eq_left ht]
  have h₁ := (hH x t ht).1
  have h₂ := (hH x t ht).2
  have hx := sq_nonneg ‖J.dx x t-H.dx x t‖
  rw [norm_sub_sq_real] at hx
  have h₃ := mul_nonneg (show 0 ≤ t^(1-s) by positivity)
    (add_nonneg hx (sq_nonneg (J.dt x t - H.dt x t)))
  dsimp only [Test.dot,ownCost]
  rw [h₁,h₂,inner_sub_right] at h₃
  rw [h₁,h₂]
  linarith only [h₃]

theorem Test.localIn.own_int (hc : J.localIn B) (ht : 0 < t) (s : ℝ)
    (hb : MeasurableSet B) (hf : vol B < ∞) :
    Integrable (fun x => ownCost s J x t) vol := by
  obtain ⟨M,hm,h⟩ := J.fixed ht
  have hi := (integrableOn_const (C:=t^(1-s)*(M^2+M^2)) hf.ne).integrable_indicator hb
  obtain ⟨_,hd,hz⟩ := J.meas t ht
  apply hi.mono' (measurable_const.mul
    ((hd.norm.pow_const 2).add (hz.pow_const 2))).aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  dsimp only [Pi.mul_apply,Pi.add_apply]
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx,Real.norm_eq_abs]
    rw [abs_of_nonneg (show 0 ≤ t^(1-s)*(‖J.dx x t‖^2 + J.dt x t ^ 2) by positivity)]
    have hz' := pow_le_pow_left₀ (abs_nonneg _) (h x).2.2 2
    rw [sq_abs] at hz'
    exact mul_le_mul_of_nonneg_left (add_le_add
      (pow_le_pow_left₀ (norm_nonneg _) (h x).2.1 2) hz') (by positivity)
  obtain ⟨_,hx',hz'⟩ := hc x hx t ht
  simp [indicator,hx,hx',hz']

#print axioms change_eq
#print axioms PairIn.work_le
#print axioms Test.localIn.own_int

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

variable {J H : Test n}

theorem height_balance {f f' g : ℝ → ℝ} (hg : Integrable g)
    (hz : Tendsto f (𝓝[>] 0) (𝓝 c)) (hc : c ≤ 0) (hfar : Tendsto f atTop (𝓝 0))
    (hd : ∀ t, 0 < t → HasDerivAt f (f' t) t)
    (h : ∀ t, 0 < t → f' t ≤ g t) :
    0 ≤ ∫ t in Ioi (0:ℝ), g t := by
  have ht := (tendsto_inv_atTop_nhdsGT_zero (𝕜:=ℝ))
  have ha := hfar.sub (hz.comp ht)
  have hi : Tendsto (fun b : ℝ => ∫ t in b⁻¹..b, g t) atTop
      (𝓝 (∫ t in Ioi (0:ℝ), g t)) := by
    let L (b : ℝ) := (Ioc b⁻¹ b).indicator g
    have hl : Tendsto (fun b => ∫ t, L b t) atTop
        (𝓝 (∫ t, (Ioi (0:ℝ)).indicator g t)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖)
        (Eventually.of_forall fun b => (hg.indicator measurableSet_Ioc).aestronglyMeasurable)
        _ hg.norm
      · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
        by_cases hx : 0 < x
        · filter_upwards [(ht.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hx),eventually_ge_atTop x] with b hb hb'
          simp [hx,show b⁻¹ < x from hb,hb']
        filter_upwards [eventually_gt_atTop 0] with b hb
        have hn : ¬b⁻¹ < x := fun h => hx ((inv_pos.mpr hb).trans h)
        simp [hx,hn]
      exact Eventually.of_forall fun b => ae_of_all _ fun x => norm_indicator_le_norm_self _ _
    rw [integral_indicator measurableSet_Ioi] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with b hb
    have hh := (inv_le_one_of_one_le₀ hb).trans hb
    rw [intervalIntegral.integral_of_le hh]
    exact integral_indicator measurableSet_Ioc
  refine (sub_nonneg.mpr hc).trans (le_of_tendsto_of_tendsto ha hi ?_)
  filter_upwards [eventually_ge_atTop 1] with b hb
  have hp : 0 < b⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hb)
  have hh := (inv_le_one_of_one_le₀ hb).trans hb
  exact intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hh
    (fun x hx => (hd x (hp.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (hp.trans hx.1)).hasDerivWithinAt)
    hg.integrableOn (fun x hx => h x (hp.trans hx.1))

#print axioms height_balance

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

variable {J H : Test n}

theorem Traces.slice [NeZero n] (h : Traces s B E F J H) (hp : PairIn s B E F)
    (hs : 0 < s) (ht : 0 < t) : Integrable (fun x => changeAt s E J (x,t)) vol := by
  have h₁ := h.localJ.total_work (E:=E) hs ht hp.region (.inr hp.bounded.measure_lt_top)
  have h₂ := h.localJ.own_int ht s hp.region hp.bounded.measure_lt_top
  refine ((h₁.const_mul 2).add h₂).congr (ae_of_all _ fun x => ?_)
  simp [changeAt,ht]

/-- Variational comparison by testing against the new Poisson lift
and subtracting the energy of the lift of the trace difference. -/
theorem Traces.comparison [NeZero n] (h : Traces s B E F J H) (hp : PairIn s B E F)
    (hs : 0 < s) (hm : minimizes s E) (hH : sameGradient s E F H)
    (hi : Integrable (changeAt s E J) πx) :
    0 ≤ ∫ p, changeAt s E J p ∂πx := by
  have h₁ := (h.tend_zero hp hs).congr'
    (Eventually.mono (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0) fun t ht =>
      (h.current_eq hp hs (show 0 < t from ht)).symm)
  have h₂ := (h.tend_top hp hs).congr' ((eventually_gt_atTop 0).mono
    fun t ht => (h.current_eq hp hs ht).symm)
  rw [integral_prod_symm _ hi,← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ioi (0:ℝ))]
  · apply height_balance hi.integral_prod_right h₁ (hp.sign hs hm) h₂
      (fun a ha => (h.current_d hp hs ha).2)
    exact fun a ha => integral_mono (h.current_d hp hs ha).1 (h.slice hp hs ha)
      (hp.work_le hs ha hH J)
  intro t ht
  simp only [mem_Ioi] at ht
  simp [changeAt,ht]

#print axioms Traces.slice
#print axioms Traces.comparison

end NonLocalLib.Application.F5.Reduction
