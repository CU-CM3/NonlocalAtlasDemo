module

public import NonLocalLib.Application.F5ReductionLines
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, Poisson traces and radial invariance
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

/-- The height-one Poisson weight of Section 7, without the
dimension-dependent normalizing constant. -/
def liftWeight (s : ℝ) (x : X) := (1 + ‖x‖ ^ 2) ^ ((-(n:ℝ)-s)/2)

theorem liftWeight_pos (s : ℝ) (x : X) : 0 < liftWeight s x :=
  Real.rpow_pos_of_pos (by positivity) _

theorem liftWeight_cont (n : ℕ) (s : ℝ) : Continuous (liftWeight (n:=n) s) := by
  exact (show Continuous (fun x : Space n => 1+‖x‖^2) by fun_prop).rpow_const
    (fun x => Or.inl (by dsimp; positivity))

theorem liftWeight_int [NeZero n] (hs : 0 < s) :
    Integrable (liftWeight (n:=n) s) vol := by
  let p := (-(n:ℝ)-s)/2
  have hp : p < 0 := by unfold p; linarith [Nat.cast_nonneg (α:=ℝ) n]
  change Integrable (fun x : X => (fun r : ℝ => (1+r^2)^p) ‖x‖) vol
  apply (integrable_fun_norm_addHaar (f:=fun r : ℝ => (1+r^2)^p) vol).mpr
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  have hf : Module.finrank ℝ X = n := by simp [Space]
  rw [hf]
  have hc : Continuous (fun r : ℝ => r^(n-1) • (1+r^2)^p) := by
    refine (continuous_id.pow _).smul (Continuous.rpow_const (by fun_prop) fun r => ?_)
    exact Or.inl (by positivity)
  refine IntegrableOn.union (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
  have hi : IntegrableOn (fun r : ℝ => r^(-1-s)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  refine hi.mono' hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr' : 0 < r := zero_lt_one.trans hr
  rw [smul_eq_mul,Real.norm_of_nonneg (by positivity)]
  have heq : r^(n-1) * (r^2)^p = r^(-1-s) := by
    rw [← Real.rpow_natCast r (n-1),← Real.rpow_natCast r 2,← Real.rpow_mul hr'.le,
      ← Real.rpow_add hr', Nat.cast_sub (show 1 ≤ n from NeZero.pos n),Nat.cast_one]
    unfold p
    congr 1
    push_cast
    ring
  rw [← heq]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hp.le) (by positivity)

theorem liftWeight_mass [NeZero n] (hs : 0 < s) :
    0 < ∫ x : X, liftWeight s x := by
  exact integral_pos_of_integrable_nonneg_ne_zero (liftWeight_cont n s)
    (liftWeight_int (n:=n) hs) (fun x => (liftWeight_pos s x).le) (liftWeight_pos s (0:X)).ne'

#print axioms liftWeight_pos
#print axioms liftWeight_cont
#print axioms liftWeight_int
#print axioms liftWeight_mass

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

/-- The unnormalized Poisson extension of an indicator at (t v, t).
This parametrization moves only the phase in a change of scale. -/
def ray (s : ℝ) (E : Set X) (v : X) (t : ℝ) :=
  ∫ z : X, E.indicator (fun _ => liftWeight s z) (t • (v+z))

theorem ray_scale (s : ℝ) (E : Set X) (v : X) (hr : 0 < r) (t : ℝ) :
    ray s (r • E) v t = ray s E v (t/r) := by
  apply integral_congr_ae
  filter_upwards with z
  simp [indicator,mem_smul_set_iff_inv_smul_mem₀ hr.ne',div_eq_inv_mul,smul_smul]

theorem ray_meas (s : ℝ) (he : MeasurableSet E) (v : X) (t : ℝ) :
    AEStronglyMeasurable (fun z : X => E.indicator
      (fun _ => liftWeight s z) (t • (v+z))) vol := by
  have hm : Measurable (((fun z : X => t • (v+z)) ⁻¹' E).indicator
      (liftWeight s)) := by
    exact (liftWeight_cont n s).measurable.indicator
      (he.preimage (by fun_prop))
  exact hm.aestronglyMeasurable

theorem ray_bound (s : ℝ) (E : Set X) (v : X) (t : ℝ) (z : X) :
    ‖E.indicator (fun _ => liftWeight s z) (t • (v+z))‖ ≤ liftWeight s z := by
  have h := (liftWeight_pos s z).le
  by_cases hx : t • (v+z) ∈ E
  · rw [indicator_of_mem hx,Real.norm_of_nonneg h]
  rw [indicator_of_notMem hx,norm_zero]
  exact h

theorem ray_limit [NeZero n] (hs : 0 < s) (ht : 0 < t)
    (he : ∀ᶠ j in atTop, MeasurableSet (A j)) (hz : setLimit A E) (v : X) :
    Tendsto (fun j => ray s (A j) v t) atTop (𝓝 (ray s E v t)) := by
  refine tendsto_integral_filter_of_dominated_convergence (liftWeight s)
    (he.mono fun i hi => ray_meas s hi v t)
    (Eventually.of_forall fun i => ae_of_all _ (ray_bound s (A i) v t))
    (liftWeight_int hs) ?_
  have hz' := (Measure.quasiMeasurePreserving_smul vol ht.ne').ae hz
  filter_upwards [(measurePreserving_add_left vol v).quasiMeasurePreserving.ae hz'] with z h
  refine EventuallyEq.tendsto ?_
  filter_upwards [h] with j hj
  simp only [indicator,hj]

#print axioms ray_scale
#print axioms ray_meas
#print axioms ray_bound
#print axioms ray_limit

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

theorem AxialProfile.stable [NeZero n] (h : AxialProfile s E v)
    (hs : 0 < s) (hs' : s < 1) :
    ∀ᵐ x ∂vol, ∀ᶠ y in 𝓝 x, y ∈ E ↔ x ∈ E := by
  have hh : LocalLimit (fun _ : ℕ => signed E) (signed E) := by
    intro R hR ε hε
    exact Eventually.of_forall fun _ _ _ => by simpa using hε
  filter_upwards [null_edge (A:=fun _ => E) hs hs' (fun _ => h.region.measurableSet)
    (fun _ => h.minimal) (fun _ => h.contact) hh] with x hx
  by_cases h₀ : x ∈ E
  · filter_upwards [h.region.mem_nhds h₀] with y hy
    exact iff_of_true hy h₀
  have hc := not_not.mp (mt (h.pure x).mpr h₀)
  have hn : signed E x < 0 := lt_of_le_of_ne (by
    rw [signed,infDist_zero_of_mem hc,sub_nonpos]
    exact infDist_nonneg) hx
  filter_upwards [(signed_cont E).continuousAt.eventually (gt_mem_nhds hn)] with y hy
  refine iff_of_false (fun he => ?_) h₀
  have hp : y ∈ phase E := by
    apply ball_phase.mpr
    intro r hr
    exact (h.region.inter isOpen_ball).measure_pos vol ⟨y,he,mem_ball_self hr⟩
  rw [signed,infDist_zero_of_mem hp,sub_zero] at hy
  exact (not_lt.mpr infDist_nonneg) hy

theorem ray_trace [NeZero n] (hs : 0 < s) (he : MeasurableSet E)
    (hx : ∀ᶠ y in 𝓝 x, y ∈ E ↔ x ∈ E) :
    Tendsto (fun t : ℝ => ray s E (t⁻¹ • x) t) (𝓝[>] 0)
      (𝓝 (if x ∈ E then ∫ z : X, liftWeight s z else 0)) := by
  have hn : (if x ∈ E then ∫ z : X, liftWeight s z else 0) =
      ∫ z : X, E.indicator (fun _ => liftWeight s z) x := by
    by_cases h : x ∈ E <;> simp [indicator,h]
  rw [hn]
  refine tendsto_integral_filter_of_dominated_convergence (liftWeight s)
    (Eventually.of_forall fun t => ray_meas s he _ _)
    (Eventually.of_forall fun t => ae_of_all _ (ray_bound s E _ _))
    (liftWeight_int hs) (ae_of_all _ fun z => ?_)
  have hv : Tendsto (fun t : ℝ => x + t • z) (𝓝[>] 0) (𝓝 x) := by
    simpa using ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).smul_const z).const_add x
  apply EventuallyEq.tendsto
  filter_upwards [self_mem_nhdsWithin,hv.eventually hx] with t ht hx'
  have ht' : 0 < t := ht
  simp only [smul_add,smul_inv_smul₀ ht'.ne',indicator,hx']

#print axioms AxialProfile.stable
#print axioms ray_trace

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

theorem AxialProfile.cone_of_ae (h : AxialProfile s E v)
    (ha : ∀ r > (0:ℝ), ∀ᵐ x ∂vol, x ∈ E ↔ r • x ∈ E) : cone E := by
  intro r hr
  have he : r • Eᶜ =ᵐ[vol] Eᶜ := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul vol (inv_pos.mpr hr).ne').ae
      (ha r hr)] with z hz
    rw [smul_inv_smul₀ hr.ne'] at hz
    simp only [mem_smul_set_iff_inv_smul_mem₀ hr.ne',mem_compl_iff,hz]
  have hh : phase (r • Eᶜ) = phase Eᶜ := by
    unfold phase
    rw [Measure.restrict_congr_set he]
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne',h.pure,h.pure,← phase_dilate hr,
    smul_inv_smul₀ hr.ne',hh]

/-- Homogeneity of the extension on almost every ray forces exact
positive-scale invariance of the open representative. -/
theorem AxialProfile.cone_of_rays [NeZero n] (h : AxialProfile s E v)
    (hs : 0 < s) (hs' : s < 1)
    (ha : ∀ᵐ w ∂vol, ∀ a > (0:ℝ), ∀ b > (0:ℝ), ray s E w a = ray s E w b) :
    cone E := by
  apply h.cone_of_ae
  intro r hr
  let t := fun i : ℕ => 1/((i:ℝ)+1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp' : ∀ i, 0 < t i := fun i => by unfold t; positivity
  have ht' : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hp'⟩
  have hr' : Tendsto (fun i => r*t i) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.const_mul r,
      Eventually.of_forall fun i => mul_pos hr (hp' i)⟩
  have h₀ := h.stable hs hs'
  filter_upwards [h₀,(Measure.quasiMeasurePreserving_smul vol hr.ne').ae h₀,
    ae_all_iff.mpr (fun i => (Measure.quasiMeasurePreserving_smul vol
      (inv_pos.mpr (hp' i)).ne').ae ha)] with x hx hy hw
  have h₁ := (ray_trace hs h.region.measurableSet hx).comp ht'
  have h₂ := (ray_trace hs h.region.measurableSet hy).comp hr'
  have htq := tendsto_nhds_unique_of_eventuallyEq h₁ h₂ (Eventually.of_forall fun i => by
    simp only [Function.comp_apply,mul_inv_rev, mul_smul,inv_smul_smul₀ hr.ne']
    exact hw i _ (hp' i) _ (mul_pos hr (hp' i)))
  have hpos := liftWeight_mass (n:=n) hs
  by_cases h1 : x ∈ E <;> by_cases h2 : r • x ∈ E <;>
    simp [h1,h2,hpos.ne',hpos.ne] at htq ⊢

#print axioms AxialProfile.cone_of_ae
#print axioms AxialProfile.cone_of_rays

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

variable {a b : ℝ} {f g : ℝ → ℝ}

/-- Bound a radial oscillation by normal energy on the intervening
interval. The estimate is invariant under a simultaneous dilation of
its two endpoints. -/
theorem height_oscillation (ha : 0 < a) (hab : a < b)
    (hd : ∀ t > 0, HasDerivAt f (g t) t) (hc : ContinuousOn g (Ioi 0)) :
    a * (f b - f a)^2 ≤ (b-a) * ∫ t in a..b, t * (g t)^2 := by
  have hsub : uIcc a b ⊆ Ioi 0 := by
    rw [uIcc_of_le hab.le]
    exact fun t ht => ha.trans_le ht.1
  have hi := (hc.mono hsub).intervalIntegrable (μ:=volume)
  have hj := ((continuousOn_id.mul (hc.pow 2)).mono hsub).intervalIntegrable (μ:=volume)
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t h => hd t (hsub h)) hi
  let m := f b - f a
  let d := b - a
  have h (x : ℝ) (hx : x ∈ Icc a b) :
      2*a*m*d*g x - a*m^2 ≤ d^2*(x*(g x)^2) := by
    nlinarith [mul_nonneg ha.le (sq_nonneg (d*g x-m)),
      mul_nonneg (sub_nonneg.mpr hx.1) (sq_nonneg (d*g x))]
  have hle := intervalIntegral.integral_mono_on hab.le
    ((hi.const_mul (2*a*m*d)).sub (intervalIntegrable_const (c:=a*m^2)))
    (hj.const_mul (d^2)) h
  change (∫ x in a..b, 2*a*m*d*g x - a*m^2) ≤
    ∫ x in a..b, d^2*(x*(g x)^2) at hle
  rw [intervalIntegral.integral_sub (hi.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
    smul_eq_mul,intervalIntegral.integral_const_mul,ht] at hle
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  dsimp only [d,m] at hle
  linarith

#print axioms height_oscillation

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

variable {f g : ℝ → ℝ} {a b u₁ u₂ : ℝ}

theorem height_collapse (ha : 0 < a) (hab : a < b) (hR : 0 < R)
    (hd : ∀ t > 0, HasDerivAt f (g t) t) (hc : ContinuousOn g (Ioi 0))
    (hi : IntegrableOn (fun t => t * (g t)^2) (Ioc 0 R))
    (ht : Tendsto seq atTop atTop)
    (h₁ : Tendsto (fun j => f (a/seq j)) atTop (𝓝 u₁))
    (h₂ : Tendsto (fun j => f (b/seq j)) atTop (𝓝 u₂)) : u₁ = u₂ := by
  let H := (Ioc 0 R).indicator (fun t => t * (g t)^2)
  have hint : Integrable H volume := hi.integrable_indicator measurableSet_Ioc
  have h0 (x : ℝ) : Tendsto (fun i => x/seq i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hlim := (((hint.continuous_primitive 0).continuousAt.tendsto.comp (h0 b)).sub
    ((hint.continuous_primitive 0).continuousAt.tendsto.comp (h0 a))).const_mul (b-a)
  have hle : a * (u₂-u₁)^2 ≤ (b-a)*((∫ t in (0:ℝ)..0,H t)-(∫ t in (0:ℝ)..0,H t)) := by
    apply le_of_tendsto_of_tendsto (((h₂.sub h₁).pow 2).const_mul a) hlim
    filter_upwards [ht.eventually (eventually_gt_atTop 0),
      (h0 b).eventually (gt_mem_nhds hR)] with i hp hq
    change a * (f (b/seq i)-f (a/seq i))^2 ≤ (b-a)*
      ((∫ t in (0:ℝ)..b/seq i,H t)-(∫ t in (0:ℝ)..a/seq i,H t))
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint.intervalIntegrable (a:=0) (b:=a/seq i))
      (hint.intervalIntegrable (b:=b/seq i)),add_sub_cancel_left]
    have hp' := div_pos ha hp
    have hl := div_lt_div_of_pos_right hab hp
    have he : (∫ t in a/seq i..b/seq i,H t) =
        ∫ t in a/seq i..b/seq i,t * (g t)^2 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hl.le]
      intro t h
      exact indicator_of_mem (show t ∈ Ioc 0 R from
        ⟨hp'.trans_le h.1,h.2.trans hq.le⟩) _
    rw [he]
    have h := height_oscillation hp' hl hd hc
    field_simp at h
    exact h
  rw [sub_self,mul_zero] at hle
  by_contra h
  exact (mul_pos ha (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm h)))).not_ge hle

#print axioms height_collapse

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

/-- The square integral of the logarithmic derivative along rays
starting at the origin. The upper height may depend on the ray. -/
def rayEnergy (s : ℝ) (E : Set X) : Prop :=
  ∀ᵐ w ∂vol, ∃ R > (0:ℝ), IntegrableOn
    (fun t => t * deriv (ray s E w) t ^ 2) (Ioc 0 R)

def smoothRays (s : ℝ) (E : Set X) : Prop :=
  ∀ w, DifferentiableOn ℝ (ray s E w) (Ioi 0) ∧
    ContinuousOn (deriv (ray s E w)) (Ioi 0)

theorem cone_from_energy [NeZero n] (h : AxialProfile s D v)
    (hs : 0 < s) (hs' : s < 1) (he : MeasurableSet E)
    (hc : smoothRays s E) (hd : rayEnergy s E)
    (ht : Tendsto seq atTop atTop) (hl : setLimit (fun j => seq j • E) D) :
    cone D := by
  have hp := ht.eventually (eventually_gt_atTop 0)
  have hq := hp.mono fun _ hi => measurable_dilate hi he
  apply h.cone_of_rays hs hs'
  filter_upwards [hd] with w hw
  obtain ⟨R,hR,hi⟩ := hw
  have hlim (a : ℝ) (ha : 0 < a) : Tendsto (fun j => ray s E w (a / seq j))
      atTop (𝓝 (ray s D w a)) := by
    apply (ray_limit hs ha hq hl w).congr'
    exact hp.mono fun j hj => ray_scale s E w hj a
  have hder (t : ℝ) (ht : 0 < t) : HasDerivAt (ray s E w) (deriv (ray s E w) t) t :=
    ((hc w).1.differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
  intro a ha b hb
  rcases lt_trichotomy a b with hab|rfl|hab
  · exact height_collapse ha hab hR hder (hc w).2 hi ht (hlim a ha) (hlim b hb)
  · rfl
  exact (height_collapse hb hab hR hder (hc w).2 hi ht (hlim b hb) (hlim a ha)).symm

#print axioms cone_from_energy

end NonLocalLib.Application.F5.Reduction
