module

public import NonLocalLib.Application.F5ReductionSlopes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, radial energy under a change of scale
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

/-- Smaller radii are mapped to smaller radii. The argument q is the
radius to power k = n-s. A is the k-th power of the tangential stretch
factor. It and its first derivative agree with the identity deformation
at the outer sphere. -/
def strain (δ q : ℝ) := 1 - δ/2 * (max (1-q) 0)^2 / (q+δ)

def change (δ q : ℝ) :=
  δ/2 * (2 * max (1-q) 0 / (q+δ) + (max (1-q) 0)^2 / (q+δ)^2)

def angular (δ q : ℝ) := strain δ q + q * change δ q

theorem strain_zero {δ q : ℝ} (hq : 1 ≤ q) :
    strain δ q = 1 ∧ change δ q = 0 ∧ angular δ q = 1 := by
  simp [angular,strain,change,max_eq_right (sub_nonpos.mpr hq)]

theorem strain_deriv {δ q : ℝ} (hd : 0 < δ) (hq : 0 ≤ q) :
    HasDerivAt (strain δ) (change δ q) q := by
  have h : HasDerivAt (fun z : ℝ => max (1-z) 0 ^ 2) (-(2*max (1-q) 0)) q := by
    have h₀ := (hasDerivAt_id' q).const_sub (1:ℝ)
    rcases lt_trichotomy q 1 with hq'|rfl|hq'
    · rw [max_eq_left (by linarith : 0 ≤ 1-q)]
      refine HasDerivAt.congr_of_eventuallyEq (f:=fun z : ℝ => (1-z)^2) ?_ ?_
      · simpa using! h₀.pow 2
      filter_upwards [gt_mem_nhds hq'] with z hz
      rw [max_eq_left (by linarith : 0 ≤ 1-z)]
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      have hlim : Tendsto (fun h : ℝ => ‖h‖) (𝓝[≠] 0) (𝓝 0) := by
        simpa using ((continuous_norm.continuousAt (x:=(0:ℝ))).continuousWithinAt
          (s:={(0:ℝ)}ᶜ)).tendsto
      simp only [sub_self,max_self,zero_pow (by decide : 2 ≠ 0),sub_zero,mul_zero,neg_zero]
      apply squeeze_zero_norm' _ hlim
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hn : z ≠ 0 := hz
      rw [smul_eq_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_inv,abs_pow,
        abs_of_nonneg (show (0:ℝ) ≤ max (1-(1+z)) 0 from le_max_right _ _)]
      rw [inv_mul_le_iff₀ (abs_pos.mpr hn),← sq]
      exact pow_le_pow_left₀ (le_max_right _ _)
        (max_le (by linarith [neg_le_abs z]) (abs_nonneg z)) _
    rw [max_eq_right (by linarith : 1-q ≤ 0)]
    simp only [mul_zero,neg_zero]
    refine HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const q (0:ℝ)) ?_
    filter_upwards [lt_mem_nhds hq'] with z hz
    simp [max_eq_right (by linarith : 1-z ≤ 0)]
  have hq' : 0 < q+δ := by positivity
  convert (((h.const_mul (δ/2)).div ((hasDerivAt_id' q).add_const δ) hq'.ne').const_sub 1)
    using 1
  · rfl
  dsimp [change]
  field_simp
  ring

#print axioms strain_zero
#print axioms strain_deriv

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

theorem strain_bounds (hd : 0 < δ) (hq : 0 ≤ q) :
    1/2 ≤ strain δ q ∧ strain δ q ≤ angular δ q ∧ angular δ q ≤ 1+δ := by
  let z := max (1-q) 0
  have hz : 0 ≤ z := le_max_right _ _
  have hz' : z ≤ 1 := max_le (by linarith) zero_le_one
  have h : 0 < q+δ := by positivity
  have h₁ : 0 ≤ change δ q := by unfold change; positivity
  refine ⟨?_,le_add_of_nonneg_right (mul_nonneg hq h₁),?_⟩
  · have h₂ : δ/2*z^2/(q+δ) ≤ 1/2 := by
      rw [div_le_iff₀ h]
      nlinarith [mul_le_of_le_one_right hd.le (show z^2 ≤ 1 by nlinarith)]
    unfold strain
    change 1/2 ≤ 1-δ/2*z^2/(q+δ)
    linarith
  have h₂ : angular δ q = 1 + δ*(q*z/(q+δ)) - δ^2*z^2/(2*(q+δ)^2) := by
    unfold angular strain change z
    field_simp
    ring
  have h₃ : q*z/(q+δ) ≤ 1 := (div_le_iff₀ h).mpr (by nlinarith)
  rw [h₂]
  exact (sub_le_self _ (by positivity)).trans
    (add_le_add le_rfl (mul_le_of_le_one_right hd.le h₃))

theorem strain_loss (hd : 0 < δ) (hq : δ ≤ q) (hr : q ≤ 1/2) :
    δ/32 ≤ q^2 * change δ q := by
  have hp := hd.trans_le hq
  have h : 0 < q+δ := by positivity
  have hz : 1/2 ≤ max (1-q) 0 := le_max_of_le_left (by linarith)
  let z := max (1-q) 0
  have h₁ : (q+δ)^2 ≤ 16*q^2*z^2 := by
    have h₂ : 0 ≤ q*z := by unfold z; positivity
    have h₃ : q+δ ≤ 4*(q*z) := by unfold z;nlinarith
    nlinarith [sq_le_sq₀ h.le (show 0 ≤ 4*(q*z) by positivity) |>.mpr h₃]
  have h₂ : δ/32 ≤ q^2 * (δ/2 * (z^2/(q+δ)^2)) := by
    field_simp
    linarith
  unfold change
  exact h₂.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))
      (by positivity))

#print axioms strain_bounds
#print axioms strain_loss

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

/-- Density after a radial change in the independent variables.
g is total energy, q d is its normal part. -/
def pulledCost (δ q g d : ℝ) :=
  angular δ q * (g - q*d) + (strain δ q)^2 / angular δ q * (q*d)

def band (δ q d : ℝ) := if δ ≤ q ∧ q ≤ 1/2 then d else 0

theorem radial_drop (hd : 0 < δ) (hq : 0 ≤ q) (hg : q*d ≤ g) (he : 0 ≤ d) :
    0 ≤ pulledCost δ q g d ∧ 0 ≤ band δ q d ∧
      pulledCost δ q g d + δ/32 * band δ q d ≤ (1+δ) * g := by
  obtain ⟨ha,hw,hb⟩ := strain_bounds hd hq
  have hw' : 0 < angular δ q := lt_of_lt_of_le (by linarith) hw
  have ha' : 0 < strain δ q := by linarith
  have he' := mul_nonneg hq he
  have h₀ := he'.trans hg
  have ht : strain δ q ^ 2 / angular δ q ≤ strain δ q := by
    rw [div_le_iff₀ hw',sq]
    exact mul_le_mul_of_nonneg_left hw ha'.le
  have hp : 0 ≤ pulledCost δ q g d := by
    unfold pulledCost
    exact add_nonneg (mul_nonneg hw'.le (sub_nonneg.mpr hg))
      (mul_nonneg (by positivity) he')
  have hh : pulledCost δ q g d + q^2*change δ q*d ≤ (1+δ)*g := by
    have h := mul_le_mul_of_nonneg_right ht he'
    have h' := mul_le_mul_of_nonneg_right hb h₀
    unfold pulledCost
    linarith only [h, h',congrArg (fun z => z*(q*d)) (show angular δ q =
      strain δ q + q * change δ q by rfl)]
  refine ⟨hp,?_⟩
  unfold band
  split
  · rename_i hk
    exact ⟨he,(add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (strain_loss hd hk.1 hk.2) he)).trans hh⟩
  have h₁ : 0 ≤ change δ q := by unfold change; positivity
  rw [mul_zero,add_zero]
  exact ⟨le_rfl,(le_add_of_nonneg_right (by positivity)).trans hh⟩

#print axioms radial_drop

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

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Q G N : Ω → ℝ}

/-- A one-parameter family of comparisons. N is the normal energy
divided by the radius to power n-s. -/
structure Comparisons (μ : Measure Ω) (Q G N : Ω → ℝ) : Prop where
  mQ : Measurable Q
  mG : Measurable G
  mN : Measurable N
  pos : ∀ x, 0 ≤ Q x
  normal : ∀ x, 0 ≤ N x
  control : ∀ x, Q x * N x ≤ G x
  finite : Integrable G μ
  compare : ∀ δ > (0:ℝ), (∫ x, G x ∂μ) ≤ ∫ x, pulledCost δ (Q x) (G x) (N x) ∂μ

theorem Comparisons.band_control (h : Comparisons μ Q G N) (hd : 0 < δ) :
    Integrable (fun x => band δ (Q x) (N x)) μ ∧
      (∫ x, band δ (Q x) (N x) ∂μ) ≤ 32 * ∫ x, G x ∂μ := by
  let P := fun x => pulledCost δ (Q x) (G x) (N x)
  let D := fun x => band δ (Q x) (N x)
  have h₀ := h.mQ
  have h₁ := h.mN
  have h₂ := h.mG
  have hp : Measurable P := by unfold P pulledCost angular strain change; fun_prop
  have hm : Measurable D := Measurable.ite
    ((measurableSet_le measurable_const h₀).inter (measurableSet_le h₀ measurable_const))
    h₁ measurable_const
  have hx (x : Ω) : 0 ≤ P x ∧ 0 ≤ D x ∧ P x + δ/32*D x ≤ (1+δ)*G x :=
    radial_drop hd (h.pos x) (h.control x) (h.normal x)
  have hi := h.finite.const_mul (1+δ)
  have hj := hi.mono_nonneg hp.aestronglyMeasurable
    (ae_of_all _ fun x => (hx x).1)
    (ae_of_all _ fun x => (le_add_of_nonneg_right
      (mul_nonneg (by positivity : 0 ≤ δ/32) (hx x).2.1)).trans (hx x).2.2)
  have hn := hi.mono_nonneg (measurable_const.mul hm).aestronglyMeasurable
    (ae_of_all _ fun x => mul_nonneg (by positivity : 0 ≤ δ/32) (hx x).2.1)
    (ae_of_all _ fun x => (le_add_of_nonneg_left (hx x).1).trans (hx x).2.2)
  change Integrable (fun x => δ/32 * D x) μ at hn
  have hi' := (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr
    (by positivity : δ/32 ≠ 0)) D).mp hn
  have hh := integral_mono (hj.add hn) hi fun x => (hx x).2.2
  change (∫ x, P x + δ/32 * D x ∂μ) ≤ (∫ x, (1+δ)*G x ∂μ) at hh
  rw [integral_add hj hn,integral_const_mul,integral_const_mul] at hh
  have he : (∫ x, G x ∂μ) ≤ ∫ x, P x ∂μ := h.compare δ hd
  refine ⟨hi',le_of_mul_le_mul_left ?_ hd⟩
  change δ * (∫ x, D x ∂μ) ≤ _
  linarith

#print axioms Comparisons.band_control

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

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Q G N : Ω → ℝ}

theorem Comparisons.normal_int (h : Comparisons μ Q G N)
    : Integrable (fun x => if 0 < Q x ∧ Q x ≤ 1/2 then N x else 0) μ := by
  let U := fun x => if 0 < Q x ∧ Q x ≤ 1/2 then N x else 0
  have hu : Measurable U := Measurable.ite
    ((measurableSet_lt measurable_const h.mQ).inter (measurableSet_le h.mQ measurable_const))
    h.mN measurable_const
  have hu' (x : Ω) : 0 ≤ U x := by
    unfold U
    split
    · exact h.normal x
    exact le_rfl
  change Integrable U μ
  let ε := fun i : ℕ => 1/((i:ℝ)+1)
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp : ∀ i, 0 < ε i := fun i => by unfold ε; positivity
  let F := fun i x => band (ε i) (Q x) (N x)
  have hx (i : ℕ) (x : Ω) : 0 ≤ F i x := by
    unfold F band
    split
    · exact h.normal x
    exact le_rfl
  have hc := fun i => h.band_control (hp i)
  have hi (i : ℕ) : Integrable (F i) μ := (hc i).1
  have hh (x : Ω) : (fun i => F i x) =ᶠ[atTop] (fun _ => U x) := by
    by_cases hz : 0 < Q x ∧ Q x ≤ 1/2
    · filter_upwards [ht.eventually (gt_mem_nhds hz.1)] with i he
      simp only [F,U,band,ite_eq_left hz,ite_eq_left (show ε i ≤ Q x ∧ Q x ≤ 1/2 from ⟨he.le,hz.2⟩)]
    filter_upwards with i
    have hx' : ¬ (ε i ≤ Q x ∧ Q x ≤ 1/2) := fun hh => hz ⟨(hp i).trans_le hh.1,hh.2⟩
    simp only [F,U,band,ite_eq_right hz,ite_eq_right hx']
  have hf := lintegral_liminf_le' (u:=atTop)
    (f:=fun i x => ENNReal.ofReal (F i x)) (μ:=μ) fun i => (hi i).aemeasurable.ennreal_ofReal
  refine ⟨hu.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hu')]
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r:=32 * ∫ x, G x ∂μ))
  apply le_trans _ (hf.trans (liminf_le_of_le (by isBoundedDefault) ?_))
  · apply lintegral_mono
    intro x
    have hq : Tendsto (fun i => ENNReal.ofReal (F i x)) atTop (𝓝 (ENNReal.ofReal (U x))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hh x).tendsto
    exact hq.liminf_eq.ge
  intro b hb
  obtain ⟨i,hi₀⟩ := hb.exists
  apply hi₀.trans
  rw [← ofReal_integral_eq_lintegral_ofReal (hi i) (ae_of_all _ (hx i))]
  exact ENNReal.ofReal_le_ofReal (hc i).2

#print axioms Comparisons.normal_int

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

def dimWeight (n : ℕ) (s : ℝ) := (n:ℝ) - s

def scaledRadius (s : ℝ) (p : Z) :=
  (p.2^2 + ‖p.2 • p.1‖^2) ^ (dimWeight n s / 2)

def radialUnit (s : ℝ) (x : X) :=
  (1+‖x‖^2)^(dimWeight n s/2) * (1+‖x‖^2)

def normalPart (s : ℝ) (E : Set X) (p : Z) :=
  if 0 < p.2 then p.2 * deriv (ray s E p.1) p.2 ^ 2 / radialUnit s p.1 else 0

theorem weight_pos [NeZero n] (hs' : s < 1) : 0 < dimWeight n s := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  exact sub_pos.mpr (hs'.trans_le hn)

theorem radius_small [NeZero n] (hs' : s < 1) (x : X) :
    ∃ R > (0:ℝ), ∀ t ∈ Ioc 0 R, 0 < scaledRadius s (x,t) ∧ scaledRadius s (x,t) ≤ 1/2 := by
  have hw := weight_pos (n:=n) hs'
  have hc : Continuous (fun t : ℝ => scaledRadius s (x,t)) := by
    unfold scaledRadius
    exact Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (by positivity))
  have hz : scaledRadius s (x,0) = 0 := by
    simp [scaledRadius, Real.zero_rpow (half_pos hw).ne']
  have hb := hc.continuousAt (x:=0) |>.eventually
    (gt_mem_nhds (show scaledRadius s (x,0) < 1/2 by rw [hz];norm_num))
  obtain ⟨R,hR,h⟩ := Metric.eventually_nhds_iff.mp hb
  refine ⟨R/2,half_pos hR,?_⟩
  intro t ht
  have ht' := ht.1
  refine ⟨?_,(h (y:=t) ?_).le⟩
  · simp only [scaledRadius]
    positivity
  rw [dist_zero_right,Real.norm_of_nonneg ht'.le]
  exact ht.2.trans_lt (half_lt_self hR)

#print axioms weight_pos
#print axioms radius_small

end NonLocalLib.Application.F5.Reduction
