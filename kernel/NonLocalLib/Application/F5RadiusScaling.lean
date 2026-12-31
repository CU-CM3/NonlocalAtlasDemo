module

public import NonLocalLib.Application.F5RadialComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, scaling the extension and the energy comparison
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

theorem scale_extension (he : MeasurableSet E) (hr : 0 < r)
    (ht : 0 < t) (x : X) (s : ℝ) :
    extensionAt s (r⁻¹ • E) x t = extensionAt s E (r • x) (r*t) := by
  let v := t⁻¹ • x
  have hv : t • v = x := smul_inv_smul₀ ht.ne' x
  have hv' : (r*t) • v = r • x := by rw [mul_smul,hv]
  have h₁ := extension_ray (measurable_dilate (inv_pos.mpr hr) he) ht v s
  have h₂ := extension_ray he (mul_pos hr ht) v s
  rw [hv,ray_scale s E v (inv_pos.mpr hr),div_inv_eq_mul,mul_comm t] at h₁
  rw [hv'] at h₂
  exact h₁.trans h₂.symm

theorem scale_jet [NeZero n] (hs : 0 < s) (he : MeasurableSet E) {p : Z}
    (hr : 0 < r) (ht : 0 < p.2) (v : Z) :
    vectorForm (gradX s (r⁻¹ • E) p.1 p.2) (gradT s (r⁻¹ • E) p.1 p.2) v =
      r * vectorForm (gradX s E (r • p.1) (r*p.2)) (gradT s E (r • p.1) (r*p.2)) v := by
  have h₁ := lift_jet hs ht (r⁻¹ • E)
  have h₂ := (lift_jet (p:=r • p) hs (mul_pos hr ht) E).comp p
    ((hasFDerivAt_id (𝕜:=ℝ) p).fun_const_smul r)
  have ha := h₂.congr_of_eventuallyEq (f₁:=fun z : Z => extensionAt s (r⁻¹ • E) z.1 z.2)
    ((continuousAt_snd.eventually (lt_mem_nhds ht)).mono
      (fun z hz => scale_extension he hr hz z.1 s))
  rw [h₁.unique ha,ContinuousLinearMap.comp_apply]
  exact map_smul (vectorForm (gradX s E (r • p.1) (r*p.2))
    (gradT s E (r • p.1) (r*p.2))) r v

theorem scale_gradient [NeZero n] (hs : 0 < s) (he : MeasurableSet E)
    (hr : 0 < r) (ht : 0 < t) (x : X) :
    gradientSize s (r⁻¹ • E) x t = r^2 * gradientSize s E (r • x) (r*t) := by
  have hh := scale_jet (p:=(x,t)) hs he hr ht
  have h₁ : gradX s (r⁻¹ • E) x t = r • gradX s E (r • x) (r*t) := by
    apply ext_inner_right ℝ
    intro y
    simpa [vector_apply,real_inner_smul_left] using hh (y,0)
  have h₂ : gradT s (r⁻¹ • E) x t = r * gradT s E (r • x) (r*t) := by
    simpa [vector_apply] using hh (0,1)
  rw [gradientSize,gradientSize,h₁,h₂,norm_smul_of_nonneg hr.le,mul_pow,mul_pow,mul_add]

#print axioms scale_extension
#print axioms scale_jet
#print axioms scale_gradient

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

theorem ball_finite_at [NeZero n] (hs : 0 < s) (hs' : s < 1) (hr : 0 < R) :
    perimeter s (ball (0:X) R) (ball 0 R) ≠ ∞ := by
  rw [← dilate_unit hr,perimeter_dilate hr s measurableSet_ball measurableSet_ball]
  exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lt_top_iff_ne_top.mpr (finite_ball hs hs' le_rfl))).ne

theorem ball_minimum [NeZero n] (hs : 0 < s) (hs' : s < 1) (hr : 0 < R)
    (he : MeasurableSet E)
    (h : IsMinOn (perimeter s (ball 0 R)) (admissible (ball 0 R) E) E) :
    Minimal s (ball 0 R) E := by
  let U := ball (0:X) R
  have hf : E \ U ∈ admissible U E :=
    ⟨he.diff measurableSet_ball,fun _ hx => by simp [hx]⟩
  exact ⟨ne_top_of_le_ne_top (ball_finite_at hs hs' hr)
    ((h hf).trans (outside s U E)),h⟩

theorem ball_rescale (he : MeasurableSet E) (hm : Minimal s (ball 0 R) E)
    (hr : 0 < r) (hb : r ≤ R) :
    Minimal s (ball 0 1) (r⁻¹ • E) := by
  have h := dilate_min (inv_pos.mpr hr) measurableSet_ball he
    (shrink measurableSet_ball he hm (ball_subset_ball hb))
  rwa [dilate_ball (inv_pos.mpr hr),smul_zero,inv_mul_cancel₀ hr.ne'] at h

#print axioms ball_finite_at
#print axioms ball_minimum
#print axioms ball_rescale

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

/-- Density on the positive half-ball, momentarily including the
outer sphere as in the radial comparison. -/
def plate (s : ℝ) (E : Set X) (r : ℝ) (p : Z) :=
  if 0 < p.2 ∧ shell p ≤ r then weightDensity s E p.1 p.2 else 0

theorem plate_meas (s : ℝ) (E : Set X) (r : ℝ) : Measurable (plate s E r) :=
  Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le (shell_cont n).measurable measurable_const))
      (density_meas E s) measurable_const

theorem plate_nonneg (s : ℝ) (E : Set X) (r : ℝ) (p : Z) : 0 ≤ plate s E r p := by
  rw [plate]
  split
  next h =>
    have := h.1
    unfold weightDensity gradientSize
    positivity
  exact le_rfl

theorem plate_scale [NeZero n] (hs : 0 < s) (he : MeasurableSet E)
    (hr : 0 < r) (p : Z) :
    r^(1-s) * upperOld s (r⁻¹ • E) p = r^2 * plate s E r (r • p) := by
  have h : (0 < (r • p).2 ∧ shell (r • p) ≤ r) ↔ upperUnit p := by
    rw [shell_scales p hr.le,upperUnit]
    change (0 < r * p.2 ∧ r * shell p ≤ r) ↔ _
    exact and_congr (mul_pos_iff_of_pos_left hr) (mul_le_iff_le_one_right hr)
  by_cases hh : upperUnit p
  · rw [plate,upperOld,ite_eq_left hh,ite_eq_left (h.mpr hh)]
    change r^(1-s) * weightDensity s (r⁻¹ • E) p.1 p.2 =
      r^2 * weightDensity s E (r • p.1) (r*p.2)
    rw [weightDensity,weightDensity,scale_gradient hs he hr hh.1,Real.mul_rpow hr.le hh.1.le]
    ring
  simp only [plate,upperOld,ite_eq_right hh,ite_eq_right (mt h.mp hh),mul_zero]

theorem plate_gain_scale [NeZero n] (hs : 0 < s) (he : MeasurableSet E)
    (hr : 0 < r) (k : ℝ) (p : Z) :
    r^(1-s) * (gain (dimWeight n s) k (shell p ^ k) * upperOld s (r⁻¹ • E) p) =
    r^2 * (gain (dimWeight n s) k ((shell (r • p) / r)^k) * plate s E r (r • p)) := by
  rw [mul_left_comm,mul_left_comm (r^2),plate_scale hs he hr,shell_scales p hr.le,
    mul_div_cancel_left₀ _ hr.ne']

#print axioms plate_meas
#print axioms plate_nonneg
#print axioms plate_scale
#print axioms plate_gain_scale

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

theorem radius_gain [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (he : MeasurableSet E) (hm : Minimal s (ball 0 R) E) (hk : 0 < k)
    (hr : 0 < r) (hb : r ≤ R) :
    (∫ p, plate s E r p ∂πx) ≤
      ∫ p, gain (dimWeight n s) k ((shell p / r)^k) * plate s E r p ∂πx := by
  have h := unit_gain hs hs' (measurable_dilate (inv_pos.mpr hr) he)
    (ball_rescale he hm hr hb) hk
  have hh := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hr.le (1-s))
  rw [← integral_const_mul,← integral_const_mul] at hh
  have hc : (∫ p : Z, r^2 * plate s E r (r • p) ∂πx) ≤ ∫ p : Z, r^2 *
      (gain (dimWeight n s) k ((shell (r • p) / r)^k) * plate s E r (r • p)) ∂πx := by
    simpa only [plate_gain_scale hs he hr,plate_scale hs he hr] using hh
  rw [integral_const_mul,integral_const_mul] at hc
  have hi := le_of_mul_le_mul_left hc (sq_pos_of_pos hr)
  rw [Measure.integral_comp_smul πx (plate s E r) r,
    Measure.integral_comp_smul πx (fun p : Z =>
      gain (dimWeight n s) k ((shell p / r)^k) * plate s E r p) r,
    smul_eq_mul,smul_eq_mul] at hi
  exact le_of_mul_le_mul_left hi (by positivity)

theorem plate_integrable [NeZero n] (hs : 0 < s)
    (he : MeasurableSet E) (hf : perimeter s (ball 0 R) E ≠ ∞) :
    Integrable (plate s E R) πx := by
  refine ⟨(plate_meas s E R).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (plate_nonneg s E R)),
    lintegral_prod _ (plate_meas s E R).ennreal_ofReal.aemeasurable]
  have hi := column_finite_on hs he measurableSet_ball hf
  rw [← lintegral_indicator measurableSet_ball] at hi
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hi
  dsimp only
  have hr (t : ℝ) (ht : 0 < t) (hz : shell (x,t) ≤ R) : x ∈ ball (0:X) R := by
    rw [mem_ball,dist_zero_right]
    have hh := shell_sq (x,t)
    simp only at hh
    refine lt_of_lt_of_le ?_ hz
    nlinarith [sq_pos_of_pos ht,norm_nonneg x,shell_nn (x,t)]
  by_cases hx : x ∈ ball (0:X) R
  · rw [indicator_of_mem hx,← lintegral_indicator measurableSet_Ioi]
    apply lintegral_mono
    intro t
    dsimp only
    by_cases ha : 0 < t ∧ shell (x,t) ≤ R
    · rw [plate,ite_eq_left ha,indicator_of_mem (mem_Ioi.mpr ha.1)]
    rw [plate,ite_eq_right ha,ENNReal.ofReal_zero]
    exact bot_le
  have hz (t : ℝ) : ¬ (0 < t ∧ shell (x,t) ≤ R) := fun h => hx (hr t h.1 h.2)
  simp [plate,hz,hx]

#print axioms radius_gain
#print axioms plate_integrable

end NonLocalLib.Application.F5.Reduction
