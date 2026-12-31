module

public import NonLocalLib.Application.F5SmoothComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, the limit at an open hemisphere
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

variable {m z : ℝ}

def exponentAt (i : ℕ) := ((i+1:ℕ):ℝ)
def flatCut (m k q : ℝ) := (1 - factor m k q) / (m/k)

theorem exponent_pos (i : ℕ) : 0 < exponentAt i := by unfold exponentAt; positivity

theorem cut_log (hm : 0 < m) (hk : 0 < k) (hq : 0 ≤ q) :
    factor m k q * -Real.log (strain 1 q) ≤ flatCut m k q ∧
      flatCut m k q ≤ -Real.log (strain 1 q) := by
  have ha := div_pos hm hk
  have hf := (factor_limits hm hk hq).1
  have hh : Real.log (factor m k q) = (m/k) * Real.log (strain 1 q) :=
    Real.log_rpow (strain_pos zero_lt_one hq) _
  have h₁ := Real.log_le_sub_one_of_pos hf
  have h₂ := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hf) hf.le
  rw [hh] at h₁ h₂
  rw [mul_sub,mul_one,mul_inv_cancel₀ hf.ne'] at h₂
  rw [flatCut,le_div_iff₀ ha,div_le_iff₀ ha]
  constructor <;> linarith only [h₁,h₂]

theorem cut_range (hm : 0 < m) (hk : 0 < k) (hq : 0 ≤ q) :
    0 ≤ flatCut m k q ∧ flatCut m k q ≤ Real.log 2 := by
  have h := (strain_bounds zero_lt_one hq).1
  have hh := Real.log_le_log (by norm_num : (0:ℝ) < 1/2) h
  rw [one_div,Real.log_inv] at hh
  exact ⟨div_nonneg (sub_nonneg.mpr (factor_limits hm hk hq).2) (div_pos hm hk).le,
    (cut_log hm hk hq).2.trans (by linarith)⟩

theorem exponent_limit : Tendsto exponentAt atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)

theorem sharp_inside (hm : 0 < m) (hz : 0 ≤ z) (h : z < 1) :
    Tendsto (fun i => flatCut m (exponentAt i) (z ^ exponentAt i)) atTop
      (𝓝 (Real.log 2)) := by
  have hu : Tendsto (fun i => z ^ exponentAt i) atTop (𝓝 0) := by
    simp only [exponentAt,Real.rpow_natCast]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one hz h).comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto (fun i => strain 1 (z ^ exponentAt i)) atTop (𝓝 (1/2)) := by
    have h₀ : strain 1 0 = 1/2 := by norm_num [strain]
    rw [← h₀]
    exact (strain_deriv zero_lt_one le_rfl).continuousAt.tendsto.comp hu
  have hv : Tendsto (fun i => -Real.log (strain 1 (z ^ exponentAt i))) atTop
      (𝓝 (Real.log 2)) := by
    simpa only [one_div,Real.log_inv,neg_neg] using (ht.log (by norm_num)).neg
  have hf : Tendsto (fun i => factor m (exponentAt i) (z ^ exponentAt i)) atTop
      (𝓝 1) := by
    simpa only [Real.rpow_zero,factor] using ht.rpow
      (exponent_limit.const_div_atTop m) (Or.inl (by norm_num))
  have hbounds (i : ℕ) := cut_log hm (exponent_pos i) (Real.rpow_nonneg hz (exponentAt i))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ hv (fun i => (hbounds i).1)
    (fun i => (hbounds i).2)
  simpa only [one_mul] using hf.mul hv

#print axioms exponent_pos
#print axioms cut_log
#print axioms cut_range
#print axioms exponent_limit
#print axioms sharp_inside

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

variable {z m : ℝ}

theorem sharp_value (hm : 0 < m) (hz : 0 ≤ z) (hr : 0 < r) :
    Tendsto (fun i => flatCut m (exponentAt i) ((z/r) ^ exponentAt i))
      atTop (𝓝 (if z < r then Real.log 2 else 0)) := by
  by_cases h : z < r
  · rw [ite_eq_left h]
    exact sharp_inside hm (div_nonneg hz hr.le) ((div_lt_one hr).mpr h)
  rw [ite_eq_right h]
  apply tendsto_const_nhds.congr'
  filter_upwards with i
  have hg := Real.one_le_rpow ((one_le_div hr).mpr (le_of_not_gt h)) (exponent_pos i).le
  simp [flatCut,(gain_exterior hg m (exponentAt i)).1]

def openMass (s : ℝ) (E : Set X) (r : ℝ) :=
  ∫ p : Z, (if 0 < p.2 ∧ shell p < r then weightDensity s E p.1 p.2 else 0) ∂πx

def meansAt (m s : ℝ) (E : Set X) (r R : ℝ) (i : ℕ) (p : Z) :=
  flatCut m (exponentAt i) ((shell p/r)^exponentAt i) * plate s E R p

theorem means_limit (hm : 0 < m) (hr : 0 < r) (hb : r < R)
    (hi : Integrable (plate s E R) πx) :
    Tendsto (fun i => ∫ p, meansAt m s E r R i p ∂πx)
      atTop (𝓝 (Real.log 2 * openMass s E r)) := by
  have h₁ (i : ℕ) : Measurable (meansAt m s E r R i) := by
    have h := (shell_cont n).measurable
    have hv := plate_meas s E R
    unfold meansAt flatCut factor strain
    fun_prop
  have h₂ (i : ℕ) (p : Z) :
      ‖meansAt m s E r R i p‖ ≤ Real.log 2 * plate s E R p := by
    obtain ⟨ha,hb⟩ := cut_range hm (exponent_pos i) (Real.rpow_nonneg
      (div_nonneg (shell_nn p) hr.le) (exponentAt i))
    rw [meansAt,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ha (plate_nonneg _ _ _ _))]
    exact mul_le_mul_of_nonneg_right hb (plate_nonneg _ _ _ _)
  rw [openMass,← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun p => Real.log 2 * plate s E R p)
    (Eventually.of_forall fun i => (h₁ i).aestronglyMeasurable)
    (Eventually.of_forall fun i => ae_of_all _ (h₂ i)) (hi.const_mul (Real.log 2)) (ae_of_all _ fun p => ?_)
  have h := (sharp_value hm (shell_nn p) hr).mul_const (plate s E R p)
  by_cases hz : shell p < r
  · simpa only [meansAt,plate,hz,(hz.trans hb).le,ite_true,and_true] using h
  simpa only [meansAt,hz,ite_false,and_false,mul_zero,zero_mul] using h

#print axioms sharp_value
#print axioms means_limit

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

theorem means_normalized [NeZero n] (hs' : s < 1) (hr : 0 < r) (hb : r < R)
    (hi : Integrable (plate s E R) πx) :
    let m := dimWeight n s
    Tendsto (fun i => (exponentAt i / m) * smoothed s E R (exponentAt i) r)
      atTop (𝓝 (Real.log 2 * (openMass s E r / r^m))) := by
  intro m
  have h := (means_limit (weight_pos (n:=n) hs') hr hb hi).div_const (r^m)
  rw [← mul_div_assoc]
  refine h.congr (fun i => ?_)
  dsimp only [smoothed,m]
  rw [← integral_div,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  unfold meansAt flatCut smoothCut
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

/-- Passage to the open half-ball uses bounded convergence. No
assumption on the differentiability in radius of the sharp integral
is needed. -/
theorem sharp_mono [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (he : MeasurableSet E) (hm : Minimal s (ball 0 R) E) :
    MonotoneOn (fun r => openMass s E r / r^(dimWeight n s)) (Ioo 0 R) := by
  have hi := plate_integrable hs he hm.1
  have hw := weight_pos (n:=n) hs'
  intro a ha b hb hab
  have h₁ := means_normalized hs' ha.1 ha.2 hi
  have h₂ := means_normalized hs' hb.1 hb.2 hi
  apply le_of_mul_le_mul_left _ (Real.log_pos (by norm_num : (1:ℝ) < 2))
  exact le_of_tendsto_of_tendsto h₁ h₂ (Eventually.of_forall fun i =>
    mul_le_mul_of_nonneg_left (smoothed_mono hs hs' he hm (exponent_pos i) ha hb hab)
      (div_pos (exponent_pos i) hw).le)

#print axioms means_normalized
#print axioms sharp_mono

end NonLocalLib.Application.F5.Reduction
