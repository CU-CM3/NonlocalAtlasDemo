module

public import NonLocalLib.Application.F5LocalRays
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, a one-parameter family of weighted comparisons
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

/-- Tangential factor when the deformation exponent k is independent
of the homogeneity m of the energy. Throughout the profile parameter
δ is fixed to one. -/
def factor (m k q : ℝ) := strain 1 q ^ (m/k)
def gain (m k q : ℝ) := factor m k q * (angular 1 q / strain 1 q)

variable {m : ℝ}

theorem factor_limits (hm : 0 < m) (hk : 0 < k) (hq : 0 ≤ q) :
    0 < factor m k q ∧ factor m k q ≤ 1 := by
  obtain ⟨hl,hu,_⟩ := strain_bounds zero_lt_one hq
  have h : strain 1 q ≤ 1 := sub_le_self _ (by positivity)
  exact ⟨Real.rpow_pos_of_pos (strain_pos zero_lt_one hq) _,
    Real.rpow_le_one (by linarith) h (div_pos hm hk).le⟩

theorem gain_bounds (hm : 0 < m) (hk : 0 < k) (hq : 0 ≤ q) :
    0 ≤ gain m k q ∧ gain m k q ≤ 4 := by
  obtain ⟨hl,hg,hu⟩ := strain_bounds zero_lt_one hq
  obtain ⟨hf,hf'⟩ := factor_limits hm hk hq
  have hh := strain_pos zero_lt_one hq
  have hn := div_nonneg (hh.le.trans hg) hh.le
  exact ⟨mul_nonneg hf.le hn,(mul_le_of_le_one_left hn hf').trans
    ((div_le_iff₀ hh).mpr (by linarith))⟩

theorem gain_exterior (h : 1 ≤ q) (m k : ℝ) :
    factor m k q = 1 ∧ gain m k q = 1 := by
  obtain ⟨h₁,_,h₂⟩ := strain_zero (δ:=1) h
  simp [gain,factor,h₁,h₂]

theorem gain_meas (m k : ℝ) : Measurable (gain m k) := by
  unfold gain factor angular strain change
  fun_prop

theorem ratio_le (hq : 0 ≤ q) : ratioR 1 q ^ 2 ≤ 1 := by
  have h₁ := strain_pos zero_lt_one hq
  have h₂ := angular_pos zero_lt_one hq
  have h₃ := (strain_bounds zero_lt_one hq).2.1
  have hlo := div_pos h₁ h₂
  have hhi := (div_le_one h₂).mpr h₃
  simpa [ratioR] using pow_le_pow_left₀ hlo.le hhi 2

#print axioms factor_limits
#print axioms gain_bounds
#print axioms gain_exterior
#print axioms gain_meas
#print axioms ratio_le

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

theorem stretch_factor {k : ℝ} (hr : 0 ≤ r) (m : ℝ) :
    stretch k 1 r ^ m = factor m k (r^k) := by
  rw [factor,stretch,← Real.rpow_mul (strain_pos zero_lt_one
    (Real.rpow_nonneg hr k)).le,div_eq_inv_mul]

theorem variable_jacobian (ht : 0 < t) (hr : 0 ≤ r) (n : ℕ)
    (hk : 0 < k) (s : ℝ) :
    let L := stretch k 1 r
    speedR k 1 r * ((t*L)^n * (t*L)^(1-s)) * (L⁻¹)^2 =
      gain (dimWeight n s) k (r^k) * (t^n * t^(1-s)) := by
  have hl := stretch_pos hk zero_lt_one hr
  dsimp only
  rw [mul_pow,Real.mul_rpow ht.le hl.le,mul_mul_mul_comm (t^n),
    jacobi_power hl s n,stretch_factor hr,speedR,gain]
  have h₀ := strain_pos zero_lt_one (Real.rpow_nonneg hr k)
  field_simp

theorem cost_along (hk : 0 < k) (s : ℝ) (E : Set X) (v : X) (ht : 0 < t) :
    alongD k 1 v t * costChart (upperNew s k 1 E) v (along k 1 v t) ≤
    costChart (fun p => gain (dimWeight n s) k (shell p ^ k) * upperOld s E p) v t := by
  have hm := (ray_height_pos hk zero_lt_one v ht).1
  have h : upperUnit (rayChart (v,along k 1 v t)) ↔ upperUnit (rayChart (v,t)) := by
    have hh : shell (rayChart (v,along k 1 v t)) ≤ 1 ↔ shell (rayChart (v,t)) ≤ 1 := by
      rw [moved_chart,forward_ball hk zero_lt_one]
    exact ⟨fun h₀ => ⟨ht,hh.mp h₀.2⟩,fun h₀ => ⟨hm,hh.mpr h₀.2⟩⟩
  rw [costChart,upperNew,costChart,upperOld]
  by_cases hb : upperUnit (rayChart (v,t))
  · rw [ite_eq_left (h.mpr hb),ite_eq_left hb]
    change alongD k 1 v t * ((along k 1 v t)^n * ((along k 1 v t)^(1-s) *
      sqZ (changedGrad s k 1 E (rayChart (v,along k 1 v t))))) ≤
      t^n * (gain (dimWeight n s) k (shell (rayChart (v,t))^k) *
        weightDensity s E (t • v) t)
    rw [moved_chart,grad_transport hk zero_lt_one,alongD,along,
      ← mul_assoc _ _ ((stretch _ _ _)⁻¹ ^ 2 * _),
      ← mul_assoc _ _ ((stretch _ _ _)⁻¹ ^ 2 * _),← mul_assoc,variable_jacobian ht
        (shell_nn _) n hk,weightDensity]
    have hq := Real.rpow_nonneg (shell_nn (rayChart (v,t))) k
    have hg : 0 ≤ gain (dimWeight n s) k (shell (rayChart (v,t)) ^ k) := by
      unfold gain factor
      exact mul_nonneg (Real.rpow_nonneg (strain_pos zero_lt_one hq).le _)
        (div_nonneg (angular_pos zero_lt_one hq).le (strain_pos zero_lt_one hq).le)
    conv_rhs => rw [mul_left_comm (t^n),← mul_assoc (t^n),← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hg (by positivity))
    apply add_le_of_nonpos_right
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ratio_le hq)) (by positivity)
  rw [ite_eq_right (mt h.mp hb),ite_eq_right hb]
  simp

#print axioms stretch_factor
#print axioms variable_jacobian
#print axioms cost_along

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

theorem upper_estimate {U V : Z → ℝ} (hu : Measurable U) (hp : ∀ p, 0 ≤ U p)
    (hv : Integrable V πx) (hq : ∀ p, 0 ≤ V p) (h : massOf U ≤ massOf V) :
    Integrable U πx ∧ (∫ p, U p ∂πx) ≤ ∫ p, V p ∂πx := by
  have hf := (hasFiniteIntegral_iff_ofReal (ae_of_all _ hq)).mp hv.hasFiniteIntegral
  have hi : Integrable U πx :=
    ⟨hu.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ hp)).mpr
      (h.trans_lt hf)⟩
  refine ⟨hi,?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hq)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp),
    ofReal_integral_eq_lintegral_ofReal hv (ae_of_all _ hq)]
  exact h

theorem gain_cost [NeZero n] (hs' : s < 1) (hk : 0 < k)
    (hi : Integrable (upperOld s E) πx) :
    Integrable (upperNew s k 1 E) πx ∧ (∫ p, upperNew s k 1 E p ∂πx) ≤
      ∫ p, gain (dimWeight n s) k (shell p ^ k) * upperOld s E p ∂πx := by
  obtain ⟨hn,hq⟩ := upper_new hk zero_lt_one s E
  obtain ⟨hm,hp⟩ := upper_old s E
  let V := fun p : Z => gain (dimWeight n s) k (shell p ^ k) * upperOld s E p
  have hv : Measurable V := ((gain_meas _ _).comp ((shell_cont n).measurable.pow_const k)).mul hm
  have hb (p : Z) := gain_bounds (weight_pos (n:=n) hs') hk
    (Real.rpow_nonneg (shell_nn p) k)
  have hv₀ : ∀ p, 0 ≤ V p := fun p => mul_nonneg (hb p).1 (hp p)
  have hv' : Integrable V πx := (hi.const_mul 4).mono_nonneg hv.aestronglyMeasurable
    (ae_of_all _ hv₀) (ae_of_all _ fun p => mul_le_mul_of_nonneg_right (hb p).2 (hp p))
  refine upper_estimate hn hq hv' hv₀ ?_
  rw [chart_mass hn (fun p ht => by simp [upperNew,upperUnit,not_lt.mpr ht]),
    chart_mass hv (fun p ht => by simp [V,upperOld,upperUnit,not_lt.mpr ht])]
  apply lintegral_mono
  intro v
  dsimp only
  rw [integrate_along hk zero_lt_one v]
  apply setLIntegral_mono' measurableSet_Ioi
  intro t ht
  rw [← ENNReal.ofReal_mul (ray_height_pos hk zero_lt_one v ht).2.le]
  exact ENNReal.ofReal_le_ofReal (cost_along hk s E v ht)

/-- Weighted comparison in the unit half-ball for every exponent k. -/
theorem unit_gain [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (he : MeasurableSet E) (hm : Minimal s (ball 0 1) E) (hk : 0 < k) :
    (∫ p, upperOld s E p ∂πx) ≤
      ∫ p, gain (dimWeight n s) k (shell p ^ k) * upperOld s E p ∂πx := by
  have hi := (energy_chart hs' (unit_integrable hs hs' he hm.1)).1
  obtain ⟨hj,h₂⟩ := gain_cost hs' hk hi
  have hc := upper_change hs hk zero_lt_one E
  have h : Integrable (changeAt s E ((deformed hs hk zero_lt_one E).difference
      (lifted hs E))) πx := by
    rw [hc]
    exact hj.sub hi
  have ht := change_on_ball hs hs' hk zero_lt_one he hm h
  rw [hc,integral_sub hj hi] at ht
  exact (sub_nonneg.mp ht).trans h₂

#print axioms upper_estimate
#print axioms gain_cost
#print axioms unit_gain

end NonLocalLib.Application.F5.Reduction
