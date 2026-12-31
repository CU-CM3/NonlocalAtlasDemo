module

public import NonLocalLib.Application.F5LocalTraces
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, integrability at positive heights and radial control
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

/-- Positive height forces the base point strictly inside the unit
ball. No integrability on a larger ball is assumed. -/
theorem strict_inside [NeZero n] (hs' : s < 1) {p : Z} (h : insideUnit s p) :
    p.2 • p.1 ∈ ball (0:X) 1 := by
  have hk := weight_pos (n:=n) hs'
  have h₁ : p.2^2 + ‖p.2 • p.1‖^2 ≤ 1 := by
    by_contra! hb
    exact (not_lt.mpr h.2) (Real.one_lt_rpow hb (half_pos hk))
  rw [mem_ball,dist_zero_right]
  nlinarith [sq_pos_of_pos h.1]

theorem unit_section [NeZero n] (hs' : s < 1) (E : Set X) (ht : 0 < t) :
    (∫⁻ v, ENNReal.ofReal (rayTotal s E (v,t))) ≤
      ∫⁻ x in ball (0:X) 1, ENNReal.ofReal (weightDensity s E x t) := by
  rw [← lintegral_indicator measurableSet_ball,haar_subst vol ht
      ((ball (0:X) 1).indicator (fun x => ENNReal.ofReal (weightDensity s E x t))),
    show Module.finrank ℝ X = n by simp [Space],
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro v
  change ENNReal.ofReal (rayTotal s E (v,t)) ≤ _
  dsimp only
  by_cases h : insideUnit s (v,t)
  · rw [indicator_of_mem (strict_inside hs' h),rayTotal,ite_eq_left h]
    exact le_of_eq (ENNReal.ofReal_mul (by exact pow_nonneg ht.le n))
  rw [rayTotal,ite_eq_right h,ENNReal.ofReal_zero]
  exact bot_le

theorem column_finite_on [NeZero n] (hs : 0 < s)
    (he : MeasurableSet E) (hb : MeasurableSet B) (hfin : perimeter s B E ≠ ∞) :
    (∫⁻ x in B, ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (weightDensity s E x t)) < ∞ := by
  have hf : energyFactor n s < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (column_finite n hs)
  have h : (∫⁻ x, energyFactor n s * field s B E x ∂vol) < ∞ := by
    rw [lintegral_const_mul' _ _ hf.ne,(pair_field s hb he).2]
    exact ENNReal.mul_lt_top hf (lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mpr ⟨hfin,hfin⟩))
  refine lt_of_le_of_lt (le_trans (setLIntegral_mono' hb ?_) (setLIntegral_le_lintegral B _)) h
  intro x hx
  exact (column_energy hs he x).trans (mul_le_mul_right (opposite_le_field he hx s) _)

theorem unit_integrable [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (he : MeasurableSet E) (hm : perimeter s (ball 0 1) E ≠ ∞) : Integrable (rayTotal s E) πx := by
  refine ⟨(total_meas E s).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (total_pos E s)),
    lintegral_prod_symm _ (total_meas E s).ennreal_ofReal.aemeasurable]
  have h := column_finite_on hs he measurableSet_ball hm
  have hm' : Measurable (Function.uncurry fun x : X => fun t : ℝ =>
      ENNReal.ofReal (weightDensity s E x t)) := (density_meas E s).ennreal_ofReal
  rw [lintegral_lintegral_swap hm'.aemeasurable,← lintegral_indicator measurableSet_Ioi] at h
  refine lt_of_le_of_lt (lintegral_mono ?_) h
  intro t
  by_cases ht : 0 < t
  · rw [indicator_of_mem (mem_Ioi.mpr ht)]
    exact unit_section hs' E ht
  simp [rayTotal,insideUnit,ht]

#print axioms strict_inside
#print axioms unit_section
#print axioms column_finite_on
#print axioms unit_integrable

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

theorem energy_chart [NeZero n] (hs' : s < 1)
    (hi : Integrable (rayTotal s E) πx) :
    Integrable (upperOld s E) πx ∧ (∫ p, upperOld s E p ∂πx) =
      ∫ p, rayTotal s E p ∂πx := by
  apply move_mass (upper_old s E).1 (upper_old s E).2 hi (total_pos E s)
  rw [chart_mass (upper_old s E).1 (fun p ht => by simp [upperOld,upperUnit,not_lt.mpr ht]),
    mass_section (total_meas E s) (fun p ht => by simp [rayTotal,insideUnit,not_lt.mpr ht])]
  apply lintegral_congr
  intro v
  apply setLIntegral_congr_fun measurableSet_Ioi
  exact fun t _ => congrArg ENNReal.ofReal (chart_old hs' E v t)

theorem cost_integrable [NeZero n] (hs : 0 < s) (he : MeasurableSet E)
    (hi : Integrable (rayTotal s E) πx) (hd : 0 < δ) :
    Measurable (compressionCost s E δ) ∧ Integrable (compressionCost s E δ) πx ∧
    (∀ p, 0 ≤ compressionCost s E δ p) ∧ (∀ p, p.2 ≤ 0 → compressionCost s E δ p = 0) := by
  have h₀ := radius_meas n s
  have h₁ := normal_meas hs he
  have h₂ := total_meas E s
  have hp : Measurable (compressionCost s E δ) := by
    unfold compressionCost pulledCost angular strain change
    fun_prop
  have h (p : Z) := radial_drop hd (show 0 ≤ scaledRadius s p by unfold scaledRadius; positivity)
    (normal_control hs he p) (normal_pos s E p)
  refine ⟨hp,?_,fun p => (h p).1,?_⟩
  · exact (hi.const_mul (1+δ)).mono_nonneg hp.aestronglyMeasurable
      (ae_of_all _ fun p => (h p).1)
      (ae_of_all _ fun p => (le_add_of_nonneg_right (mul_nonneg
        (by positivity : 0 ≤ δ/32) (h p).2.1)).trans (h p).2.2)
  intro p ht
  simp [compressionCost,pulledCost,rayTotal,rayNormal,insideUnit,not_lt.mpr ht]

theorem cost_chart [NeZero n] (hs : 0 < s) (hs' : s < 1) (he : MeasurableSet E)
    (hi : Integrable (rayTotal s E) πx) (hd : 0 < δ) :
    let U := upperNew s (dimWeight n s) δ E
    Integrable U πx ∧ (∫ p, U p ∂πx) = ∫ p, compressionCost s E δ p ∂πx := by
  have hk := weight_pos (n:=n) hs'
  obtain ⟨hm₁,hi,hp,hz⟩ := cost_integrable hs he hi hd
  obtain ⟨hu,hq⟩ := upper_new hk hd s E
  apply move_mass hu hq hi hp
  rw [chart_mass hu (fun p ht => by simp [upperNew,upperUnit,not_lt.mpr ht]),
    mass_section hm₁ hz]
  apply lintegral_congr
  intro v
  rw [integrate_along hk hd v]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact (ENNReal.ofReal_mul (ray_height_pos hk hd v ht).2.le).symm.trans
    (congrArg ENNReal.ofReal (chart_value hs hs' he hd v ht))

#print axioms energy_chart
#print axioms cost_integrable
#print axioms cost_chart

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

/-- Radial compression follows from local minimality. -/
theorem unit_compression [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (he : MeasurableSet E) (hm : Minimal s (ball 0 1) E) : compressible s E := by
  intro δ hd
  have hk := weight_pos (n:=n) hs'
  have hf := unit_integrable hs hs' he hm.1
  obtain ⟨hi,h₁⟩ := energy_chart hs' hf
  obtain ⟨hj,h₂⟩ := cost_chart hs hs' he hf hd
  have hc := upper_change hs hk hd E
  have h : Integrable (changeAt s E ((deformed hs hk hd E).difference (lifted hs E))) πx := by
    rw [hc]
    exact hj.sub hi
  have ht := change_on_ball hs hs' hk hd he hm h
  rw [hc,integral_sub hj hi,h₁,h₂] at ht
  exact sub_nonneg.mp ht

theorem unit_ray_energy [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (he : MeasurableSet E) (hm : Minimal s (ball 0 1) E) :
    rayEnergy s E := by
  have h : Comparisons πx (scaledRadius s) (rayTotal s E) (rayNormal s E) :=
    ⟨radius_meas n s,total_meas E s,normal_meas hs he,
      fun p => by unfold scaledRadius; positivity,normal_pos s E,
      normal_control hs he,unit_integrable hs hs' he hm.1,unit_compression hs hs' he hm⟩
  filter_upwards [h.normal_int.prod_right_ae] with w hw
  obtain ⟨R,hR,h₁⟩ := radius_small hs' w
  have hp : 0 < radialUnit s w := by unfold radialUnit; positivity
  refine ⟨R,hR,(hw.mul_const (radialUnit s w)).integrableOn.congr_fun ?_ measurableSet_Ioc⟩
  intro t ht
  have ht' : insideUnit s (w,t) := ⟨ht.1,(h₁ t ht).2.trans (by norm_num)⟩
  dsimp only
  rw [ite_eq_left (h₁ t ht),rayNormal,ite_eq_left ht',normalPart,
    ite_eq_left ht.1,div_mul_cancel₀ _ hp.ne']

#print axioms unit_compression
#print axioms unit_ray_energy

end NonLocalLib.Application.F5.Reduction
