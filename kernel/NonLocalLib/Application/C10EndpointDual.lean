module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10LevelBound
public import Mathlib.MeasureTheory.Integral.MeanInequalities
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

variable {u f : Space n → ℝ} {b c p q : ℝ} {w : Space n → ENNReal}

def weightedDiff (b : ℝ) (u : Space n → ℝ) (w : Space n → ENNReal) (z x : Space n) :=
  ENNReal.ofReal (weight b z) * (‖diff u z x‖ₑ * w x)

def dualMass (q : ℝ) (w : Space n → ENNReal) := (∫⁻ x, w x ^ q) ^ (1/q)

theorem weightedMeas (b : ℝ) (hu : Measurable u) (hw : Measurable w) :
    Measurable (Function.uncurry (weightedDiff b u w)) := by
  unfold Function.uncurry weightedDiff diff weight
  fun_prop

theorem tagWeighted {X : Type} [MeasurableSpace X] (b : ℝ) (hu : Measurable u)
    (hw : Measurable w) {r : X → ℝ} {z x : X → Space n}
    (hr : Measurable r) (hz : Measurable z) (hx : Measurable x) :
    Measurable (fun y => weightedDiff b (tag u (r y)) w (z y) (x y)) := by
  have h := (tagMeas hu hr (hx.add hz)).sub (tagMeas hu hr hx)
  have hk : Measurable (fun y => weight b (z y)) := by unfold weight; fun_prop
  exact hk.ennreal_ofReal.mul (h.eNorm.mul (hw.comp hx))

theorem weightLayers (b : ℝ) (hu : Measurable u) (hw : Measurable w) :
    (∫⁻ x, ∫⁻ z, weightedDiff b u w z x) =
      ∫⁻ r, ∫⁻ z, ∫⁻ x, weightedDiff b (tag u r) w z x := by
  have h (z x : Space n) : weightedDiff b u w z x =
      ∫⁻ r, weightedDiff b (tag u r) w z x := by
    have hm : Measurable (fun r => ‖diff (tag u r) z x‖ₑ) :=
      ((tagMeas hu measurable_id (measurable_const (a:=x+z))).sub
        (tagMeas hu measurable_id (measurable_const (a:=x)))).eNorm
    unfold weightedDiff
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_mul_const _ hm]
    simp only [diff,tagDiff]
  have h₁ (z : Space n) : Measurable (Function.uncurry (fun (x : Space n) (r : ℝ) =>
      weightedDiff b (tag u r) w z x)) :=
    tagWeighted b hu hw measurable_snd measurable_const measurable_fst
  have h₂ : Measurable (Function.uncurry (fun z r => ∫⁻ x, weightedDiff b (tag u r) w z x)) := by
    have hh : Measurable (fun y : (Space n × ℝ) × Space n =>
        weightedDiff b (tag u y.1.2) w y.1.1 y.2) :=
      tagWeighted b hu hw (measurable_snd.comp measurable_fst)
        (measurable_fst.comp measurable_fst) measurable_snd
    exact hh.lintegral_prod_right'
  rw [← lintegral_lintegral_swap (weightedMeas b hu hw).aemeasurable,
    ← lintegral_lintegral_swap h₂.aemeasurable]
  apply lintegral_congr
  intro z
  rw [← lintegral_lintegral_swap (h₁ z).aemeasurable]
  exact lintegral_congr (h z)

theorem holderLayer (b : ℝ) (hp : 0 < p) (hpq : Real.HolderConjugate p q)
    (hw : Measurable w) {E : Set (Space n)} (hE : MeasurableSet E)
    (hf : volume E ≠ ⊤) (z : Space n) :
    (∫⁻ x, weightedDiff b (charField E) w z x) ≤
      ENNReal.ofReal ((cost (charField E) z)^(1/p) * weight b z) * dualMass q w := by
  have hi : Integrable (charField E) :=
    (integrable_indicator_iff hE).mpr (integrableOn_const hf)
  have hm : Measurable (charField E) := measurable_const.indicator hE
  let F := fun x => ‖diff (charField E) z x‖ₑ
  have hF : Measurable F := ((hm.comp (measurable_id.add measurable_const)).sub hm).eNorm
  have he (x) : F x ^ p = F x := by
    by_cases hx : x ∈ E <;> by_cases hx' : x+z ∈ E <;>
      simp [F,diff,charField,hx,hx',ENNReal.zero_rpow_of_pos hp]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hF.aemeasurable hw.aemeasurable
  simp only [he] at h
  have hc : 0 ≤ cost (charField E) z := integral_nonneg (fun _ => norm_nonneg _)
  unfold weightedDiff
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg hc (by positivity : 0 ≤ 1/p),costE (integrable_diff hi _),mul_comm _ (ENNReal.ofReal _),mul_assoc]
  exact mul_le_mul_right h _

theorem integratedLayer [NeZero n] (hp : 0 < p) (hpq : Real.HolderConjugate p q)
    (hw : Measurable w) (hb : 0 < b) (hbc : b < 1/p) (hc : 1/p < 1)
    (he : 1/p-b = ((n:ℝ)-1)*(1-1/p)) {E : Set (Space n)}
    (hE : MeasurableSet E) (hf : volume E ≠ ⊤) (hD : sectionMass (charField E) ≠ ⊤) :
    (∫⁻ z, ∫⁻ x, weightedDiff b (charField E) w z x) ≤
      ENNReal.ofReal (layerConstant n (1/p) b) * sectionMass (charField E) * dualMass q w := by
  refine (lintegral_mono (holderLayer b hp hpq hw hE hf)).trans ?_
  have hm : Measurable (charField E) := measurable_const.indicator hE
  have hm' : Measurable (fun z => cost (charField E) z) := by
    have h : Measurable (fun p : Space n × Space n => ‖diff (charField E) p.1 p.2‖) := by
      unfold diff
      fun_prop
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  rw [lintegral_mul_const _ (by unfold weight; fun_prop)]
  exact mul_le_mul_left (patchContent hb hbc hc he hE hf hD) _

#print axioms integratedLayer

theorem allLayers [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hd : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hp : 0 < p) (hpq : Real.HolderConjugate p q) (hw : Measurable w)
    (hbc : 1-s < 1/p) (hc' : 1/p < 1) (he : 1/p-(1-s) = ((n:ℝ)-1)*(1-1/p)) :
    (∫⁻ x, ∫⁻ z, weightedDiff (1-s) (primitive s f) w z x) ≤
      ENNReal.ofReal (layerConstant n (1/p) (1-s)) *
      ((n:ENNReal) * ENNReal.ofReal (∫ x, ‖grad s f x‖)) * dualMass q w := by
  let u := primitive s f
  have hu := primitiveMeas s hd
  have ht := tagTotal hs hs' hd hc
  have hm := tagSectionsMeas hu
  have hfin := ae_lt_top hm (ne_of_lt (ht.trans_lt (by finiteness)))
  have hl : ∀ᵐ r : ℝ, r ≠ 0 := by simp [ae_iff]
  have hv : ∀ᵐ r, volume (level u r) ≠ ⊤ := by
    filter_upwards [hl] with r hr
    apply ne_of_lt
    apply lt_of_le_of_lt _ (primitiveTail hs hs' hd hc (norm_pos_iff.mpr hr)).lt_top
    apply measure_mono
    intro x hx
    change ‖r‖ ≤ ‖u x‖
    unfold level at hx
    split at hx
    · have h : u x ≤ r := hx
      rw [Real.norm_of_nonpos (by linarith : r ≤ 0)]
      exact (neg_le_neg h).trans (neg_le_abs _)
    · have h : r < u x := hx
      rw [Real.norm_of_nonneg (by linarith : 0 ≤ r)]
      exact h.le.trans (le_abs_self _)
  rw [weightLayers _ hu hw]
  refine le_trans ?_ (mul_le_mul_left (mul_le_mul_right ht _) _)
  rw [← lintegral_const_mul _ hm,← lintegral_mul_const _ (show Measurable (fun r => ENNReal.ofReal (layerConstant n (1/p) (1-s)) * sectionMass (tag (primitive s f) r)) from measurable_const.mul hm)]
  apply lintegral_mono_ae
  filter_upwards [hv,hfin] with r hr he'
  exact integratedLayer hp hpq hw (sub_pos.mpr hs') hbc hc' he (levelMeas hu r) hr he'.ne

#print axioms allLayers

theorem primitiveDual [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hd : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (w : Space n → ENNReal) :
    (∫⁻ x, ‖f x‖ₑ * w x) ≤ ENNReal.ofReal (normalization n (-s) * (1-s)) *
      ∫⁻ x, ∫⁻ z, weightedDiff (1-s) (primitive s f) w z x := by
  have hn := normPos n (by linarith : -1 < -s) (by linarith : -s < 1)
  have hm := primitiveMeas s hd
  let u := primitive s f
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  obtain ⟨hh,hi⟩ := primitiveBound hs hs' hd hc x
  have hJ : Measurable (fun z => jump (1-s) u (x,z)) := by
    have hu : Measurable u := hm
    unfold jump weight
    fun_prop
  have hE (z) : weightedDiff (1-s) u w z x = ENNReal.ofReal (jump (1-s) u (x,z)) * w x := by
    simp only [weightedDiff,diff,jump,ENNReal.ofReal_mul (abs_nonneg _),
      ← ofReal_norm,Real.norm_eq_abs]
    ring
  have h' := ENNReal.ofReal_le_ofReal hh
  rw [ofReal_norm,ENNReal.ofReal_mul (mul_nonneg hn.le (sub_nonneg.mpr hs'.le)),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => by unfold jump weight; positivity)] at h'
  change _ ≤ _ * ∫⁻ z, weightedDiff (1-s) u w z x
  simp_rw [hE]
  rw [lintegral_mul_const _ hJ.ennreal_ofReal,← mul_assoc]
  exact mul_le_mul_left h' _

#print axioms primitiveDual

theorem powerPair (hp : 1 < p) (hpq : Real.HolderConjugate p q)
    (hd : Continuous f) (hc : HasCompactSupport f) (B : ENNReal)
    (h : ∀ w : Space n → ENNReal, Measurable w →
      (∫⁻ x, ‖f x‖ₑ * w x) ≤ B * dualMass q w) :
    eLpNorm f (ENNReal.ofReal p) volume ≤ B := by
  let A := ∫⁻ x, ‖f x‖ₑ ^ p
  have hp' : 0 < p := by linarith
  have he := (ENNReal.ofReal_pos.mpr hp').ne'
  have hm : MemLp f (ENNReal.ofReal p) volume := hd.memLp_of_hasCompactSupport hc
  have hA : A ≠ ⊤ := by
    have ht := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top he ENNReal.ofReal_ne_top hm.eLpNorm_lt_top
    rw [ENNReal.toReal_ofReal hp'.le] at ht
    exact ht.ne
  let W := fun x => ‖f x‖ₑ ^ (p-1)
  have hW : Measurable W := hd.measurable.eNorm.pow_const _
  have h₁ (x) : ‖f x‖ₑ * W x = ‖f x‖ₑ ^ p := by
    unfold W
    have he' := ENNReal.rpow_add_of_nonneg (x:=‖f x‖ₑ) (p-1) 1 (sub_nonneg.mpr hp.le) zero_le_one
    rwa [sub_add_cancel,ENNReal.rpow_one,eq_comm,mul_comm] at he'
  have h₂ (x) : W x ^ q = ‖f x‖ₑ ^ p := by
    have heq := (Real.holderConjugate_iff_eq_conjExponent hp).mp hpq
    rw [show W x = ‖f x‖ₑ ^ (p-1) from rfl,← ENNReal.rpow_mul,
      show (p-1)*q = p by rw [heq]; field_simp]
  have hh := h W hW
  simp only [h₁,dualMass,h₂] at hh
  change A ≤ B * A^(1/q) at hh
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal he ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp'.le]
  change A^(1/p) ≤ B
  by_cases h0 : A = 0
  · rw [h0,ENNReal.zero_rpow_of_pos (by positivity)]
    exact bot_le
  apply (ENNReal.mul_le_mul_iff_left
    (ENNReal.rpow_pos (pos_of_ne_zero h0) hA).ne' (ENNReal.rpow_ne_top_of_ne_zero h0 hA)
    (c:=A^(1/q))).mp
  rw [← ENNReal.rpow_add _ _ h0 hA,one_div,one_div,hpq.inv_add_inv_eq_one,ENNReal.rpow_one]
  simpa only [one_div] using hh

def critical (n : ℕ) (s : ℝ) := (n:ℝ) / ((n:ℝ)-s)
def endpointConstant (n : ℕ) (s : ℝ) :=
  (normalization n (-s) * (1-s)) * layerConstant n (1 / critical n s) (1-s) * (n:ℝ)

theorem criticalBalance (hn : 2 ≤ n) (hs : 0 < s) (hs' : s < 1) :
    1 < critical n s ∧ 1-s < 1 / critical n s ∧ 1 / critical n s < 1 ∧
      1 / critical n s - (1-s) = ((n:ℝ)-1)*(1-1 / critical n s) := by
  have h₂ : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : 0 < (n:ℝ) - s := by linarith
  have h₀ : 0 < (n:ℝ) := by linarith
  unfold critical
  rw [one_div,inv_div]
  refine ⟨(one_lt_div h₁).mpr (by linarith),(lt_div_iff₀ h₀).mpr (by nlinarith),
    (div_lt_one h₀).mpr (by linarith),?_⟩
  field_simp
  ring

theorem endpointSmooth [NeZero n] (hn : 2 ≤ n) (hs : 0 < s) (hs' : s < 1)
    (hd : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    eLpNorm f (ENNReal.ofReal (critical n s)) volume ≤
      ENNReal.ofReal (endpointConstant n s * (∫ x, ‖grad s f x‖)) := by
  let p := critical n s
  let q := p / (p-1)
  obtain ⟨hp,hb,hc',he⟩ := criticalBalance hn hs hs'
  change 1 < p at hp
  have hp' : 0 < p := by linarith
  have hpq : Real.HolderConjugate p q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  apply powerPair hp hpq hd.continuous hc
  intro w hw
  have hN := normPos n (by linarith : -1 < -s) (by linarith : -s < 1)
  have hK := layerConstantPos (n:=n) (sub_pos.mpr hs') hb
  have hh := allLayers hs hs' hd hc hp' hpq hw hb hc' he
  refine (primitiveDual hs hs' hd hc w).trans ((mul_le_mul_right hh _).trans_eq ?_)
  unfold endpointConstant
  have h₀ : 0 < 1-s := by linarith
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
  simp only [p,mul_assoc]

#print axioms endpointSmooth

end Inversion

end NonLocalLib.Application.C10
