module

public import NonLocalLib.Application.F1
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace NNReal ENNReal

noncomputable section

namespace NonLocalLib.Application.F1

/-- Characteristic function of an interval anchored at the left face. -/
def intervalStep (a : ℝ) := (Ioc 0 a).indicator (fun _ => (1:ℝ))

theorem stepDeviation {a s : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2)
    (hs : 0 < s) (hs' : s < 1) :
    (∫ x in Ioc 0 1, |intervalStep a x - ∫ t in Ioc 0 1, intervalStep a t| ^
       (1/(1-s):ℝ)) ^ (1-s) ≤ 2 * a^(1-s) := by
  have hm : ∫ t in Ioc 0 1, intervalStep a t = a := by
    rw [intervalStep, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc le_rfl (by linarith)), setIntegral_const,
      Real.volume_real_Ioc, sub_zero, max_eq_left ha.le, smul_eq_mul, mul_one]
  rw [hm]
  have hq : 1 ≤ 1/(1-s) := (le_div_iff₀ (by linarith : 0 < 1-s)).mpr (by linarith)
  have hi : IntegrableOn (intervalStep a) (Ioc 0 1) :=
    (integrableOn_const (by finiteness)).indicator measurableSet_Ioc
  have hc : IntegrableOn (fun _ => a) (Ioc (0:ℝ) 1) := integrableOn_const
  have h : ∫ x in Ioc 0 1, |intervalStep a x - a| ^ (1/(1-s):ℝ) ≤ 2*a := by
    have hq' : 0 ≤ 1/(1-s) := by linarith
    have he : ∫ x in Ioc 0 1, (intervalStep a x + a) = 2*a := by
      rw [integral_add hi hc, hm, setIntegral_const, Real.volume_real_Ioc]
      norm_num
      ring
    rw [← he]
    apply integral_mono_of_nonneg _ (hi.add hc)
    · filter_upwards with x
      change |intervalStep a x - a| ^ (1/(1-s):ℝ) ≤ intervalStep a x + a
      by_cases hx : x ∈ Ioc 0 a
      · rw [intervalStep, indicator_of_mem hx]
        exact (Real.rpow_le_one (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
          hq').trans (by linarith)
      · rw [intervalStep, indicator_of_notMem hx, zero_sub, abs_neg, abs_of_pos ha, zero_add]
        exact (Real.rpow_le_rpow_of_exponent_ge ha (by linarith) hq).trans_eq (Real.rpow_one a)
    · filter_upwards with x
      exact Real.rpow_nonneg (abs_nonneg _) _
  apply (Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    h (by linarith : 0 ≤ 1-s)).trans
  rw [Real.mul_rpow (by norm_num) ha.le]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (by linarith : 1-s ≤ 1)).trans_eq (Real.rpow_one 2)) (by positivity)

theorem stepSlice {a s x : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2)
    (hs : 0 < s) (hs' : s < 1) (hx : x ∈ Ioc 0 a) :
    ENNReal.ofReal ((1/4:ℝ) * (a-x)^(-s)) ≤
      ∫⁻ y in Ioc 0 1, ENNReal.ofReal (|intervalStep a x - intervalStep a y| *
        |x-y| ^ (-1-s)) := by
  rcases hx.2.eq_or_lt with he|hl
  · rw [he,sub_self,Real.zero_rpow (by linarith : -s ≠ 0),mul_zero,ENNReal.ofReal_zero]
    exact bot_le
  have hh : 0 < a-x := by linarith
  have he : (1/4:ℝ) * (a-x)^(-s) = (1/4 * (a-x)^(-1-s)) * (2*a-x-a) := by
    rw [show 2*a-x-a = a-x by ring,mul_assoc, ← Real.rpow_add_one hh.ne',
      show -1-s+1 = -s by ring]
  rw [he, ENNReal.ofReal_mul (by positivity), ← Real.volume_Ioc, ← setLIntegral_const]
  refine le_trans ?_ (lintegral_mono_set (Ioc_subset_Ioc ha.le
    (show 2*a-x ≤ 1 by linarith [hx.1])))
  apply setLIntegral_mono' measurableSet_Ioc
  intro y hy
  apply ENNReal.ofReal_le_ofReal
  have hny : y ∉ Ioc 0 a := fun h => (not_lt_of_ge h.2 hy.1)
  rw [intervalStep,indicator_of_mem hx,indicator_of_notMem hny,sub_zero,abs_one,one_mul,
    abs_sub_comm,abs_of_pos (by linarith [hy.1] : 0 < y-x)]
  have h : (1/4:ℝ) ≤ 2^(-1-s) := by
    have h' := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by linarith : (-(2:ℝ)) ≤ -1-s)
    rw [Real.rpow_neg (by norm_num),Real.rpow_two] at h'
    norm_num at h'
    exact h'
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (a-x)^(-1-s))).trans
  rw [← Real.mul_rpow (by norm_num) hh.le]
  exact Real.rpow_le_rpow_of_nonpos (by linarith [hy.1]) (by linarith [hy.2]) (by linarith)

-- claim: F1-t1@1
/-- Theorem 1, p. 2, for p = d = 1 and every left interval of length
0 < a ≤ 1/2. The exponent q = 1/(1-s) and the blowup factor are uniform in
both parameters. Integrate the cross-interface wedge x < a < y ≤ 2a-x
and estimate the Lq deviation from the actual mean. Arbitrary functions,
higher dimensions and the remaining p range are open here. -/
theorem intervalSobolev {a s : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2)
    (hs : 1/2 ≤ s) (hs' : s < 1) :
    ENNReal.ofReal ((1/8:ℝ) / (1-s) *
      (∫ x in Ioc 0 1, |intervalStep a x - ∫ t in Ioc 0 1, intervalStep a t| ^
        (1/(1-s):ℝ)) ^ (1-s)) ≤
    ∫⁻ x in Ioc 0 1, ∫⁻ y in Ioc 0 1, ENNReal.ofReal
      (|intervalStep a x - intervalStep a y| * |x-y| ^ (-1-s)) := by
  have hp : 0 < 1-s := by linarith
  have hs0 : 0 < s := by linarith
  have hi : IntegrableOn (fun x => (a-x)^(-s)) (Ioc 0 a) := by
    have hi' := (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=a)
      (by linarith : -1 < -s)).comp_sub_left a
    simpa only [sub_zero,sub_self] using hi'.symm.1
  have he : ∫ x in Ioc 0 a, (1/4:ℝ) * (a-x)^(-s) =
      (1/8:ℝ)/(1-s) * (2*a^(1-s)) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le ha.le,
      intervalIntegral.integral_comp_sub_left (fun t => t^(-s)) a,
      integral_rpow (Or.inl (by linarith : -1 < -s)),sub_self,sub_zero,
      show -s+1 = 1-s by ring,Real.zero_rpow hp.ne',sub_zero]
    ring
  apply (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (stepDeviation ha ha' hs0 hs') (by positivity :
      0 ≤ (1/8:ℝ)/(1-s)))).trans
  rw [← he, ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)]
  · refine le_trans ?_ (lintegral_mono_set (Ioc_subset_Ioc le_rfl
      (show a ≤ 1 by linarith)))
    exact setLIntegral_mono' measurableSet_Ioc fun _ hx => stepSlice ha ha' hs0 hs' hx
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have : 0 ≤ a-x := sub_nonneg.mpr hx.2
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg this _)

#print axioms intervalSobolev

end NonLocalLib.Application.F1
