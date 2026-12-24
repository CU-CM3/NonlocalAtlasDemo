module

public import NonLocalLib.Application.S03Normal
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# S03 · The special trace inequality on a plane strip

For height t use the radius t, with unit profile. The H^{1/2}
seminorm squared is written in the positive-shift convention.
A change of scale handles small horizontal increments and
integration of h^(-2) controls the large ones.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S03.Strip
open Set MeasureTheory Filter Topology

variable {u : StripField} {r : ℝ}

def fractional (f : X) := ∫ x in Ioi (0:ℝ), quotient f x

lemma quotient_meas (f : X) : Measurable (quotient f) :=
  (((continuous_shift f).sub continuous_const).norm.pow 2).measurable.div
    (continuous_id.pow 2).measurable

lemma short (h : Regular u r) :
    IntegrableOn (quotient (u 0)) (Ioc 0 (r/4)) ∧
    (∫ x in Ioc 0 (r/4), quotient (u 0) x) ≤ 11136 * total u r := by
  have a := (normal_finite h).const_mul (96:ℝ)
  have b := h.finite.const_mul (3072:ℝ)
  have m : Measurable (fun t : ℝ => quotient (u 0) (t/4)) :=
    (quotient_meas _).comp (measurable_id.div measurable_const)
  have j : IntegrableOn (fun t => quotient (u 0) (t/4)) (Ioc 0 r) := by
    refine (a.add b).mono' m.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (show 0 ≤ quotient (u 0) (t/4) by unfold quotient; positivity)]
    exact trace_recursion h.rows ht
  constructor
  · have p := (intervalIntegrable_iff_integrableOn_Ioc_of_le h.width.le).mpr j
    have w := p.comp_mul_right (c := 4)
    simp only [mul_div_cancel_right₀ _ (by norm_num : (4:ℝ) ≠ 0),zero_div] at w
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le
      (div_pos h.width (by norm_num : (0:ℝ) < 4)).le).mp w
  · have bnd := setIntegral_mono_on j (a.add b) measurableSet_Ioc
      (fun t ht => trace_recursion h.rows ht)
    rw [rescale h.width (by norm_num : (0:ℝ) < 4),integral_add' a b,
      integral_const_mul,integral_const_mul] at bnd
    have e := hardy h
    unfold boundary total at e
    unfold total
    linarith only [e,bnd]

lemma tail (f : X) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (quotient f) (Ioi a) ∧
    (∫ x in Ioi a, quotient f x) ≤ 4 * ‖f‖^2 / a := by
  have lt : (-2:ℝ) < -1 := by norm_num
  have b := (integrableOn_Ioi_rpow_of_lt lt ha).const_mul (4 * ‖f‖^2)
  have bd (x : ℝ) (hx : x ∈ Ioi a) : quotient f x ≤ 4 * ‖f‖^2 * x^(-2:ℝ) := by
    have hp : 0 < x := ha.trans hx
    rw [Real.rpow_neg hp.le,Real.rpow_two,← div_eq_mul_inv]
    have eq := norm_sub_le (shift x f) f
    rw [LinearIsometry.norm_map] at eq
    unfold quotient
    exact div_le_div_of_nonneg_right
      ((pow_le_pow_left₀ (norm_nonneg _) eq 2).trans_eq (by ring)) (sq_nonneg x)
  have j : IntegrableOn (quotient f) (Ioi a) := by
    refine b.mono' (quotient_meas f).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (show 0 ≤ quotient f t by unfold quotient; positivity)]
    exact bd t ht
  refine ⟨j,(setIntegral_mono_on j b measurableSet_Ioi bd).trans_eq ?_⟩
  rw [integral_const_mul,integral_Ioi_rpow_of_lt lt ha,
    show (-2:ℝ)+1=-1 by norm_num,Real.rpow_neg_one]
  ring

-- claim: S03-result-1@2
/-- Theorem 1.1, (5)–(6), planar strip and horizon equal to the height.
Both estimates are in squared form. The fractional seminorm integrates
positive horizontal shifts only. The slice regularity and finite row
integrals in Regular are explicit assumptions. -/
theorem strip_trace (h : Regular u r) :
    r * ‖u 0‖^2 ≤ 2 * mass u r + 864 * r^2 * total u r ∧
    IntegrableOn (quotient (u 0)) (Ioi 0) ∧
    fractional (u 0) ≤ (32 / r^2) * mass u r + 24960 * total u r := by
  have p := h.width
  have q : 0 < r/4 := by positivity
  obtain ⟨a,x⟩ := short h
  obtain ⟨b,y⟩ := tail (u 0) q
  refine ⟨trace_mass h,?_,?_⟩
  · rw [← Ioc_union_Ioi_eq_Ioi q.le]
    exact a.union b
  · have e : 4 * ‖u 0‖^2 / (r/4) ≤
        (32 / r^2) * mass u r + 13824 * total u r := by
      field_simp
      linarith only [trace_mass h]
    unfold fractional
    rw [← Ioc_union_Ioi_eq_Ioi q.le,setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi a b]
    linarith only [x,y,e]

#print axioms strip_trace
end NonLocalLib.Application.S03.Strip
