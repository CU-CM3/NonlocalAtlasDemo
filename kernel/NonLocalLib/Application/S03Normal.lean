module

public import NonLocalLib.Application.S03Comparison
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# S03 · Integrating the normal estimate

Integrate the comparison between the slices at t and t/2.
The height dilation contributes exactly a factor two. The resulting
bound for the distance from the boundary gives the L² trace estimate.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S03.Strip
open Set MeasureTheory Filter Topology

variable {u : StripField} {r : ℝ}

def mass (u : StripField) (r : ℝ) := ∫ t in Ioc 0 r, ‖u t‖^2
def total (u : StripField) (r : ℝ) := ∫ t in Ioc 0 r, energy u r t
def boundary (u : StripField) (r : ℝ) := ∫ t in Ioc 0 r, normal u t

structure Regular (u : StripField) (r : ℝ) : Prop where
  width : 0 < r
  cont : Continuous u
  slope : ∃ C : ℝ, ∀ t ∈ Ioc 0 r, ‖u t - u 0‖ ≤ C*t
  rows : Rows u r
  finite : IntegrableOn (energy u r) (Ioc 0 r)

lemma normal_pos (u : StripField) (t : ℝ) : 0 ≤ normal u t := by
  unfold normal
  positivity

lemma rescale {c : ℝ} (hr : 0 < r) (hc : 0 < c) (f : ℝ → ℝ) :
    (∫ x in Ioc 0 r, f (x/c)) = c * ∫ x in Ioc 0 (r/c), f x := by
  rw [← intervalIntegral.integral_of_le hr.le,intervalIntegral.integral_comp_div _ hc.ne',
    zero_div,intervalIntegral.integral_of_le (div_pos hr hc).le,smul_eq_mul]

lemma half_estimate {f : ℝ → ℝ} (hr : 0 < r) (hi : IntegrableOn f (Ioc 0 r))
    (p : ∀ t, 0 ≤ f t) :
    IntegrableOn (fun t => f (t/2)) (Ioc 0 r) ∧
    (∫ t in Ioc 0 r, f (t/2)) ≤ 2 * ∫ t in Ioc 0 r, f t := by
  have inc : Ioc 0 (r/2) ⊆ Ioc 0 r := Ioc_subset_Ioc_right (half_lt_self hr).le
  constructor
  · have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le (half_pos hr).le).mpr
      (hi.mono_set inc)
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp
    have v := h.comp_mul_right (c := (2:ℝ)⁻¹)
    rw [zero_div,div_inv_eq_mul,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at v
    simpa only [div_eq_mul_inv] using v
  · rw [rescale hr (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hi (Eventually.of_forall p)
      (Eventually.of_forall fun _ => @inc _)) (by norm_num)

lemma normal_finite (h : Regular u r) : IntegrableOn (normal u) (Ioc 0 r) := by
  obtain ⟨C,cap⟩ := h.slope
  have hm : Measurable (normal u) :=
    (((h.cont.sub continuous_const).norm.pow 2).measurable).div (continuous_id.pow 2).measurable
  have b : IntegrableOn (fun _ => C^2) (Ioc 0 r) :=
    integrableOn_const (measure_Ioc_lt_top.ne)
  refine b.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_of_nonneg (normal_pos _ _)]
  apply (div_le_iff₀ (pow_pos ht.1 2)).mpr
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (cap t ht) _

theorem hardy (h : Regular u r) : boundary u r ≤ 432 * total u r := by
  have n := normal_finite h
  obtain ⟨ni,nb⟩ := half_estimate h.width n (normal_pos u)
  obtain ⟨ei,eb⟩ := half_estimate h.width h.finite (energy_pos u r)
  have a := ni.const_mul (3/8 : ℝ)
  have b := h.finite.const_mul (96 : ℝ)
  have c := ei.const_mul (6 : ℝ)
  have k := setIntegral_mono_on n ((a.add b).add c) measurableSet_Ioc
    (fun t ht => normal_recursion h.rows ht)
  rw [integral_add' (a.add b) c,integral_add' a b,
    integral_const_mul,integral_const_mul,integral_const_mul] at k
  unfold boundary total
  linarith only [k,nb,eb]

theorem trace_mass (h : Regular u r) :
    r * ‖u 0‖^2 ≤ 2 * mass u r + 864 * r^2 * total u r := by
  have q : IntegrableOn (fun t => ‖u t‖^2) (Ioc 0 r) :=
    (h.cont.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have a := q.const_mul (2 : ℝ)
  have b := (normal_finite h).const_mul (2*r^2)
  have key (t : ℝ) (ht : t ∈ Ioc 0 r) :
      ‖u 0‖^2 ≤ 2*‖u t‖^2 + 2*r^2*normal u t := by
    have m := pair (u 0) 0 (u t)
    rw [sub_zero,zero_sub,norm_neg,norm_sub_rev (u 0) (u t)] at m
    have z : ‖u t - u 0‖^2 = t^2 * normal u t :=
      (mul_div_cancel₀ _ (pow_pos ht.1 2).ne').symm
    rw [z] at m
    linarith only [m,mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ht.1.le ht.2 2) (normal_pos u t)]
  have k := setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne) (a.add b)
    measurableSet_Ioc key
  rw [setIntegral_const,Real.volume_real_Ioc_of_le h.width.le,sub_zero,smul_eq_mul,
    integral_add' a b,integral_const_mul,integral_const_mul] at k
  have l := mul_le_mul_of_nonneg_left (hardy h) (sq_nonneg r)
  unfold boundary at l
  unfold mass
  linarith only [k,l]

end NonLocalLib.Application.S03.Strip
