module

public import NonLocalLib.Application.P6CompletedGradient
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# P6 · An antitone tail estimate for the sine symbol

Du and Tian, arXiv:1710.05119v1 (2017), §5, pp. 10–11.
The proof uses the second mean value theorem on a tail away from zero.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P6.Scaling
open MeasureTheory Set
open scoped Real

lemma primitive_nonnegative {a : ℝ} (ha : 0 < a) (x : ℝ) :
    0 ≤ ∫ t in (0:ℝ)..x, Real.sin (a*t) := by
  rw [intervalIntegral.integral_comp_mul_left Real.sin ha.ne',integral_sin,mul_zero,
    Real.cos_zero,smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr ha.le) (sub_nonneg.mpr (Real.cos_le_one _))

/-- On [0,r] keep the excess of the weight over its value at r. The
remaining constant part and the entire antitone tail together contribute
a nonnegative quantity, even when the weight is unbounded at the origin. -/
theorem sine_lower {q : ℝ → ℝ} {a r δ C : ℝ} (ha : 0 < a)
    (hr : 0 < r) (hd : r ≤ δ) (har : a*r ≤ π / 2)
    (hδ : 0 ≤ q δ) (hm : AntitoneOn q (Ioc (0:ℝ) δ))
    (hi : IntegrableOn (fun t => q t * Real.sin (a*t)) (Ioc (0:ℝ) δ))
    (hg : ∀ t ∈ Ioc (0:ℝ) (r/2), C ≤ q t * Real.sin (a*t) - q r * Real.sin (a*t)) :
    r * C ≤ 2 * ∫ t in Ioc (0:ℝ) δ, q t * Real.sin (a*t) := by
  let f := fun t : ℝ => Real.sin (a*t)
  have hf : Continuous f := by unfold f; fun_prop
  have htail := hm.mono (show Icc r δ ⊆ Ioc (0:ℝ) δ from
    fun _ h => ⟨hr.trans_le h.1,h.2⟩)
  have hqr : 0 ≤ q r := hδ.trans (htail (left_mem_Icc.mpr hd) (right_mem_Icc.mpr hd) hd)
  obtain ⟨ξ,_,he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn
    hd hδ htail (hf.intervalIntegrable _ _)
  have h₀ : IntervalIntegrable (fun t => q t * f t) volume 0 r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mpr
      (hi.mono_set (Ioc_subset_Ioc le_rfl hd))
  have h₁ : IntervalIntegrable (fun t => q t * f t) volume r δ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hd).mpr
      (hi.mono_set (Ioc_subset_Ioc hr.le le_rfl))
  have hc : IntervalIntegrable (fun t => q r * f t) volume 0 r :=
    (continuous_const.mul hf).intervalIntegrable _ _
  let g := fun t => q t * f t - q r * f t
  have hgi : IntervalIntegrable g volume 0 r := h₀.sub hc
  have hgn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) r)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hq := hm ⟨ht.1, ht.2.trans hd⟩ ⟨hr,hd⟩ ht.2
    have hc' := (mul_le_mul_of_nonneg_left ht.2 ha.le).trans har
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hq (Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_pos ha ht.1).le (hc'.trans (half_le_self Real.pi_pos.le))))
  have hb : r/2 * C ≤ ∫ t in (0:ℝ)..r, g t := by
    refine le_trans ?_ (intervalIntegral.integral_mono_interval le_rfl
      (half_pos hr).le (half_le_self hr.le) hgn hgi)
    rw [intervalIntegral.integral_of_le (half_pos hr).le]
    have hin : IntegrableOn g (Ioc (0:ℝ) (r/2)) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp hgi).mono_set
        (Ioc_subset_Ioc le_rfl (half_le_self hr.le))
    have hle := setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
      hin measurableSet_Ioc (show ∀ t ∈ Ioc (0:ℝ) (r/2), C ≤ g t from hg)
    rwa [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left (half_pos hr).le,
      smul_eq_mul] at hle
  have hp := mul_nonneg hqr (primitive_nonnegative ha ξ)
  change 0 ≤ q r * ∫ t in (0:ℝ)..ξ, f t at hp
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 r) (hf.intervalIntegrable r ξ)] at hp
  unfold g at hb
  rw [intervalIntegral.integral_sub h₀ hc,intervalIntegral.integral_const_mul] at hb
  change r * C ≤ 2 * ∫ t in Ioc (0:ℝ) δ, q t * f t
  rw [← intervalIntegral.integral_of_le (hr.le.trans hd),
    ← intervalIntegral.integral_add_adjacent_intervals h₀ h₁,he]
  linarith only [hp,hb]

#print axioms sine_lower

end NonLocalLib.Application.P6.Scaling
