module

public import NonLocalLib.Application.N10Center
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N10 · Local and fractional limits of the same polar jump integral
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N10.Power
open N10PowerLimits MeasureTheory Set Filter Topology

variable {n : ℕ} {σ : Measure (Point n)} [IsProbabilityMeasure σ]
    {u : Point n → ℝ} {x : Point n} {H : Matrix n} {B L s : ℝ}

def paired (σ : Measure (Point n)) (u : Point n → ℝ) (x : Point n) (s t : ℝ) :=
  t ^ (-1-2*s) * mean σ u x t

omit [IsProbabilityMeasure σ] in
lemma centered_identity (H : Matrix n) (s : ℝ) {t : ℝ} (p : 0 < t) :
    t ^ ((2-2*s)-1) * center σ u x H t = paired σ u x s t := by
  rw [paired,center,ite_eq_right p.ne',show (2:ℝ)-2*s-1 = (-1-2*s)+2 by ring,
    Real.rpow_add p,Real.rpow_two]
  field_simp

theorem finite (a : Test σ u x H B L) (hs : s ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (fun t : ℝ => t ^ ((2-2*s)-1) * center σ u x H t) (Ioi 0) := by
  let b := (2-2*s)-1
  let q := center σ u x H
  have m : Measurable q :=
    Measurable.ite (measurableSet_singleton 0) measurable_const
      (a.mean_cont.measurable.div (continuous_id.pow 2).measurable)
  have k : Measurable (fun t : ℝ => t^b * q t) := (measurable_id.pow_const _).mul m
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num)]
  apply IntegrableOn.union
  · have p : IntegrableOn (fun t : ℝ => t ^ b) (Ioc 0 1) := by
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by unfold b; linarith [hs.2]))
    refine (p.mul_const (L+|q 0|)).mono' k.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have c : |q t| ≤ L+|q 0| := by
      have d : |q t-q 0| ≤ L*t := a.centered ⟨ht.1.le,ht.2⟩
      have g := abs_add_le (q t-q 0) (q 0)
      rw [sub_add_cancel] at g
      exact g.trans (add_le_add_left
        (d.trans (mul_le_of_le_one_right a.positive ht.2)) _)
    change ‖t^b*q t‖ ≤ t^b*(L+|q 0|)
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos ht.1 _)]
    exact mul_le_mul_of_nonneg_left c (Real.rpow_pos_of_pos ht.1 _).le
  · have j := integrableOn_Ioi_rpow_of_lt (show -1-2*s < -1 by linarith [hs.1])
      (show (0:ℝ) < 1 by norm_num)
    refine (j.mul_const (4*B)).mono' k.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have z : 0 < t := zero_lt_one.trans ht
    change ‖t^((2-2*s)-1) * center σ u x H t‖ ≤ t^(-1-2*s)*(4*B)
    rw [centered_identity H s z,paired,Real.norm_eq_abs,abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos z _)]
    exact mul_le_mul_of_nonneg_left (a.mean_cap t) (Real.rpow_pos_of_pos z _).le

-- claim: N10-result-3@2
/-- Figure 5.2, (5.13)–(5.14). Test the operator on a bounded
continuous zero extension, with the directional second-derivative
hypothesis in Test. The angular law has mass one. The constant C
incorporates the surface-area and pair-symmetry factors. No claim
about the convergence of the inverse operators is made here. -/
theorem both_limits (a : Test σ u x H B L) (hs : s ∈ Ioo (0:ℝ) 1) (C : ℝ) :
    let power := 2-2*s
    IntegrableOn (paired σ u x s) (Ioi 0) ∧
    Tendsto (fun h => C * ∫ r in (0:ℝ)..h, paired σ u x s r) atTop
      (𝓝 (C * ∫ r in Ioi (0:ℝ), paired σ u x s r)) ∧
    Tendsto (fun h : ℝ => n * (power/h^power) * ∫ r in (0:ℝ)..h, paired σ u x s r)
      (𝓝[>] 0) (𝓝 (-trace H)) := by
  intro power
  have j := finite a hs
  have eq : IntegrableOn (paired σ u x s) (Ioi 0) :=
    j.congr_fun (fun _ hr => centered_identity H s hr) measurableSet_Ioi
  refine ⟨eq,(intervalIntegral_tendsto_integral_Ioi 0 eq tendsto_id).const_mul C,?_⟩
  have out := ((both hs.1 hs.2 C (center σ u x H) a.center_cont j).2).const_mul (n:ℝ)
  have h : (n:ℝ) * center σ u x H 0 = -trace H := by
    rw [center,ite_eq_left rfl,mul_neg,mul_div_cancel₀ _ a.angular.positive.ne']
  rw [← h]
  apply out.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have pos : 0 < z := hz
  have key : truncated (2-2*s) (center σ u x H) z =
      ∫ r in (0:ℝ)..z, paired σ u x s r := by
    rw [truncated,intervalIntegral.integral_of_le pos.le,intervalIntegral.integral_of_le pos.le]
    exact setIntegral_congr_fun measurableSet_Ioc (fun _ hr => centered_identity H s hr.1)
  rw [key,mul_assoc]

#print axioms both_limits
end NonLocalLib.Application.N10.Power
