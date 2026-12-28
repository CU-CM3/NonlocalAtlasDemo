module

public import NonLocalLib.Application.H4FifthRamp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Factoring the ramp test by its Laplace transform
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : Ω → ℝ} {Y : Ω' → ℝ} {a t : ℝ}

namespace Law

theorem full (a x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    lap a (fun t => ramp n (t-x)) =
      ∫ t, Real.exp (-a*t) * ramp n (t-x) := by
  rw [lap,← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ Ioi (0:ℝ)
  · rw [indicator_of_mem ht,weighted,smul_eq_mul]
  simp only [indicator_of_notMem ht,zero n (sub_nonpos.mpr ((le_of_not_gt ht).trans hx)),mul_zero]

theorem shift (a x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    lap a (fun t => ramp n (t-x)) = Real.exp (-a*x) * lap a (ramp n) := by
  have h := full a 0 le_rfl n
  simp only [sub_zero] at h
  rw [full a x hx n,h,← integral_sub_right_eq_self (fun s =>
    Real.exp (-a*s) * ramp n s) x,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [← mul_assoc,← Real.exp_add,show -a*x + -a*(t-x) = -a*t by ring]

theorem transform (hm : Measurable X) (hp : ∀ᵐ ω ∂P, 0 ≤ X ω) (n : ℕ) (ha : 0 < a) :
    lap a (window P X n) = (∫ ω, Real.exp (-a*X ω) ∂P) * lap a (ramp n) := by
  have hi : Integrable (fun z : Ω × ℝ => Real.exp (-a*z.2) * ramp n (z.2-X z.1))
      (P.prod time) := by
    have hs : Integrable (fun z : Ω × ℝ => Real.exp (-a*z.2)) (P.prod time) :=
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).comp_snd P
    apply hs.mono'
    · exact (measurable_snd.const_mul _ |>.exp |>.mul
        ((cont n).measurable.comp (measurable_snd.sub (hm.comp measurable_fst)))).aestronglyMeasurable
    filter_upwards with z
    rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (norm _ _)
  rw [lap]
  unfold weighted window
  simp_rw [smul_eq_mul,← integral_const_mul]
  rw [← integral_prod_symm _ hi,integral_prod _ hi,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [hp] with ω hω
  exact shift a _ hω n

#print axioms transform

end Law

end NonLocalLib.Application.H4.Fifth
