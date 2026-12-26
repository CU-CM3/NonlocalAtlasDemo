module

public import NonLocalLib.Application.E6ContinueReflection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Scalar distributional differentiation on a compact interval

An absolutely continuous primitive of the spatial flux cancels its
term in the weak identity. The remaining continuous observable is
constant by the reflection test, which gives the endpoint formula.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Distribution
variable {a b : ℝ} {F g D : ℝ → ℝ}

theorem integrate (hF : Continuous F) (hab : a ≤ b)
    (hg : IntegrableOn g (Ioc a b) volume)
    (h : ∀ η, TimeTest a b η →
      (∫ t in Ioc a b, F t * deriv η t) = ∫ t in Ioc a b, g t * η t) :
    F a-F b = ∫ t in Ioc a b, g t := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  let G := (Ioc a b).indicator g
  let P := fun t => ∫ s in a..t, G s
  have hi : Integrable G volume := hg.integrable_indicator measurableSet_Ioc
  have hp : Continuous P := intervalIntegral.continuous_primitive
    (fun _ _ => hi.intervalIntegrable) a
  have he : F a + P a = F b + P b := by
    refine constant (F := fun t => F t+P t) (hF.add hp) hlt ?_
    intro η hη
    have hd := hη.1.contDiffOn (s := uIcc a b) |>.absolutelyContinuousOnInterval
    have hk : IntervalIntegrable G volume a b := hi.intervalIntegrable
    have ha : AbsolutelyContinuousOnInterval P a b :=
      hk.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    have hd' : Continuous (deriv η) := (contDiff_one_iff_deriv.mp hη.1).2
    have h₁ : Continuous (fun t => F t * deriv η t) := hF.mul hd'
    have h₂ : Continuous (fun t => P t * deriv η t) := hp.mul hd'
    have h₃ : (∫ t in a..b, deriv P t * η t) = ∫ t in Ioc a b, g t * η t := by
      rw [← intervalIntegral.integral_of_le hlt.le]
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hk.ae_hasDerivAt_integral] with t ht ht'
      have he : deriv P t = G t := (ht (uIoc_subset_uIcc ht') a left_mem_uIcc).deriv
      rw [he,show G t = g t from indicator_of_mem (by rwa [uIoc_of_le hlt.le] at ht') _]
    simp_rw [add_mul]
    rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
      ha.integral_mul_deriv_eq_deriv_mul hd,hη.2 b (by simp),hη.2 a (by simp),
      mul_zero,mul_zero,sub_zero,zero_sub,h₃,
      intervalIntegral.integral_of_le hlt.le,h η hη,add_neg_cancel]
  have ha : P a = 0 := intervalIntegral.integral_same
  have hb : P b = ∫ t in Ioc a b, g t := by
    unfold P G
    rw [intervalIntegral.integral_of_le hlt.le,setIntegral_indicator measurableSet_Ioc,inter_self]
  linarith only [he,ha,hb]

#print axioms integrate

end Distribution

end NonLocalLib.Application.E6Continue
