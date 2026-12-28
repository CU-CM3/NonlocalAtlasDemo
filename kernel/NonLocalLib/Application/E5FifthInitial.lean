module

public import NonLocalLib.Application.E5RawResults
public import NonLocalLib.Application.E6InitialResults
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · Testing at the initial time

de Pablo, Quirós, Rodríguez and Vázquez, arXiv:1001.2383v1 (2010).
Extend a distributional identity on positive-time intervals to time zero
when the flux is integrable there. This handles test functions that vanish
at zero but not on any neighborhood of zero.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Fifth
open MeasureTheory Filter Topology Real Set Module
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open E5Harmonic E5Physical E5Raw E6Continue E6Continue.Spectral E6TimePairing
open E6Continue.Distribution
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

theorem initial_test {b : ℝ} {F g : ℝ → ℝ} (hb : 0 < b) (hF : Continuous F)
    (hg : IntegrableOn g (Ioc 0 b) volume)
    (h : ∀ a, 0 < a → a ≤ b → ∀ η, TimeTest a b η →
      (∫ t in Ioc a b, F t * deriv η t) = ∫ t in Ioc a b, g t * η t)
    (η : ℝ → ℝ) (hη : TimeTest 0 b η) :
    (∫ t in Ioc 0 b, F t * deriv η t) = ∫ t in Ioc 0 b, g t * η t := by
  let G := (Ioc 0 b).indicator g
  let P := fun r => ∫ t in (0:ℝ)..r, G t
  have hi : Integrable G volume := hg.integrable_indicator measurableSet_Ioc
  have hp : Continuous P := intervalIntegral.continuous_primitive
    (fun _ _ => hi.intervalIntegrable) 0
  have he (t : ℝ) (ht : t ∈ Ioc 0 b) : F t + P t = F b + P b := by
    have htg := hg.mono_set (Ioc_subset_Ioc_left ht.1.le)
    have h₁ := E6Continue.Distribution.integrate hF ht.2 htg (h t ht.1 ht.2)
    have h₂ : (∫ s in t..b, G s) = ∫ s in Ioc t b, g s := by
      rw [intervalIntegral.integral_of_le ht.2]
      exact setIntegral_congr_fun measurableSet_Ioc (fun _ hs =>
        indicator_of_mem (Ioc_subset_Ioc_left ht.1.le hs) g)
    have h₃ : P t + (∫ s in t..b, G s) = P b :=
      intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable
    linarith only [h₁,h₂,h₃]
  have hk : IntervalIntegrable G volume 0 b := hi.intervalIntegrable
  have ha : AbsolutelyContinuousOnInterval P 0 b :=
    hk.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hd : Continuous (deriv η) := (contDiff_one_iff_deriv.mp hη.1).2
  have h₁ : Continuous (fun t => F t * deriv η t) := hF.mul hd
  have h₂ : Continuous (fun t => P t * deriv η t) := hp.mul hd
  have h₃ : (∫ t in (0:ℝ)..b, deriv P t * η t) = ∫ t in Ioc 0 b, g t * η t := by
    rw [← intervalIntegral.integral_of_le hb.le]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hk.ae_hasDerivAt_integral] with t ht ht'
    have h₄ : deriv P t = G t := (ht (uIoc_subset_uIcc ht') 0 left_mem_uIcc).deriv
    rw [h₄,show G t = g t from indicator_of_mem (by rwa [uIoc_of_le hb.le] at ht') _]
  have he' : (∫ t in (0:ℝ)..b, F t * deriv η t + P t * deriv η t) = 0 := by
    calc
      _ = ∫ t in (0:ℝ)..b, (F b + P b) * deriv η t := by
        rw [intervalIntegral.integral_of_le hb.le,intervalIntegral.integral_of_le hb.le]
        refine setIntegral_congr_fun measurableSet_Ioc ?_
        intro t ht
        dsimp only
        rw [← add_mul,he t ht]
      _ = 0 := by
        rw [intervalIntegral.integral_const_mul,
          hη.1.contDiffOn.absolutelyContinuousOnInterval.integral_deriv_eq_sub,
          hη.2 b (by simp),hη.2 0 (by simp),sub_zero,mul_zero]
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    ha.integral_mul_deriv_eq_deriv_mul hη.1.contDiffOn.absolutelyContinuousOnInterval,
    hη.2 b (by simp),hη.2 0 (by simp),mul_zero,mul_zero,sub_zero,zero_sub,h₃,
    intervalIntegral.integral_of_le hb.le] at he'
  exact sub_eq_zero.mp he'

#print axioms initial_test

end NonLocalLib.Application.E5Fifth
