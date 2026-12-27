module

public import NonLocalLib.Application.B7FlowTime
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Integrating factors for merely integrable scalar derivatives
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B7.Flow
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open ContinuousLinearMap

variable {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ}


theorem scalar_factor {g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hg : IntegrableOn g (Ioc 0 t))
    (L c : ℝ) :
    (∫ r in Ioc 0 t, exp (L*r) * (L * (c + ∫ p in Ioc 0 r, g p) + g r)) =
      exp (L*t) * (c + ∫ p in Ioc 0 t, g p) - c := by
  let F (r : ℝ) := exp (L*r)
  let G (r : ℝ) := c + ∫ p in (0:ℝ)..r, g p
  have hi : IntervalIntegrable g volume 0 t := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hg
  have hF : AbsolutelyContinuousOnInterval F 0 t :=
    (show ContDiff ℝ 1 F by unfold F; fun_prop).contDiffOn.absolutelyContinuousOnInterval
  have hc : AbsolutelyContinuousOnInterval (fun _ => c) 0 t :=
    (show ContDiff ℝ 1 (fun _ : ℝ => c) from contDiff_const).contDiffOn.absolutelyContinuousOnInterval
  have hG : AbsolutelyContinuousOnInterval G 0 t :=
    hc.add (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have he : exp (L*t) * (c + ∫ p in Ioc 0 t, g p) - c = F t * G t - F 0 * G 0 := by
    simp [F,G,intervalIntegral.integral_of_le ht]
  rw [he,← hF.integral_deriv_mul_eq_sub hG,← intervalIntegral.integral_of_le ht]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hi.ae_hasDerivAt_integral] with r hr hr'
  have h₁ : deriv F r = exp (L*r)*L := by
    simpa [F] using (((hasDerivAt_id' r).const_mul L).exp).deriv
  have h₂ : deriv G r = g r := ((hr (uIoc_subset_uIcc hr') 0 left_mem_uIcc).const_add c).deriv
  rw [uIoc_of_le ht] at hr'
  rw [h₁,h₂,show G r = c + ∫ p in Ioc 0 r, g p by
    unfold G; rw [intervalIntegral.integral_of_le hr'.1.le]]
  unfold F
  ring

theorem integral_until {t : ℝ} (ht : t ≤ T) (g : ℝ → V) :
    (∫ r in Iic t, g r ∂clock T) = ∫ r in Ioc 0 t, g r := by
  unfold clock
  rw [Measure.restrict_restrict measurableSet_Iic]
  have h : Iic t ∩ Ioc 0 T = Ioc 0 t := by
    ext r
    simp only [mem_inter_iff,mem_Iic,mem_Ioc]
    exact ⟨fun a => ⟨a.2.1,a.1⟩,fun a => ⟨a.2,a.1,a.2.trans ht⟩⟩
  rw [h]

end NonLocalLib.Application.B7.Flow
