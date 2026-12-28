module

public import NonLocalLib.Application.H4FifthScaling
public import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# A finite first moment for the unit inverse time
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {β a t : ℝ}

namespace Stable
variable (H : Stable P U β)
include H

theorem survival {r : ℝ} (hr : 0 ≤ r) :
    P {ω | r < inverse (U ω) 1} ≤ ENNReal.ofReal (Real.exp 1 * Real.exp (-1*r)) := by
  have h₁ := H.clock.int zero_lt_one hr
  have hn (ω : Ω) : 0 ≤ Real.exp 1 * Real.exp (-1*U ω r) := by positivity
  have h : P.real {ω | r < inverse (U ω) 1} ≤
      ∫ ω, Real.exp 1 * Real.exp (-1*U ω r) ∂P := by
    have hm : MeasurableSet {ω | r < inverse (U ω) 1} :=
      measurableSet_lt measurable_const (H.meas 1)
    have hi := (integrable_const (μ:=P) (1:ℝ)).indicator hm
    apply le_trans _ (integral_mono hi (h₁.const_mul (Real.exp 1)) ?_)
    · rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]
    intro ω
    by_cases he : r < inverse (U ω) 1
    · rw [indicator_of_mem he]
      change 1 ≤ Real.exp 1 * Real.exp (-1*U ω r)
      rw [← Real.exp_add,Real.one_le_exp_iff]
      have hx : U ω r < 1 := lt_of_not_ge fun h =>
        he.not_ge (((H.clock.paths ω).inverse_le_iff hr).mpr h)
      linarith
    rw [indicator_of_notMem he]
    exact hn ω
  rw [integral_const_mul,H.clock.laplace _ zero_lt_one _ hr,Real.one_rpow] at h
  exact (ENNReal.ofReal_toReal (measure_ne_top P _)).symm.trans_le (ENNReal.ofReal_le_ofReal h)

theorem finite_mean : Integrable (fun ω => inverse (U ω) 1) P := by
  have hn : ∀ᵐ ω ∂P, 0 ≤ inverse (U ω) 1 :=
    Eventually.of_forall fun ω => (H.clock.paths ω).inverse_nonneg _
  have hi := (integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ)<0) 0).const_mul (Real.exp 1)
  refine ⟨(H.meas 1).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal hn,
    lintegral_eq_lintegral_meas_lt P hn (H.meas 1).aemeasurable]
  apply lt_of_le_of_lt _ ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => by dsimp; positivity)).mp hi.2)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact H.survival (le_of_lt hr)

#print axioms finite_mean

end Stable

end NonLocalLib.Application.H4.Fifth
