module

public import NonLocalLib.Application.H4FifthLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Identifying the full marginal law of the inverse clock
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
variable (H : Stable P U β) {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {Y : Ω' → ℝ}
include H

omit [IsProbabilityMeasure P] in
theorem meas (t : ℝ) : Measurable (fun ω => inverse (U ω) t) :=
  H.clock.read_meas.comp (measurable_id.prodMk measurable_const)

theorem tail (ht : 0 < t) {r : ℝ} (hr : 0 < r) {Z : Ω' → ℝ}
    (hm : Measurable Z) (hz : ∀ᵐ w ∂Q, 0 ≤ Z w)
    (hd : ∀ a > 0, (∫ w, Real.exp (-a * Z w) ∂Q) = Real.exp (-(a^β)*r))
    (he : ∀ᵐ w ∂Q, Z w < t ↔ r < Y w) :
    P {ω | r < inverse (U ω) t} = Q {w | r < Y w} := by
  have hs : {ω | r < inverse (U ω) t} = {ω | U ω r < t} := by
    ext ω
    simp only [mem_ofPred_eq,← not_le,(H.clock.paths ω).inverse_le_iff hr.le]
  rw [hs]
  apply (Law.less (H.clock.meas _ hr.le) hm (Eventually.of_forall fun ω =>
    H.clock.nonneg ω hr.le) hz (fun a ha => (H.clock.laplace a ha r hr.le).trans
      (hd a ha).symm) ht).trans
  exact measure_congr he

theorem compare (ht : 0 < t) (hm : Measurable Y) (hy : ∀ᵐ w ∂Q, 0 < Y w)
    (he : ∀ r > 0, P {ω | r < inverse (U ω) t} = Q {w | r < Y w}) :
    P.map (fun ω => inverse (U ω) t) = Q.map Y := by
  apply Measure.ext_of_Iic
  intro r
  rw [Measure.map_apply (H.meas t) measurableSet_Iic,Measure.map_apply hm measurableSet_Iic]
  by_cases hr : 0 < r
  · rw [← compl_Ioi,preimage_compl,preimage_compl,
      measure_compl ((H.meas t) measurableSet_Ioi) (measure_ne_top _ _),
      measure_compl (hm measurableSet_Ioi) (measure_ne_top _ _),measure_univ,measure_univ]
    exact congrArg (fun z : ℝ≥0∞ => 1-z) (he r hr)
  apply Eq.trans (show P ((fun ω => inverse (U ω) t) ⁻¹' Iic r) = 0 from ?_) ?_
  · exact measure_eq_zero_iff_ae_notMem.mpr
      (Eventually.of_forall fun ω => fun h => hr ((H.clock.paths ω).inverse_pos ht |>.trans_le h))
  symm
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hy] with w hw
  exact fun h => hr (hw.trans_le h)

#print axioms compare

end Stable

end NonLocalLib.Application.H4.Fifth
