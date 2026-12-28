module

public import NonLocalLib.Application.H3FifthAtOrigin
public import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Fixed-time bounds near the origin from weak convergence
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
namespace Direct
open Spatial LimitWalk Variation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ → E ≃L[ℝ] E} {K : ℝ → E →L[ℝ] E} {n m L : ℕ} {C d a : ℝ}
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Y : ℕ → Ω → E} {A : W → ℝ → E} {V : W → E}
variable {η : ℝ≥0∞} {u : ℕ → ℝ}

omit [NormedSpace ℝ E] [SecondCountableTopology E] in
theorem tail {X : ℕ → Ω → E}
    (h : TendstoInDistribution X atTop V (fun _ => P) Q)
    (hη : Q {w | ε ≤ ‖V w‖} < η) :
    ∀ᶠ n in atTop, P {ω | ε ≤ ‖X n ω‖} < η := by
  have hc : IsClosed {x : E | ε ≤ ‖x‖} := isClosed_le continuous_const continuous_norm
  have hb := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hc
  change limsup (fun n => P.map (X n) {x | ε ≤ ‖x‖}) atTop ≤ Q.map V {x | ε ≤ ‖x‖} at hb
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit hc.measurableSet] at hb
  filter_upwards [eventually_lt_of_limsup_lt (hb.trans_lt hη) (by isBoundedDefault)] with n hn
  rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) hc.measurableSet] at hn
  exact hn

omit [NormedSpace ℝ E] in
theorem small_time (hc : ∀ w, IsCadlag (A w))
    (ha : ∀ t, Measurable (fun w => A w t)) (hz : ∀ᵐ w ∂Q, A w 0 = 0) (he : 0 < ε) :
    Tendsto (fun t => Q {w | ε ≤ ‖A w t‖}) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro u hu
  have ht : TendstoInMeasure Q (fun n : ℕ => fun w => A w (u n)) atTop (fun _ => (0:E)) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (ha _).aestronglyMeasurable)
    filter_upwards [hz] with w hw
    rw [← hw]
    exact ((hc w).isRightContinuous 0).tendsto.comp hu
  simpa only [Function.comp_def,sub_zero] using tendstoInMeasure_iff_norm.mp ht ε he

theorem endpoints [Fintype I] [Nonempty I] (hs : SpatialMarginals I P Q B Y A)
    (hc : ∀ w, IsCadlag (A w)) (ha : ∀ t, Measurable (fun w => A w t))
    (hu : Tendsto u atTop atTop) (he : 0 < ε) (hη : 0 < η) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, P {ω | ε ≤ ‖scaled B Y (u n) ω t‖} < η := by
  filter_upwards [(small_time hc ha (zero_law hs ha) he).eventually (gt_mem_nhds hη),
    self_mem_nhdsWithin] with t ht hp
  exact tail (subsequence (fixed_time hs (le_of_lt hp)) hu) ht

#print axioms endpoints

end Direct

end NonLocalLib.Application.H3Fifth
