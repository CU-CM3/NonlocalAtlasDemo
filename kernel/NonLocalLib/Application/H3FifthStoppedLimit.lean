module

public import NonLocalLib.Application.H3FifthSampledWalk

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Removing the sequence and the auxiliary observation clock
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Function
namespace LimitWalk
open Spatial Renewal Payoff
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [NormedSpace ℝ E]
    {B : ℝ → E ≃L[ℝ] E} {Y : ℕ → Ω → E} {K : ℝ → E →L[ℝ] E}
    {V : W → E} {A : W → ℝ → E} {η : ℝ≥0∞} {q : ℝ → ℝ}
variable [Fintype I] {z : I → ℝ}
    {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
    {R : Measure G} {L : Measure H} [IsProbabilityMeasure R] [IsProbabilityMeasure L]
    {N : G → ℝ → ℕ} {J : ℕ → G → ℝ} {U : H → ℝ → ℝ} {b g : ℝ → ℝ}

open NonLocalLib.Application.H3 (clockVector measurable_clockVector)
open NonLocalLib.Kernel.InverseClock

theorem stopped_limit [CompleteSpace E] [SecondCountableTopology (E →L[ℝ] E)]
    [ProperSpace (E →L[ℝ] E)]
    (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (hd : ∀ i, IdentDistrib (Y i) (Y 0) P P) (h : Regular (integer B) K)
    (law : TendstoInDistribution (atOne B Y) atTop V (fun _ => P) Q)
    (hf : Full Q V) (hs : SpatialMarginals I P Q B Y A)
    (ha : ∀ w, IsCadlag (A w)) (ha' : ∀ t, Measurable (fun w => A w t))
    (hp : ∀ l, Path (U l)) (hu : ∀ t ≥ 0, Measurable (fun l => U l t))
    (hn : ∀ t, Measurable (fun g => N g t)) (hq : Tendsto q atTop atTop)
    (hc : TendstoInDistribution (scaledCount q N z) atTop (clockVector U z) (fun _ => R) L) :
    TendstoInDistribution (stopped B Y q N z) atTop (changed A U z)
      (fun _ => P.prod R) (Q.prod L) := by
  have hz : Measurable (changed A U z) := by
    rw [← changed_exact A hp z]
    exact measurable_sample (measurable_vector (measurable_limit ha ha'))
      (measurable_clockVector hp hu z)
  refine ⟨fun c => (stopped_measurable hm hn c).aemeasurable,hz.aemeasurable,?_⟩
  apply tendsto_iff_seq_tendsto.mpr
  intro u hv
  have h₁ := sampled_walk hm hi hd h law hf hs ha ha' hp hu hn hq hc hv
  apply h₁.tendsto.congr'
  filter_upwards [(hq.comp hv).eventually (eventually_gt_atTop 0)] with n hpos
  simp only [Function.comp_apply, Measure.toProbabilityMeasure_inj]
  exact congrArg (fun f => Measure.map f (P.prod R)) (stopped_exact B Y q N z (c := u n) hpos)

theorem SpatialMarginals.one_time [Nonempty I] (hs : SpatialMarginals I P Q B Y A) :
    TendstoInDistribution (atOne B Y) atTop (fun w => A w 1) (fun _ => P) Q := by
  let i : I := Classical.arbitrary I
  have h := (hs (fun _ => 1)).continuous_comp (g := fun x : I → E => x i) (continuous_apply i)
  unfold atOne
  simpa only [comp_def,vector,scaled,nonnegative,max_eq_left zero_le_one,mul_one] using h

#print axioms stopped_limit

end LimitWalk

end NonLocalLib.Application.H3Fifth
