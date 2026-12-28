module

public import NonLocalLib.Application.H3FifthDirectVector

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Joint stopped walk convergence without spatial matrix assumptions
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
namespace Direct
open Spatial Renewal Payoff LimitWalk
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [NormedSpace ℝ E]
    {B : ℝ → E ≃L[ℝ] E} {Y : ℕ → Ω → E} {K : ℝ → E →L[ℝ] E}
    {V : W → E} {A : W → ℝ → E} {η : ℝ≥0∞} {q : ℝ → ℝ}
variable [Fintype I] {z : I → ℝ}
    {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
    {R : Measure G} {L : Measure H} [IsProbabilityMeasure R] [IsProbabilityMeasure L]
    {N : G → ℝ → ℕ} {J : ℕ → G → ℝ} {U : H → ℝ → ℝ} {b g : ℝ → ℝ}

open NonLocalLib.Application.H3 (measurable_clockVector)

-- claim: H3-t4-2@1
/-- Journal pp. 631–632. Finite-dimensional convergence in (4.4)
on independent product spaces, starting from (2.5), (2.9), (3.6) and
the Section 2 process properties. The endpoint translation proof removes
any further spatial matrix assumptions. The path-space theorem is
stronger than this conclusion. -/
theorem joint [Nonempty I]
    (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (hd : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hs : SpatialMarginals I P Q B Y A) (hc : ∀ w, IsCadlag (A w))
    (ha' : ∀ t, Measurable (fun w => A w t))
    (hw : Forward I R L b (totals J) U) (hjm : ∀ n, Measurable (J n))
    (hji : ∀ n, R.map (J n) = R.map (J 0)) (hjp : ∀ n, ∀ᵐ ω ∂R, 0 ≤ J n ω)
    (hq : Tendsto q atTop atTop) (hk : Tendsto (fun c => b (q c)*c) atTop (𝓝 1))
    (hclock : Kinetic.ClockLaw L U g β) (hz : ∀ i, 0 ≤ z i) :
    TendstoInDistribution (stopped B Y q (renewals J) z) atTop (changed A U z)
      (fun _ => P.prod R) (Q.prod L) := by
  have hl := (hw.renewal_limit hjm hji hjp hq hk hclock hz).2
  let N := renewals J
  have hn := renewals_measurable hjm
  have hp := hclock.paths
  have hu := hclock.coordinates
  have hm' : Measurable (changed A U z) := by
    rw [← changed_exact A hp z]
    exact measurable_sample (measurable_vector (measurable_limit hc ha'))
      (measurable_clockVector hp hu z)
  refine ⟨fun c => (stopped_measurable hm hn c).aemeasurable,hm'.aemeasurable,?_⟩
  apply tendsto_iff_seq_tendsto.mpr
  intro u hv
  have h₁ := hq.comp hv
  have ht := observe (vectors hm hi hd hs hc ha' h₁)
    (fun _ => measurable_vector (measurable_scaled hm _ _))
    (measurable_vector (measurable_limit hc ha'))
    (fun _ => scaledCount_measurable hn _) (measurable_clockVector hp hu z)
    (fun d => subsequence (hs d) h₁) (subsequence hl hv)
  rw [changed_exact A hp z] at ht
  apply ht.tendsto.congr'
  filter_upwards [h₁.eventually (eventually_gt_atTop 0)] with n hpos
  simp only [Function.comp_apply, Measure.toProbabilityMeasure_inj]
  exact congrArg (fun f => Measure.map f (P.prod R)) (stopped_exact B Y q N z (c := u n) hpos)

#print axioms joint

end Direct

end NonLocalLib.Application.H3Fifth
