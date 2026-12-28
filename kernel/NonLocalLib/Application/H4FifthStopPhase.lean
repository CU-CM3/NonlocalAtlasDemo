module

public import NonLocalLib.Application.H4FifthStopGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The Gaussian martingale calculation tested on the survival event
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real
namespace Stop
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {τ : Ω → ℝ} {X : Ω × ℝ → ℝ} {t h a : ℝ}
open ProbabilityTheory
namespace Brownian
variable (b : Brownian P τ X)

def seen (X : Ω × ℝ → ℝ) (τ : Ω → ℝ) (k s t : ℝ) (ω : Ω) :=
  if s < τ ω then phase k (X (ω,t)) else 0

include b

omit [IsProbabilityMeasure P] in
theorem phase_step (k : ℝ) {s r : ℝ} (hs : 0 ≤ s) (hr : s ≤ r) :
    (∫ ω, seen X τ k s r ω ∂P) =
      (∫ ω, seen X τ k s s ω ∂P) * ↑(exp (-(k^2)*(r-s))) := by
  let F := fun p : ℝ × ℝ => (↑p.2 : ℂ) * phase k p.1
  have hf : Continuous F := by
    unfold F
    exact continuous_snd.ofReal.mul ((phase_cont k).comp continuous_fst)
  have ho : Measurable (observed τ X s) :=
    (b.measurable.comp (measurable_id.prodMk measurable_const)).prodMk
      (Measurable.ite (measurableSet_lt measurable_const b.clock) measurable_const measurable_const)
  have hi : Measurable (increment X s r) :=
    (b.measurable.comp (measurable_id.prodMk measurable_const)).sub
      (b.measurable.comp (measurable_id.prodMk measurable_const))
  have he : (∫ ω, phase k (increment X s r ω) ∂P) = (↑(exp (-(k^2)*(r-s))) : ℂ) := by
    rw [← integral_map hi.aemeasurable (phase_cont k).aestronglyMeasurable,
      b.normal s r hs hr,char_eq _ (sub_nonneg.mpr hr)]
  have hy : (∫ ω, F (observed τ X s ω) * phase k (increment X s r ω) ∂P) =
      (∫ ω, F (observed τ X s ω) ∂P) * (∫ ω, phase k (increment X s r ω) ∂P) :=
    (b.independent s r hs hr).integral_comp_mul_comp ho.aemeasurable hi.aemeasurable
      hf.aestronglyMeasurable (phase_cont k).aestronglyMeasurable
  have hx (ω : Ω) : F (observed τ X s ω) = seen X τ k s s ω := by
    by_cases ht : s < τ ω <;> simp [F,observed,seen,ht]
  simp_rw [hx,he] at hy
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun ω => ?_)) hy
  by_cases ht : s < τ ω <;> simp [seen,ht,increment,phase_sum]

theorem imaginary (k s r : ℝ) :
    (∫ ω, seen X τ k s r ω ∂P).im =
      ∫ ω, if s < τ ω then sin (k * X (ω,r)) else 0 ∂P := by
  have hi : Integrable (seen X τ k s r) P := by
    refine (integrable_const (1:ℝ)).mono' ?_ ?_
    · exact (Measurable.ite (measurableSet_lt measurable_const b.clock)
        ((phase_cont k).measurable.comp (b.measurable.comp
          (measurable_id.prodMk measurable_const))) measurable_const).aestronglyMeasurable
    filter_upwards with ω
    by_cases hc : s < τ ω
    · rw [seen,ite_eq_left hc,phase,Complex.norm_exp_ofReal_mul_I]
    simp [seen,hc]
  change Complex.imCLM (∫ ω, seen X τ k s r ω ∂P) = _
  rw [← Complex.imCLM.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with ω
  by_cases hc : s < τ ω
  · rw [seen,ite_eq_left hc,ite_eq_left hc]
    exact Complex.exp_ofReal_mul_I_im _
  simp [seen,hc]

#print axioms phase_step
#print axioms imaginary

end Brownian
end Stop

end NonLocalLib.Application.H4.Fifth
