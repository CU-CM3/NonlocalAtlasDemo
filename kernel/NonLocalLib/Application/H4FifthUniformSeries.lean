module

public import NonLocalLib.Application.H4FifthSecond
public import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Uniform convergence of all spatial series on the compact closure
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real
namespace Modes

variable {D : Type*} [TopologicalSpace D] [CompactSpace D]
    {x : D → V}

/-- The compact-image version of absolute convergence follows from
Dini's theorem applied to the partial sums of the ℓ¹ norms. -/
theorem absolute_uniform (hx : Continuous x) :
    TendstoUniformly (fun N z => ∑ n ∈ Finset.range N, |x z n|) (fun z => ‖x z‖) atTop := by
  refine Monotone.tendstoUniformly_of_forall_tendsto ?_ ?_ hx.norm
    (fun z => (series (x z)).tendsto_sum_nat)
  · intro i
    exact continuous_finsetSum _ (fun n _ => ((proj n).continuous.comp hx).abs)
  intro a b h z
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ => abs_nonneg _)

-- claim: H4-t3-6@1
/-- The sums in (3.26) converge uniformly on the spatial closure
for every continuous ℓ¹-valued coefficient field, including those
for the state and both spatial generator values. -/
theorem signed_uniform (hx : Continuous x) :
    TendstoUniformly (fun N z => ∑ n ∈ Finset.range N, x z n) (fun z => total (x z)) atTop := by
  have hh : TendstoUniformly (fun N z => ∑ n ∈ Finset.range N, (x z n + |x z n|))
      (fun z => total (x z) + ‖x z‖) atTop := by
    refine Monotone.tendstoUniformly_of_forall_tendsto ?_ ?_
      ((total.continuous.comp hx).add hx.norm)
      (fun z => ((total_series (x z)).add (series (x z))).tendsto_sum_nat)
    · intro i
      exact continuous_finsetSum _ (fun n _ =>
        ((proj n).continuous.comp hx).add ((proj n).continuous.comp hx).abs)
    intro a b h z
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
      (fun k _ _ => by linarith [neg_le_abs (x z k)])
  have hh' := hh.sub (absolute_uniform hx)
  change TendstoUniformly (fun N z => (∑ n ∈ Finset.range N, (x z n + |x z n|)) -
    ∑ n ∈ Finset.range N, |x z n|) (fun z => total (x z) + ‖x z‖ - ‖x z‖) atTop at hh'
  simpa only [Finset.sum_add_distrib,add_sub_cancel_right] using hh'

#print axioms absolute_uniform
#print axioms signed_uniform

end Modes

end NonLocalLib.Application.H4.Fifth
