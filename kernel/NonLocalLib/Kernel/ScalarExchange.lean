module
public import NonLocalLib.Kernel.PulseExchange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compact scalar test functions commute past one another in an iterated convolution
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {f g u v : E → ℝ} {s t a b K M : ℝ} {y z p : E}

open scoped Pointwise
def mix (f g : E → ℝ) :=
  convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume

theorem mix_assoc (hi : Integrable f volume)
    (hg : Continuous g) (hk : HasCompactSupport g) (hu : Continuous u) (hj : HasCompactSupport u) (x : E) :
    mix (mix f g) u x = mix f (mix g u) x := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hi' := hg.integrable_of_hasCompactSupport (μ := volume) hk
  have hi'' := hu.integrable_of_hasCompactSupport (μ := volume) hj
  apply convolution_assoc L L L L (fun a b c => mul_assoc a b c)
    hi.1 hi'.1 hi''.1 (Eventually.of_forall
      (hk.convolutionExists_right L hi.locallyIntegrable hg))
  · exact Eventually.of_forall (hj.norm.convolutionExists_right L hi'.norm.locallyIntegrable hu.norm)
  have hm : HasCompactSupport (mix (fun x => ‖g x‖) (fun x => ‖u x‖)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (hk.norm.isCompact.add hj.norm.isCompact) ?_
    exact (support_convolution_subset L).trans (Set.add_subset_add
      (subset_tsupport _) (subset_tsupport _))
  exact hm.convolutionExists_right L hi.norm.locallyIntegrable
    (hj.norm.continuous_convolution_right L hi'.norm.locallyIntegrable hu.norm) x

theorem mix_exchange (hi : Integrable f volume)
    (hg : Continuous g) (hk : HasCompactSupport g) (hu : Continuous u) (hj : HasCompactSupport u) (x : E) :
    mix (mix f g) u x = mix (mix f u) g x := by
  have he : mix g u = mix u g := by
    funext y
    unfold mix
    rw [convolution_eq_swap]
    exact integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _)
  rw [mix_assoc hi hg hk hu hj,mix_assoc hi hu hj hg hk,he]

#print axioms mix_assoc
#print axioms mix_exchange

end NonLocalLib.Kernel.Slicing
