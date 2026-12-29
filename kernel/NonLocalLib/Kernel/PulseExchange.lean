module
public import NonLocalLib.Kernel.ScreenBump
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exchange two compact regularizations in a scalar convolution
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

variable {s t K M : ℝ} {f g : E → ℝ} {y z : E}

open scoped Pointwise
theorem pulse_assoc (hi : Integrable f volume) (hr : 0 < r) (hs : 0 < s) (x : E) :
    smoothScreen (smoothScreen f hr) hs x =
      convolution f (smoothScreen (pulse E hr) hs) (ContinuousLinearMap.mul ℝ ℝ) volume x := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  obtain ⟨hc,hk,hi',_⟩ := pulse_data E hr
  obtain ⟨hc',hk',hi'',_⟩ := pulse_data E hs
  have hg : (fun x => ‖pulse E hr x‖) = pulse E hr :=
    funext fun x => (Real.norm_eq_abs _).trans (abs_of_nonneg (pulse_bounds hr x).1)
  have hq : (fun x => ‖pulse E hs x‖) = pulse E hs :=
    funext fun x => (Real.norm_eq_abs _).trans (abs_of_nonneg (pulse_bounds hs x).1)
  apply convolution_assoc L L L L (fun a b c => mul_assoc a b c)
    hi.1 hi'.1 hi''.1 (Eventually.of_forall
      (hk.convolutionExists_right L hi.locallyIntegrable hc.continuous))
  · rw [hg,hq]
    exact Eventually.of_forall (hk'.convolutionExists_right L
      hi'.locallyIntegrable hc'.continuous)
  · rw [hg,hq]
    have hmk : HasCompactSupport (smoothScreen (pulse E hr) hs) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (hk.isCompact.add hk'.isCompact) ?_
      exact (support_convolution_subset L).trans (Set.add_subset_add
        (subset_tsupport _) (subset_tsupport _))
    exact hmk.convolutionExists_right L hi.norm.locallyIntegrable
      (hk'.continuous_convolution_right L hi'.locallyIntegrable hc'.continuous) x

theorem pulse_exchange (hi : Integrable f volume) (hr : 0 < r) (hs : 0 < s) (x : E) :
    smoothScreen (smoothScreen f hr) hs x = smoothScreen (smoothScreen f hs) hr x := by
  have he : smoothScreen (pulse E hr) hs = smoothScreen (pulse E hs) hr := by
    funext y
    rw [screen_value,smoothScreen, convolution_eq_swap]
    exact integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _)
  rw [pulse_assoc hi,pulse_assoc hi,he]

#print axioms pulse_assoc
#print axioms pulse_exchange

end NonLocalLib.Kernel.Slicing
