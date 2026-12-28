module

public import NonLocalLib.Application.H4FifthModes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Continuity of absolute coefficients without a summable supremum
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
variable {D : Type*} [TopologicalSpace D] {x : D → V} {μ : ℕ → ℝ}
    {f : ℕ → D → ℝ} {u : D → ℝ}

theorem remainder (x y : ℝ) : ‖|x-y|-|x|+|y|‖ ≤ 2*|y| := by
  have h := abs_sub x y
  have h' := abs_add_le (x-y) y
  rw [sub_add_cancel] at h'
  rw [Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  linarith

/-- Continuity of the sum of absolute values and of each coordinate
suffices for continuity in ℓ¹. -/
theorem of_abs_sum (hc : ∀ n, Continuous (fun z => x z n))
    (ha : Continuous (fun z => ‖x z‖)) : Continuous x := by
  have h (p : D) : Continuous (fun z => dist (x z) (x p)) := by
    let F := fun n z => |x z n - x p n| - |x z n| + |x p n|
    have hF : Continuous (fun z => ∑' n, F n z) := by
      apply continuous_tsum (f:=F) _ ((series (x p)).summable.mul_left 2)
      · exact fun n z => remainder _ _
      intro n
      exact (((hc n).sub continuous_const).abs.sub (hc n).abs).add continuous_const
    have he : (fun z => dist (x z) (x p)) =
        fun z => (∑' n, F n z) + ‖x z‖ - ‖x p‖ := by
      funext z
      have hs : HasSum (fun n => F n z) (‖x z - x p‖ - ‖x z‖ + ‖x p‖) :=
        ((series (x z - x p)).sub (series (x z))).add (series (x p))
      rw [hs.tsum_eq,dist_eq_norm]
      ring
    rw [he]
    exact (hF.add ha).sub continuous_const
  apply continuous_iff_continuousAt.mpr
  intro p
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  simpa only [ContinuousAt,dist_self] using (h p).continuousAt (x:=p)

def packet (f : ℕ → D → ℝ) (hf : ∀ z, Summable (fun n => |f n z|)) (z : D) : V :=
  seq (fun n => f n z) (hf z)

theorem packet_cont (hc : ∀ n, Continuous (f n))
    (hf : ∀ z, Summable (fun n => |f n z|)) (ha : Continuous (fun z => ∑' n, |f n z|)) :
    Continuous (packet f hf) := by
  refine of_abs_sum (fun n => hc n) ?_
  have he : (fun z => ‖packet f hf z‖) = fun z => ∑' n, |f n z| :=
    funext fun z => (series (packet f hf z)).tsum_eq.symm
  rw [he]
  exact ha

#print axioms packet_cont

end Modes

end NonLocalLib.Application.H4.Fifth
