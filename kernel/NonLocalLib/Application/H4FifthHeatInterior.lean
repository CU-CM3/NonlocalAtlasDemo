module

public import NonLocalLib.Application.H4FifthHeatModes
public import NonLocalLib.Application.H4FifthInterior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The constructed rate belongs to the interior comparison class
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
open Real Modes
variable {D : Type*} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D] [CompactSpace D]
    {ν : Measure D} [IsFiniteMeasure ν]
    {B : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)} {φ : ℕ → C(D,ℝ)}
    {u v d e : ℝ × D → ℝ} {β t : ℝ} {μ : ℕ → ℝ} {f : ℕ → D → ℝ}
variable {g : C(D,ℝ)}
variable {T : ℝ → Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν} {y : C(D,ℝ)}

namespace Modes
namespace Data

variable (h : Data μ f)

omit [CompactSpace D] in
theorem rate_meas (H : Stable P U β) : Measurable (h.rate P U β) := by
  let g := fun p : ℝ × D => (p.1^β,h.field p.2)
  let v := fun w : ℝ × V => tilt P U (orbit (heatFlow μ h.nonneg) w.2) w.1
  have hc : Continuous v := tilt_joint H h.nonneg
  have hi : Continuous g := (continuous_fst.rpow_const
    (fun _ => Or.inr H.order.1.le)).prodMk (h.field_cont.comp continuous_snd)
  have hm : Measurable (fun p : ℝ × D => β*p.1^(β-1)) :=
    measurable_const.mul (measurable_fst.pow_const _)
  have he : h.rate P U β = fun p => (β*p.1^(β-1)) * total (v (g p)) := by
    funext p
    rw [rate,slope,map_smul,smul_eq_mul]
  rw [he]
  exact hm.mul (total.continuous.comp (hc.comp hi)).measurable

end Data
end Modes

namespace Unique
namespace Input

variable (h : Input B φ μ g y)

theorem interior (H : Stable P U β) :
    Interior ν β (h.data.solution P U) (h.data.rate P U β) := by
  let q := h.wave H
  obtain ⟨C,hC,hd⟩ := q.rate
  exact ⟨q.cont,q.bounded,h.data.rate_meas H,⟨C,hC,Eventually.of_forall fun z s hs =>
    hd (s,z) hs⟩,Eventually.of_forall fun z => q.slope z⟩

#print axioms interior

end Input
end Unique

end NonLocalLib.Application.H4.Fifth
