module

public import NonLocalLib.Application.E6BayRestart
public import NonLocalLib.Application.E6ContinueDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovery of the strong derivative from the midpoint estimate
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Continue E6Mild E6StepMoment E6EulerGrid E6EulerContinuity
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] Base ν} {J : Resolver ν} {Z : ℝ → bounded ν → H}
    {U : ℝ≥0 → bounded ν → bounded ν} {m h c B : ℝ} {hm : 0 < m}
    {P G : H} {f u v : bounded ν} {s : ℝ≥0}

variable {R : Flow (bounded ν)} {w : ℝ → Lp ℝ 1 ν} {a t r : ℝ}

theorem velocity_from_cost [SigmaFinite ν] [IsSeparable ν] {L : ℝ} {D : ℝ → ℝ}
    (hm : 0 < m) (h : Control ν a (fun t => zed m (w t)) D)
    (hl : ∀ t ≥ a, ∀ s ≥ t, ‖w s - w t‖ ≤ L*(s-t)) : HasVelocity ν a w := by
  obtain ⟨V,_,he⟩ := power_velocity h
  let Z := zed m (w a)
  have hp := midpoint_pos hm
  have hv := (Lp.stronglyMeasurable V).measurable
  have h' : Change ν a (midpoint m)⁻¹ (E6Continue.primitive a Z V) V w := by
    refine ⟨inv_pos.mpr hp,primitive_meas (zed_meas hm _) hv a,hv,?_,
      fun b _ => primitive_ac V Z a b⟩
    intro t ht
    filter_upwards [he t ht] with x hx
    simp only [E6Continue.primitive,Z,intervalIntegral.integral_of_le ht,hx,add_sub_cancel]
    exact recover_eq hp _
  exact (h'.regular hl).velocity

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
