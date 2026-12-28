module

public import NonLocalLib.Application.H4FifthLift
public import NonLocalLib.Application.H4FifthTestCaputo
public import NonLocalLib.Application.H4FifthTestFourth
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# From scalar space-time hypotheses to strong time evolution
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real
namespace Unique
variable {D : Type*} [TopologicalSpace D] [CompactSpace D]
   {u v d e : ℝ × D → ℝ} {β t : ℝ} {μ : ℕ → ℝ}

/-- Time part of the classical solution class on a compact closure.
A constant extension of the state may be used on negative times. -/
structure Wave (β : ℝ) (u d : ℝ × D → ℝ) : Prop where
  cont : Continuous u
  bounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ p, |u p| ≤ M
  regular : ∀ p, 0 < p.1 → ContinuousAt d p
  rate : ∃ M : ℝ, 0 ≤ M ∧ ∀ p, 0 < p.1 → |d p| ≤ M * p.1^(β-1)
  slope : ∀ z t, 0 < t → HasDerivAt (fun s => u (s,z)) (d (t,z)) t

namespace Wave

def state (h : Wave β u d) (t : ℝ) : C(D,ℝ) :=
  ⟨fun z => u (t,z),h.cont.comp (continuous_const.prodMk continuous_id)⟩

def velocity (h : Wave β u d) (t : ℝ) : C(D,ℝ) :=
  if ht : 0 < t then ⟨fun z => d (t,z),continuous_iff_continuousAt.mpr fun z =>
    (h.regular (t,z) ht).comp (continuous_const.prodMk continuous_id).continuousAt⟩
  else 0

variable (h : Wave β u d)

omit [CompactSpace D] in
theorem velocity_at (ht : 0 < t) (z : D) : h.velocity t z = d (t,z) := by
  rw [velocity,dite_eq_left ht]
  rfl

theorem state_curve : Curve h.state := by
  obtain ⟨M,hM,hb⟩ := h.bounded
  exact ⟨ContinuousMap.continuous_of_continuous_uncurry _ h.cont,M,hM,
    fun r => (ContinuousMap.norm_le _ hM).mpr fun z => hb (r,z)⟩

theorem velocity_growth : Growth β h.velocity := by
  have hc : ContinuousOn h.velocity (Ioi 0) := by
    apply ContinuousMap.continuousOn_of_continuousOn_uncurry
    have he : EqOn (Function.uncurry fun r z => h.velocity r z) d ((Ioi 0) ×ˢ (univ : Set D)) :=
      fun p hp => h.velocity_at hp.1 p.2
    exact (show ContinuousOn d ((Ioi 0) ×ˢ (univ : Set D)) from
      fun p hp => (h.regular p hp.1).continuousWithinAt).congr he
  obtain ⟨M,hM,hb⟩ := h.rate
  refine ⟨fun r hr => hc.continuousAt (Ioi_mem_nhds hr),M,hM,fun r hr =>
    (ContinuousMap.norm_le _ (by positivity : 0 ≤ M*r^(β-1))).mpr fun z => ?_⟩
  rw [h.velocity_at hr z,Real.norm_eq_abs]
  exact hb (r,z) hr

theorem time (hβ : 0 < β) : Time h.state h.velocity := by
  have hv := h.velocity_growth
  refine ⟨h.state_curve,hv.good hβ,fun r hr =>
    lift_derivative (j:=fun z => ContinuousMap.evalCLM ℝ z)
      (fun _ _ he => ContinuousMap.ext he) h.state_curve.cont hv hβ ?_ hr⟩
  intro z s hs
  change HasDerivAt (fun r => u (r,z)) (h.velocity s z) s
  rw [h.velocity_at hs z]
  exact h.slope z s hs

#print axioms time

end Wave
end Unique

end NonLocalLib.Application.H4.Fifth
