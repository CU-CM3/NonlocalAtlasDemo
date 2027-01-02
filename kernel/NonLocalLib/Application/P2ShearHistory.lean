module

public import NonLocalLib.Application.P2ShearLoad
public import NonLocalLib.Application.P2Impulse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P2 · A history with an impulse but an incorrect assigned rate at zero
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Slab

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.EdgeKernel NonLocalLib.Kernel.Interaction Function

open NonLocalLib.Kernel.ConcentratingShear NonLocalLib.Kernel.UnitBox
open NonLocalLib.Application.P2.Body

theorem history (T δ : ℝ) :
    ForceHistory μ T δ (fun _ => 1) velocity loading loading (fun _ _ _ => 0) := by
  have e : weighted (fun _ => 1) loading = loading := by
    funext t x
    simp [weighted]
  refine ⟨?_,?_,fun s _ => balance δ s,?_,fun s _ =>
    (square_loading s).integrable (by norm_num),?_,?_,loads T⟩
  · unfold weighted
    simp [velocity]
  · filter_upwards [cube_ae] with x hx
    exact fun s _ => (trajectories s hx).2
  · intro s _
    exact integrable_zero _ _ _
  · rw [e]
    exact measurable_loading.aestronglyMeasurable
  · simp [localize]

theorem derivative_within {T : ℝ} (hT : 0 < T) :
    ¬ HasDerivWithinAt (resultant μ velocity) (resultant μ loading 0) (Icc 0 T) 0 := by
  intro h
  have hu := uniqueDiffOn_Icc hT 0 (left_mem_Icc.mpr hT.le)
  have he := (momentum_gap.2.1.hasDerivWithinAt.derivWithin hu).symm.trans (h.derivWithin hu)
  have hd := momentum_gap.2.1
  rw [he] at hd
  exact momentum_gap.2.2 hd

theorem discontinuous_load {T : ℝ} (hT : 0 < T) :
    ¬ ContinuousWithinAt (resultant μ loading) (Icc 0 T) 0 := by
  intro hc
  have h := (rate_test (history T 1) (left_mem_Icc.mpr hT.le)).2.1 hc
  rw [show weighted (fun _ => 1) velocity = velocity by funext t x; simp [weighted]] at h
  exact derivative_within hT h

def PointwiseMotion : Prop :=
  Bornology.IsBounded cube ∧ (∀ x, position 0 x = x ∧ velocity 0 x = 0 ∧ loading 0 x = 0) ∧
  (∀ t, Injective (position t) ∧ MemLp (position t) 2 μ ∧ MemLp (velocity t) 2 μ ∧
    MemLp (loading t) 2 μ ∧
    (∀ x, ⇑(Y t x) =ᵐ[μ] fun y => position t y - position t x) ∧
    ∀ x ∈ cube, ‖position t x - x‖ ≤ 1 ∧
      HasDerivAt (fun s => position s x) (velocity t x) t ∧
      HasDerivAt (fun s => velocity s x) (loading t x) t) ∧
  (∀ y : Field μ, HasFDerivAt (fun _ => (0:ℝ)) (innerSL ℝ (0 : Field μ)) y) ∧
  (∀ T δ, ForceHistory μ T δ (fun _ => 1) velocity loading loading (fun _ _ _ => 0))

theorem model : PointwiseMotion := by
  refine ⟨bounded,fun x => ?_,fun t => ⟨injective t,square_position t,square_velocity t,
    square_loading t,state t,fun _ hx => ⟨bounded_shift t hx,trajectories t hx⟩⟩,
    zero_elastic,history⟩
  simp [position,velocity,loading]

-- claim: P2-result-2@2
/-- The load even belongs to L¹ in space and time. No inference from
that fact alone to a rate at a designated time is possible. -/
theorem exceptional_rate {T : ℝ} (ht : 0 < T) :
    PointwiseMotion ∧ Integrable (uncurry loading) ((times T).prod μ) ∧
    (∀ t > 0, (∫ x, ‖loading t x‖ ∂μ) ≤ 6) ∧
    (∀ t, resultant μ velocity t = meanSpeed t • axis) ∧
    (∀ t ∈ Icc 0 T, resultant μ velocity t = ∫ s in (0:ℝ)..t, resultant μ loading s) ∧
    resultant μ loading 0 = 0 ∧ HasDerivAt (resultant μ velocity) ((2:ℝ) • axis) 0 ∧
    ¬ HasDerivWithinAt (resultant μ velocity) (resultant μ loading 0) (Icc 0 T) 0 ∧
    ¬ ContinuousWithinAt (resultant μ loading) (Icc 0 T) 0 := by
  refine ⟨model,loads T,fun _ h => load_bound h,total_velocity,?_,momentum_gap.1,
    momentum_gap.2.1,derivative_within ht,discontinuous_load ht⟩
  intro t h
  have e := (impulse (history T 1) h).2
  rw [show weighted (fun _ => 1) velocity = velocity by funext s x; simp [weighted],
    show resultant μ velocity 0 = 0 by simp [resultant,velocity],zero_add] at e
  exact e

#print axioms exceptional_rate

end NonLocalLib.Application.P2.Slab
