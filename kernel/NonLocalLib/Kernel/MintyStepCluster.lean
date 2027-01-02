module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A bounded weak limit in a closed convex set
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.MintyStep

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {F : X → X} {K : ℝ} {S : Set X} {x y : X}

open InnerProductSpace

theorem cluster (hc : IsClosed S) (hv : Convex ℝ S) (u : ℕ → X)
    (hs : ∀ n, u n ∈ S) (hb : ∀ n, ‖u n‖ ≤ K) :
    ∃ x ∈ S, ‖x‖ ≤ K ∧ ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧
      ∀ y, Tendsto (fun n => ⟪u n,y⟫) l (𝓝 ⟪x,y⟫) := by
  let f := fun n => StrongDual.toWeakDual (toDual ℝ X (u n))
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have ht : (l.map f : Filter (WeakDual ℝ X)) ≤ 𝓟
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) K) := by
    apply le_principal_iff.mpr
    change ∀ᶠ n in (l : Filter ℕ), toDual ℝ X (u n) ∈ Metric.closedBall (0 : StrongDual ℝ X) K
    filter_upwards with n
    simpa [Metric.mem_closedBall] using hb n
  obtain ⟨z,hz,h⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℝ X) K).ultrafilter_le_nhds
    (l.map f) ht
  obtain ⟨x,hx⟩ := (toDual ℝ X).surjective (WeakDual.toStrongDual z)
  have he : z = StrongDual.toWeakDual (toDual ℝ X x) := by rw [hx]; rfl
  have h' : Tendsto f (l : Filter ℕ) (𝓝 z) := h
  rw [he] at h'
  have hp (y : X) : Tendsto (fun n => ⟪u n,y⟫) (l : Filter ℕ) (𝓝 ⟪x,y⟫) :=
    WeakDual.tendsto_iff_forall_eval_tendsto.mp h' y
  change WeakDual.toStrongDual z ∈ Metric.closedBall (0 : StrongDual ℝ X) K at hz
  rw [← hx,Metric.mem_closedBall,dist_zero_right,LinearIsometryEquiv.norm_map] at hz
  refine ⟨x,?_,hz,l,inferInstance,Ultrafilter.of_le atTop,hp⟩
  by_contra hn
  obtain ⟨g,c,hg,hg'⟩ := geometric_hahn_banach_closed_point hv hc hn
  obtain ⟨y,rfl⟩ := (toDual ℝ X).surjective g
  apply hg'.not_ge
  simp only [toDual_apply_apply,real_inner_comm _ y] at hg ⊢
  exact le_of_tendsto (hp y) (.of_forall fun n => (hg _ (hs n)).le)

end NonLocalLib.Kernel.MintyStep
