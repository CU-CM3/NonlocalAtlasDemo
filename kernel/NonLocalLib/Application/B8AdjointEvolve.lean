module

public import NonLocalLib.Application.B7FlowTrace
public import NonLocalLib.Application.B7FlowEvolution
public import NonLocalLib.Kernel.JumpBilinear
public import NonLocalLib.Kernel.JumpFormSupport
public import NonLocalLib.Kernel.JumpFormClosure
public import NonLocalLib.Application.B8AdjointGraph
public import NonLocalLib.Application.B8AdjointDual
public import NonLocalLib.Application.B8AdjointTrajectory
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# B8 · positive-time descent for an arbitrary closed linear graph
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.B8.Adjoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.B7.Flow
open ContinuousLinearMap

variable {H Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {T : ℝ}

open NonLocalLib.Kernel

def Solution (G : Submodule ℝ (Product H Y)) (T : ℝ) (x : H)
    (u v : ℝ → H) (q : ℝ → Y) :=
  u 0 = x ∧ Ascending.Path T u v ∧ MemLp v 2 (clock T) ∧
    MemLp u ∞ (clock T) ∧ MemLp q ∞ (clock T) ∧
    ∀ᵐ t ∂clock T, WithLp.toLp 2 (u t,q t) ∈ G ∧ WithLp.toLp 2 (v t,q t) ∈ Gᗮ

/-- Use the second component as the state of the auxiliary evolution
on Gᗮ. Integrating its first component recovers a path in G by duality. -/
theorem evolve {G : Submodule ℝ (Product H Y)} (hg : IsClosed (G : Set (Product H Y)))
    (ht : 0 < T) {x : H} {y : Y} (hx : WithLp.toLp 2 (x,y) ∈ G) :
    ∃ u v q, Solution G T x u v q := by
  let _ : CompleteSpace Gᗮ := G.isClosed_orthogonal.isComplete.completeSpace_coe
  let P := first G
  let J := second G
  obtain ⟨w,B,hw⟩ := dual J P (pythagoras G) y T
  let v := lift T P w
  let q := lift T J w
  refine ⟨track x v,v,q,start _ _,trajectory ht _ _,Lp.memLp _,top ht _ _,?_,?_⟩
  · apply memLp_top_of_bound (Lp.aestronglyMeasurable q) (Real.sqrt B)
    filter_upwards [hw,lift_ae J w] with t he hq
    dsimp only [q]
    rw [hq]
    exact Real.le_sqrt_of_sq_le he.1
  · filter_upwards [hw,lift_ae J w,lift_ae P w] with t he hq hv
    change WithLp.toLp 2 (x+past v t,q t) ∈ G ∧ WithLp.toLp 2 (v t,q t) ∈ Gᗮ
    have heq : q t = J (w t) := hq
    have hev : v t = P (w t) := hv
    rw [heq,hev]
    exact ⟨recover G hg hx _ _ he.2,(w t).property⟩

#print axioms evolve

end NonLocalLib.Application.B8.Adjoint
