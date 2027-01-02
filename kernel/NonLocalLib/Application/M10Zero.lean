module

public import NonLocalLib.Application.M10Mass
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# All solutions for zero initial phase

The selection may vary measurably in time anywhere in the full vertical
section of the graph. Spatial variations in that selection are excluded.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.M10.Flow

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase TorusFields AbsoluteGraph RadialMass

variable {d : ℕ}

def Admissible (s : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable s (time 1) ∧ ∀ᵐ t ∂time 1, |s t| ≤ 1

def atRest (d : ℕ) (s : ℝ → ℝ) : Path d :=
  ⟨fun _ => Const _ 0,fun t => Const _ (s t),fun t => Const _ (s t),fun _ => 0,fun _ => 0⟩

theorem rest_solution (K : Kernel d) {s : ℝ → ℝ} (h : Admissible s) :
    Solution K (Const _ 0) (atRest d s) := by
  have hi : MemLp (fun t => Const (prob d) (s t)) 2 (time 1) := by
    refine MemLp.of_bound ?_ 1 ?_
    · have he : (fun t => Const (prob d) (s t)) = fun t => s t • Const (prob d) 1 :=
        funext fun _ => const_smul _ _
      rw [he]
      exact h.1.smul aestronglyMeasurable_const
    filter_upwards [h.2] with t ht
    rwa [const_norm]
  refine ⟨rfl,⟨continuousOn_const,⟨memLp_const _,memLp_const _,hi,memLp_const _,hi⟩,?_,?_⟩,?_⟩
  · filter_upwards [h.2] with t ht
    exact ⟨grad_const 0,grad_const _,flat_chemical K (AbsoluteGraph.zero.mpr ht)⟩
  · intro v p _
    change AbsolutelyContinuousOnInterval (fun _ => ⟪Const (prob d) 0,v⟫) 0 1 ∧ _
    exact ⟨(LipschitzWith.const ⟪Const (prob d) 0,v⟫).lipschitzOnWith.absolutelyContinuousOnInterval,
      ae_of_all _ fun _ => by simp [atRest]⟩
  exact ae_of_all _ fun _ => by simp only [atRest,sub_self]; exact const_action K 0

theorem classify_rest {K : Kernel d} {c : Path d} (hk : ∀ x y, 0 ≤ K x y)
    (hc : Solution K (Const _ 0) c) : ∃ s, Admissible s ∧ Same c (atRest d s) := by
  have hz : Supports 0 0 := AbsoluteGraph.zero.mpr (by norm_num)
  obtain ⟨hu,hp,_⟩ := shift hk hc (steady_solution K hz)
  let s := fun t => mean (c.m t)
  have hv : ∀ᵐ t ∂time 1, c.m t = Const (prob d) (s t) ∧
      c.q t = Const (prob d) (s t) ∧ |s t| ≤ 1 := by
    filter_upwards [hp,hc.action,hc.equation.law,
      show ∀ᵐ t ∂time 1, t ∈ Icc 0 1 from ae_restrict_mem measurableSet_Icc] with t h ha hx ht
    have hu' : c.u t = Const (prob d) 0 := hu ht
    have hm := hx.2.1
    have hg := hx.2.2.1
    change c.dm t = 0 at h
    rw [h] at hm
    have hr : c.m t = Const (prob d) (s t) := rigidity hm
    rw [hu'] at ha
    have hq := (sub_eq_zero.mp (ha.unique (const_action K 0))).symm.trans hr
    rw [hu',hq] at hg
    exact ⟨hr,hq,AbsoluteGraph.zero.mp (const_selection.mp hg)⟩
  have hs : AEStronglyMeasurable s (time 1) := by
    have he : s = fun t => ⟪c.m t,Const (prob d) 1⟫ := funext fun _ => mean_pair _
    rw [he]
    exact (hc.equation.space.2.2.1.inner_const (𝕜 := ℝ) _).aestronglyMeasurable
  exact ⟨s,⟨hs,hv.mono fun _ h => h.2.2⟩,hu,hv.mono fun _ h => h.1,hv.mono fun _ h => h.2.1⟩

end NonLocalLib.Application.M10.Flow
