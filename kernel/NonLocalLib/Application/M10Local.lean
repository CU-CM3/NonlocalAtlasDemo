module

public import NonLocalLib.Application.M10Classification
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# M10, Definition 2 and regularity of stationary paths

The trace of the second weak derivative is the periodic Laplacian.
Each solution constructed here is differentiable in time even with
values in spatial L² and both spatial Hessians are zero.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.M10.Flow

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase TorusFields AbsoluteGraph RadialMass

variable {d : ℕ}

abbrev Hess (d : ℕ) := Fin d → Vector d
abbrev Jet (d : ℕ) := Field d × Vector d
abbrev Jet2 (d : ℕ) := Jet d × Hess d

def Second (p : Vector d) (b : Hess d) := ∀ i, (grad d).test (p i) (b i)
def trace2 (b : Hess d) : Field d := ∑ i, (b i) i

def Strong (c : Path d) : Prop :=
  StateL2 1 c ∧ (∀ t, HasDerivAt c.u (0 : Field d) t) ∧
  MemLp (fun _ : ℝ => (0 : Field d)) ∞ (time 1) ∧
  MemLp c.u ∞ (time 1) ∧ MemLp c.m ∞ (time 1) ∧ MemLp c.dm ∞ (time 1) ∧
  MemLp c.q ∞ (time 1) ∧
  ∃ b a : ℝ → Hess d, MemLp b 2 (time 1) ∧ MemLp a 2 (time 1) ∧
    ∀ᵐ t ∂time 1, Second (c.du t) (b t) ∧ Second (c.dm t) (a t)

structure LocalSolution (a : Field d) (c : Path d) : Prop where
  initial : c.u 0 = a
  trace : ContinuousOn c.u (Icc 0 1)
  space : StateL2 1 c
  pde : Tested (grad d) 1 c
  chemical : ∃ b : ℝ → Hess d, MemLp b 2 (time 1) ∧
    ∀ᵐ t ∂time 1, (grad d).test (c.u t) (c.du t) ∧ (grad d).test (c.m t) (c.dm t) ∧
      Second (c.du t) (b t) ∧ selection Supports (c.u t) (c.q t) ∧
      c.m t = -trace2 (b t) + c.q t

theorem second_zero : Second (0 : Vector d) 0 := by
  intro i
  change (grad d).test 0 0
  rw [← const_at_zero (prob d)]
  exact grad_const 0

theorem strong_steady (d : ℕ) (r s : ℝ) : Strong (steady d r s) := by
  exact ⟨⟨memLp_const _,memLp_const _,memLp_const _,memLp_const _,memLp_const _⟩,
    fun t => hasDerivAt_const t _,memLp_const _,memLp_const _,memLp_const _,memLp_const _,
    memLp_const _,fun _ => 0,fun _ => 0,memLp_const _,memLp_const _,
    ae_of_all _ fun _ => ⟨second_zero,second_zero⟩⟩

theorem local_steady {r s : ℝ} (hs : Supports r s) :
    LocalSolution (Const (prob d) r) (steady d r s) := by
  have he := (steady_solution (d := d) (fun _ _ => 0) hs).equation
  refine ⟨rfl,he.trace,he.space,he.pde,fun _ => 0,memLp_const _,ae_of_all _ fun _ =>
    ⟨grad_const _,grad_const _,second_zero,const_selection.mpr hs,?_⟩⟩
  simp [trace2,steady,flat]

end NonLocalLib.Application.M10.Flow
