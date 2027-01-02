module

public import NonLocalLib.Kernel.AbsoluteGraph
public import NonLocalLib.Kernel.PhaseBalance
public import NonLocalLib.Kernel.PhasePointwise
public import NonLocalLib.Kernel.TorusRadius
public import NonLocalLib.Kernel.TorusRigidity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# M10, Definition 1 for zero drift and zero smooth perturbation

The equation is imposed on all periodic H¹ tests. We record both
representations of the bond term used in the paper (pp. 631–632).
For this example the potential is the absolute value. The time interval
is [0,1] and the torus has unit periods.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.M10.Flow

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase TorusFields AbsoluteGraph RadialMass

variable {d : ℕ}

abbrev Path (d : ℕ) := Curve (prob d) (Vector d)
abbrev Kernel (d : ℕ) := Space d → Space d → ℝ

def steady (d : ℕ) (r s : ℝ) := flat (prob d) (Vector d) r s

structure Solution (K : Kernel d) (a : Field d) (c : Path d) : Prop where
  initial : c.u 0 = a
  equation : Weak (grad d) K Supports 1 c
  action : ∀ᵐ t ∂time 1, Action K (c.u t) (c.m t-c.q t)

theorem graph_mono : Nondecreasing Supports := fun _ _ _ _ ha hb => AbsoluteGraph.mono ha hb

variable {K : Kernel d} {c e : Path d} {a : Field d} {r s : ℝ}

theorem steady_solution (K : Kernel d) (hs : Supports r s) :
    Solution K (Const (prob d) r) (steady d r s) := by
  refine ⟨rfl,flat_weak grad_const K 1 hs,ae_of_all _ fun t => ?_⟩
  change Action K (Const (prob d) r) (Const (prob d) s-Const (prob d) s)
  rw [sub_self]
  exact const_action K r

def Same (c e : Path d) : Prop :=
  EqOn c.u e.u (Icc 0 1) ∧ c.m =ᵐ[time 1] e.m ∧ c.q =ᵐ[time 1] e.q

theorem single (hk : ∀ x y, 0 ≤ K x y)
    (hs : Supports r s) (h₁ : ∀ z, Supports r z → z = s)
    (hc : Solution K (Const (prob d) r) c) : Same c (steady d r s) := by
  obtain ⟨hu,hm,hq⟩ := unique_flat zero_lt_one grad_const hk graph_mono hs h₁
    (hc.equation.integrated zero_le_one) hc.initial
  exact ⟨fun _ ht => hu _ ht,hm,hq⟩

theorem shift (hk : ∀ x y, 0 ≤ K x y) (hc : Solution K a c) (he : Solution K a e) :
    EqOn c.u e.u (Icc 0 1) ∧ c.dm =ᵐ[time 1] e.dm ∧
    ∀ᵐ t ∂time 1, ∃ s, c.m t - e.m t = Const (prob d) s ∧
      c.q t - e.q t = Const (prob d) s := by
  obtain ⟨hu,hp⟩ := uniqueness zero_lt_one hk graph_mono
    (hc.equation.integrated zero_le_one) (he.equation.integrated zero_le_one)
    (hc.initial.trans he.initial.symm)
  refine ⟨hu,hp,?_⟩
  filter_upwards [hp,hc.action,he.action,hc.equation.law,he.equation.law,
    show ∀ᵐ t ∂time 1, t ∈ Icc 0 1 from ae_restrict_mem measurableSet_Icc]
    with t ht ha hb hx hy h
  rw [hu h] at ha
  have hd := ha.unique hb
  have hm := hx.2.1
  rw [ht] at hm
  have hs := same_grad hm hy.2.1
  refine ⟨_,hs,Eq.trans ?_ hs⟩
  calc
    c.q t - e.q t = c.m t - (c.m t - c.q t) - e.q t := by abel
    _ = c.m t - e.m t := by rw [hd]; abel

end NonLocalLib.Application.M10.Flow
