module
public import NonLocalLib.Kernel.LocalTraceMap
public import NonLocalLib.Kernel.GenuineGeometry
public import NonLocalLib.Application.P19Strain
public import NonLocalLib.Application.P18ScalarVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · A diagonal embedding preserves both one-sided traces and the entire jump set
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Application.P19.IntegralGeometry
open NonLocalLib.Application.P19.BoundedDeformation
variable {D J U : Set (Body 2)} {u w : Body 2 → ℝ} {q e x n : Body 2}
variable {M K a β : ℝ} {W f : ℝ → ℝ} {c : ℝ≥0∞}

def duplicate : ℝ →L[ℝ] Body 2 :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (∑ i, (axes 2) i)

theorem duplicate_axis (t : ℝ) (i : Fin 2) : ⟪duplicate t,(axes 2) i⟫ = t := by
  change ⟪t • ∑ j, (axes 2) j,(axes 2) i⟫ = t
  simp only [real_inner_smul_left,sum_inner,OrthonormalBasis.inner_eq_ite]
  simp

theorem duplicate_inj : Function.Injective duplicate := by
  intro a b h
  simpa only [duplicate_axis] using congrArg (fun y => ⟪y,(axes 2) 0⟫) h

theorem duplicate_int (hi : IntegrableOn u D) :
    IntegrableOn (fun y => duplicate (u y)) D :=
  Integrable.smul_const hi _

theorem duplicate_read (ho : IsOpen D) (hi : IntegrableOn u D) (hx : x ∈ D)
    {p : Body 2} (h : capTrace (fun y => duplicate (u y)) x n p) (i : Fin 2) :
    capTrace u x n ⟪p,(axes 2) i⟫ := by
  have H := h.map_on ho hx (duplicate_int hi) (innerSL ℝ ((axes 2) i)).lipschitzWith
  change capTrace (fun y => ⟪(axes 2) i,duplicate (u y)⟫) x n ⟪(axes 2) i,p⟫ at H
  simpa only [real_inner_comm _ ((axes 2) i),duplicate_axis] using H

theorem duplicate_set (ho : IsOpen D) (hi : IntegrableOn u D) :
    jumpSet D (fun y => duplicate (u y)) = genuineJump D u := by
  ext x
  constructor
  · rintro ⟨hx,n,p,m,hn,hpm,hp,hm⟩
    have h : ∃ i, ⟪p,(axes 2) i⟫ ≠ ⟪m,(axes 2) i⟫ := by
      by_contra! he
      apply hpm
      apply (axes 2).repr.injective
      ext i
      simp only [OrthonormalBasis.repr_apply_apply,real_inner_comm _ ((axes 2) i),he]
    obtain ⟨i,hi'⟩ := h
    exact ⟨hx,n,_,_,hn,hi',duplicate_read ho hi hx hp i,duplicate_read ho hi hx hm i⟩
  · rintro ⟨hx,n,p,m,hn,hpm,hp,hm⟩
    exact ⟨hx,n,_,_,hn,duplicate_inj.ne hpm,hp.map_on ho hx hi duplicate.lipschitzWith,
      hm.map_on ho hx hi duplicate.lipschitzWith⟩

#print axioms duplicate_axis
#print axioms duplicate_inj
#print axioms duplicate_int
#print axioms duplicate_read
#print axioms duplicate_set

end NonLocalLib.Application.P18.ScalarSections
