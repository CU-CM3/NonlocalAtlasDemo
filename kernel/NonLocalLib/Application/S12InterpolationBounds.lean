module

public import NonLocalLib.Application.S12InterpolationMixed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Synchronized error of the tensor interpolation

A permutation places all active derivative directions at
the inner end of the tensor product. Passing partials
through the remaining directions leaves only the scalar
and two-axis estimates. The conclusion bounds the actual
partial derivatives of the difference.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι]
variable {h x : ι → ℝ} {i j : ι} {u v : ScalarMap ι}

variable {B Hmax : ℝ} {s : List ι}

theorem tensor_value (m : Mesh h Hmax) (r : Regular u)
    (hb : 0 ≤ B) (b : Order2 u B) (s : List ι) :
    BoundedBy (tensor h s u - u) (constant s*B*Hmax^2) := by
  apply assemble m hb (fun i => ⟨r.one i,r.two i i⟩) b _ le_rfl
  intro x
  rw [Pi.sub_apply,sub_self,abs_zero]
  positivity

theorem tensor_gradient (m : Mesh h Hmax) (r : Regular u)
    (hb : 0 ≤ B) (b : Order3 u B) (d : s.Nodup) (hi : i ∈ s) :
    BoundedBy (PD i (tensor h s u - u)) (constant s*B*Hmax^2) := by
  obtain ⟨t,e,_,ni,le⟩ := isolate d hi
  rw [permute e,tensor_append,tensor,tensor,(((self_V h i u).outside ni h).sub (r.one i)).pd]
  apply assemble m hb (fun k => ⟨r.two i k,r.three i k k⟩) (b i) _ le
  have a := estimate_G (m.pos i) (r.one i) (r.two i i) (r.three i i i) hb (b i i i)
  apply a.mono
  linarith only [mul_le_mul_of_nonneg_left (m.sq i) hb,mul_nonneg hb (sq_nonneg Hmax)]

theorem tensor_pure (m : Mesh h Hmax) (r : Regular u)
    (hb : 0 ≤ B) (b : Order4 u B) (d : s.Nodup) (hi : i ∈ s) :
    BoundedBy (PD i (PD i (tensor h s u - u))) (constant s*B*Hmax^2) := by
  obtain ⟨t,e,_,ni,le⟩ := isolate d hi
  have d₁ := ((self_V h i u).outside ni h).sub (r.one i)
  have d₂ := ((self_G h i u).outside ni h).sub (r.two i i)
  rw [permute e,tensor_append,tensor,tensor,d₁.pd,d₂.pd]
  apply assemble m hb (fun k => ⟨r.three i i k,r.four i i k k⟩) (b i i) _ le
  have a := estimate_H (m.pos i) (r.one i) (r.two i i) (r.three i i i)
    (r.four i i i i) hb (b i i i i)
  apply a.mono
  linarith only [mul_le_mul_of_nonneg_left (m.sq i) hb,mul_nonneg hb (sq_nonneg Hmax)]

theorem tensor_second (m : Mesh h Hmax) (r : Regular u)
    (hb : 0 ≤ B) (b : Order4 u B) (d : s.Nodup) (hi : i ∈ s) (hj : j ∈ s) :
    BoundedBy (PD j (PD i (tensor h s u - u))) (constant s*B*Hmax^2) := by
  by_cases he : i = j
  · subst j
    exact tensor_pure m r hb b d hi
  obtain ⟨t,e,ni,nj,le⟩ := isolate_pair d hi hj he
  have a := mixed_chain he h u
  have d₁ := (a.1.outside ni h).sub (r.one i)
  have d₂ := (a.2.outside nj h).sub (r.two i j)
  rw [permute e,tensor_append,tensor,tensor,tensor,d₁.pd,d₂.pd]
  exact assemble m hb (fun k => ⟨r.three i j k,r.four i j k k⟩)
    (b i j) (mixed_bound m he hb r b) le

#print axioms tensor_value
#print axioms tensor_gradient
#print axioms tensor_second

end NonLocalLib.Application.S12.Interpolation
