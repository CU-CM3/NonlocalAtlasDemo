module

public import NonLocalLib.Application.S12InterpolationPath
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Existence of the first and second ordered spline partials

The partial derivatives used in the estimates are genuine
line derivatives at every point. A separate stability bound
also applies to interpolation of a function having just
first partials, as needed for the projected dilatation.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

theorem partial_RK (m : Mesh h Hmax) (u : ScalarMap ι) (i : ι) :
    Partial i (RK h u) (PD i (RK h u)) := by
  have d : (axes ι).Nodup := Finset.nodup_toList _
  obtain ⟨t,e,_,ni,_⟩ := isolate d (show i ∈ axes ι by simp [axes])
  have a := (self_V h i u).outside ni h
  rw [← tensor_RK m.pos,permute e,tensor_append,tensor,tensor,a.pd]
  exact a

theorem second_RK (m : Mesh h Hmax) (u : ScalarMap ι) (i j : ι) :
    Partial j (PD i (RK h u)) (PD j (PD i (RK h u))) := by
  have d : (axes ι).Nodup := Finset.nodup_toList _
  have hi : i ∈ axes ι := by simp [axes]
  have hj : j ∈ axes ι := by simp [axes]
  rw [← tensor_RK m.pos]
  by_cases k : i = j
  · subst j
    obtain ⟨t,e,_,ni,_⟩ := isolate d hi
    have a := (self_V h i u).outside ni h
    have b := (self_G h i u).outside ni h
    rw [permute e,tensor_append,tensor,tensor,a.pd,b.pd]
    exact b
  obtain ⟨t,e,ni,nj,_⟩ := isolate_pair d hi hj k
  have a := ((mixed_chain k h u).1.outside ni h)
  have b := ((mixed_chain k h u).2.outside nj h)
  rw [permute e,tensor_append,tensor,tensor,tensor,a.pd,b.pd]
  exact b

omit [Fintype ι] in
theorem tensor_stable (h : ι → ℝ) (a : BoundedBy u B) (l : List ι) :
    BoundedBy (tensor h l u) B := by
  induction l with
  | nil => exact a
  | cons j s ih =>
    intro x
    exact stable (h j) (f := line j (tensor h s u) x) (fun _ => ih _) (x j)

theorem AxisBound.project (m : Mesh h Hmax) (a : AxisBound u B)
    (hb : 0 ≤ B) : AxisBound (RK h u) (4*B) := by
  intro i
  refine ⟨partial_RK m u i,?_⟩
  have d : (axes ι).Nodup := Finset.nodup_toList _
  obtain ⟨t,e,_,ni,_⟩ := isolate d (show i ∈ axes ι by simp [axes])
  have k := (self_V h i u).outside ni h
  rw [← tensor_RK m.pos,permute e,tensor_append,tensor,tensor,k.pd]
  exact tensor_stable h (control_G (m.pos i) (a i).1 hb (a i).2) _

theorem error_first (m : Mesh h Hmax) (r : Regular u) (hb : 0 ≤ B)
    (b : Order3 u B) : AxisBound (RK h u-u) (C0 ι*B*Hmax^2) := by
  intro i
  have e := (partial_RK m u i).sub (r.one i)
  refine ⟨by rw [e.pd]; exact e,?_⟩
  have a := tensor_gradient m r hb b (s := axes ι) (Finset.nodup_toList _)
    (show i ∈ axes ι by simp [axes])
  rw [tensor_RK m.pos] at a
  simpa only [C0,dim,constant,axes,Finset.length_toList,Finset.card_univ] using a

def HessBound (u : ScalarMap ι) (B : ℝ) :=
  ∀ i, Partial i u (PD i u) ∧ AxisBound (PD i u) B

theorem error_second (m : Mesh h Hmax) (r : Regular u) (hb : 0 ≤ B)
    (b : Order4 u B) : HessBound (RK h u-u) (C0 ι*B*Hmax^2) := by
  intro i
  have e := (partial_RK m u i).sub (r.one i)
  refine ⟨by rw [e.pd]; exact e,fun j => ?_⟩
  have d := (second_RK m u i j).sub (r.two i j)
  refine ⟨by rw [e.pd,d.pd]; exact d,?_⟩
  have a := tensor_second m r hb b (s := axes ι) (Finset.nodup_toList _)
    (show i ∈ axes ι by simp [axes]) (show j ∈ axes ι by simp [axes])
  rw [tensor_RK m.pos] at a
  simpa only [C0,dim,constant,axes,Finset.length_toList,Finset.card_univ] using a

#print axioms error_second
#print axioms AxisBound.project

end NonLocalLib.Application.S12.Interpolation
