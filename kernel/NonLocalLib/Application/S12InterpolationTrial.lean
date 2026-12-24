module

public import NonLocalLib.Application.S12InterpolationFiniteLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Derivative bounds for arbitrary bounded RK coefficients

For the discrete solutions in (27) and (28), no smoothness
is imposed on the coefficient arrays. These elementary
bounds depend inversely on the mesh. They will only be
used for integrability and exact linearity on trial fields.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

open MeasureTheory

variable {ν : Measure (ι → ℝ)}

def inverseScale (h : ι → ℝ) := ∑ j, 2 / h j

omit [DecidableEq ι] in
theorem inverse_nonneg (m : Mesh h Hmax) : 0 ≤ inverseScale h :=
  Finset.sum_nonneg fun j _ => div_nonneg (by norm_num) (m.pos j).le

omit [DecidableEq ι] in
theorem inverse_le (m : Mesh h Hmax) (i : ι) : 2 / h i ≤ inverseScale h :=
  Finset.single_le_sum (f := fun j => 2 / h j)
    (fun j _ => div_nonneg (by norm_num) (m.pos j).le) (Finset.mem_univ i)

theorem bounded_gradient (m : Mesh h Hmax) (b : BoundedBy u B) (hb : 0 ≤ B) (i : ι) :
    BoundedBy (G h i u) (inverseScale h * B) := by
  intro x
  have d : Bound (data (h i) (x i) (line i u x)) B := four fun _ _ => b _
  have a := slope_bound (coord_mem _ _).1 (coord_mem _ _).2.le d
    (t := localCoord (h i) (x i))
  change |gradient (h i) (line i u x) (x i)| ≤ _
  rw [gradient,abs_div,abs_of_pos (m.pos i)]
  exact (div_le_div_of_nonneg_right a (m.pos i).le).trans
    ((show 2*B/h i = 2/h i * B by ring).le.trans
      (mul_le_mul_of_nonneg_right (inverse_le m i) hb))

theorem bounded_curvature (m : Mesh h Hmax) (b : BoundedBy u B) (hb : 0 ≤ B) (i : ι) :
    BoundedBy (H h i u) (inverseScale h * (inverseScale h * B)) := by
  intro x
  have d : Bound (data (h i) (x i) (line i u x)) B := four fun _ _ => b _
  have a := curvature_bound (coord_mem _ _).1 (coord_mem _ _).2.le d
    (t := localCoord (h i) (x i))
  change |second (h i) (line i u x) (x i)| ≤ _
  rw [second,abs_div,abs_of_pos (sq_pos_of_pos (m.pos i)),← mul_assoc,← sq]
  have p := pow_le_pow_left₀ (div_nonneg (by norm_num) (m.pos i).le) (inverse_le m i) 2
  exact (div_le_div_of_nonneg_right a (sq_nonneg _)).trans
    ((show 4*B/h i^2 = (2/h i)^2*B by ring).le.trans (mul_le_mul_of_nonneg_right p hb))

theorem trial_axis (m : Mesh h Hmax) (b : BoundedBy u B) (hb : 0 ≤ B) :
    AxisBound (RK h u) (inverseScale h * B) := by
  intro i
  refine ⟨partial_RK m u i,?_⟩
  have d : (axes ι).Nodup := Finset.nodup_toList _
  obtain ⟨t,e,_,ni,_⟩ := isolate d (show i ∈ axes ι by simp [axes])
  have k := (self_V h i u).outside ni h
  rw [← tensor_RK m.pos,permute e,tensor_append,tensor,tensor,k.pd]
  exact tensor_stable h (bounded_gradient m b hb i) _

theorem trial_hessian (m : Mesh h Hmax) (b : BoundedBy u B) (hb : 0 ≤ B) :
    HessBound (RK h u) (inverseScale h * (inverseScale h * B)) := by
  intro i
  refine ⟨partial_RK m u i,fun j => ⟨second_RK m u i j,?_⟩⟩
  have d : (axes ι).Nodup := Finset.nodup_toList _
  have hi : i ∈ axes ι := by simp [axes]
  have hj : j ∈ axes ι := by simp [axes]
  rw [← tensor_RK m.pos]
  by_cases k : i = j
  · subst j
    obtain ⟨t,e,_,ni,_⟩ := isolate d hi
    have a := (self_V h i u).outside ni h
    have p := (self_G h i u).outside ni h
    rw [permute e,tensor_append,tensor,tensor,a.pd,p.pd]
    exact tensor_stable h (bounded_curvature m b hb i) _
  obtain ⟨t,e,ni,nj,_⟩ := isolate_pair d hi hj k
  have a := ((mixed_chain k h u).1.outside ni h)
  have p := ((mixed_chain k h u).2.outside nj h)
  rw [permute e,tensor_append,tensor,tensor,tensor,a.pd,p.pd]
  exact tensor_stable h (bounded_gradient m (bounded_gradient m b hb j)
    (mul_nonneg (inverse_nonneg m) hb) i) _

#print axioms trial_axis
#print axioms trial_hessian

end NonLocalLib.Application.S12.Interpolation
