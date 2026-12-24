module

public import NonLocalLib.Application.S12InterpolationOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Moving a finite interpolation stencil through a bond integral

For a fixed base point only the neighboring rectangle of
integer sites enters. Interchanging this finite sum with the
integral gives an exact formula for the projected divergence
component. Its difference from the original divergence is
represented by a single integrable error row.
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

theorem RK_finite (m : Mesh h Hmax) (u : ScalarMap ι) (x : ι → ℝ) :
    RK h u x = ∑ k ∈ rectangle h x, shape h k x * u (lattice h k) :=
  tsum_eq_sum (fun k hk => by rw [zero_outside m.pos hk,zero_mul])

theorem exchange (m : Mesh h Hmax) (q : Moment ν) (a : Lip u B)
    (hb : 0 ≤ B) (j : ι) (x : ι → ℝ) :
    Integrable (fun s => s j * RK h (inc s u) x) ν ∧
    RK h (gradOp ν j u) x = ∫ s, s j * RK h (inc s u) x ∂ν := by
  let f (k : ι → ℤ) (s : ι → ℝ) := shape h k x * gradRow j u (lattice h k) s
  have finite (k : ι → ℤ) (_ : k ∈ rectangle h x) : Integrable (f k) ν :=
    (a.grad_int q hb _ _).const_mul _
  have e : (fun s => s j * RK h (inc s u) x) =
      fun s => ∑ k ∈ rectangle h x, f k s := by
    funext s
    rw [RK_finite m,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold f gradRow
    ring
  rw [e,RK_finite m,integral_finsetSum _ finite]
  constructor
  · exact integrable_finsetSum _ finite
  apply Finset.sum_congr rfl
  intro k _
  exact (integral_const_mul _ _).symm

def dilationError (ν : Measure (ι → ℝ)) (h : ι → ℝ) (j : ι) (u : ScalarMap ι) :=
  RK h (gradOp ν j (RK h u)) - gradOp ν j u

theorem projected_difference (m : Mesh h Hmax) (q : Moment ν)
    (a : AxisBound u B) (hb : 0 ≤ B) (j : ι) (x : ι → ℝ) :
    Integrable (fun s => s j * rowError h s u x) ν ∧
    dilationError ν h j u x = ∫ s, s j * rowError h s u x ∂ν := by
  have hd := dim_nonneg ι
  have r := (a.project m hb).lip (by positivity)
  obtain ⟨l,e⟩ := exchange m q r (by positivity) j x
  have t := (a.lip hb).grad_int q (by positivity) j x
  have g : (fun s => s j * rowError h s u x) =
      fun s => s j * RK h (inc s (RK h u)) x - gradRow j u x s := by
    funext s
    rw [rowError,Pi.sub_apply,mul_sub,gradRow]
  rw [g,dilationError,Pi.sub_apply,e,integral_sub l t]
  exact ⟨l.sub t,rfl⟩

theorem projected_lip (m : Mesh h Hmax) (q : Moment ν)
    (a : AxisBound u M) (hm : 0 ≤ M)
    (r : Regular u) (hb : 0 ≤ B) (b : Order4 u B) (j : ι) :
    Lip (dilationError ν h j u) (5*dim ι^3*(C0 ι*B*Hmax^2)) := by
  have hd := dim_nonneg ι
  have hc := C0_nonneg ι
  intro x y
  obtain ⟨iy,ey⟩ := projected_difference m q a hm j y
  obtain ⟨ix,ex⟩ := projected_difference m q a hm j x
  rw [ey,ex,← integral_sub iy ix]
  have e (s : ι → ℝ) :
      |s j * rowError h s u y - s j * rowError h s u x| ≤
        5*dim ι^2*(C0 ι*B*Hmax^2)*‖y-x‖*‖s‖^2 := by
    rw [← mul_sub,abs_mul]
    exact (mul_le_mul (coordinate_bound s j) (row_bound m r hb b s x y)
      (abs_nonneg _) (norm_nonneg _)).trans_eq (by ring)
  exact (q.estimate (iy.sub ix) e (by positivity)).trans_eq (by ring)

#print axioms projected_lip

end NonLocalLib.Application.S12.Interpolation
