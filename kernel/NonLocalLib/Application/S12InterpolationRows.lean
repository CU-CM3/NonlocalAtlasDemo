module

public import NonLocalLib.Application.S12InterpolationDifferences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · The inner projection error before integrating a bond

In (45) the projected dilatation includes both interpolation
operators. For a fixed bond s we first estimate the error
of the inner translated function. Bounding its variation
between two base points avoids moving derivatives through
the singular kernel. Only the fourth derivatives of the
original displacement enter the bound.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

def rowError (h s : ι → ℝ) (u : ScalarMap ι) :=
  RK h (inc s (RK h u)) - inc s u

theorem RK_sub (m : Mesh h Hmax) (u v : ScalarMap ι) :
    RK h (u-v) = RK h u - RK h v := by
  simp only [← tensor_RK m.pos,tensor_sub]

theorem row_split (m : Mesh h Hmax) (s : ι → ℝ) (u : ScalarMap ι) :
    rowError h s u = RK h (inc s (RK h u-u)) + (RK h (inc s u)-inc s u) := by
  have e : inc s (RK h u-u) = inc s (RK h u)-inc s u := by
    funext x; simp only [inc,Pi.sub_apply];ring
  rw [rowError,e,RK_sub m,sub_add_sub_cancel]

theorem row_bound (m : Mesh h Hmax) (r : Regular u) (hb : 0 ≤ B)
    (b : Order4 u B) (s : ι → ℝ) :
    Lip (rowError h s u) (5*dim ι^2*(C0 ι*B*Hmax^2)*‖s‖) := by
  have hd := dim_nonneg ι
  have hc := C0_nonneg ι
  have k := error_second m r hb b
  have f := (k.shift (by positivity) s).project m (by positivity)
  have l := error_first m (r.shift s) (by positivity) (third_inc r b hb s)
  have a := f.lip (by positivity)
  have g := l.lip (by positivity)
  rw [row_split m]
  intro x y
  simp only [Pi.add_apply]
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (a x y) (g x y)).trans_eq (by ring))

#print axioms row_bound

end NonLocalLib.Application.S12.Interpolation
