module

public import NonLocalLib.Application.S12InterpolationFields
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Pointwise consistency with the actual nested projection

Leng et al. (2020), pp. 16–19, Eqs. (42)–(50). Bounds on
lower partials are used for integrability alone. Only the
fourth derivative bound enters the final estimate, and
the constants are independent of the horizon and the grid.
This estimate also applies with positive atomic bond measures.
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

variable {U : Displacement ι}

theorem divergence_exact (q : Moment ν) (d : ∀ j, Data (U j) M B)
    (hm : 0 ≤ M) : Lip (divergence ν U) (dim ι*(dim ι^3*M)) := by
  have hd := dim_nonneg ι
  exact sum_lip (W := fun j => gradOp ν j (U j))
    (fun j => (d j).hessian.grad_lip q hm ((d j).axis.lip hm) (by positivity) j)

theorem divergence_difference (m : Mesh h Hmax) (q : Moment ν)
    (d : ∀ j, Data (U j) M B) (hm : 0 ≤ M) (hb : 0 ≤ B) :
    Lip (RK h (divergence ν (project h U)) - divergence ν U)
      (dim ι*(5*dim ι^3*(C0 ι*B*Hmax^2))) := by
  have e : RK h (divergence ν (project h U)) - divergence ν U =
      fun y => ∑ j, dilationError ν h j (U j) y := by
    unfold divergence project dilationError
    simp only [← tensor_RK m.pos]
    rw [tensor_sum h (axes ι) Finset.univ
      (fun j => gradOp ν j (tensor h (axes ι) (U j)))]
    funext y
    simp only [Pi.sub_apply,Finset.sum_sub_distrib]
  rw [e]
  exact sum_lip (W := fun j => dilationError ν h j (U j))
    (fun j => projected_lip m q (d j).axis hm (smooth (d j).smooth) hb (d j).fourth j)

omit [DecidableEq ι] in
theorem grad_difference (q : Moment ν) (d : Lip (u-v) B) (hb : 0 ≤ B)
    (l : Lip v M) (hm : 0 ≤ M) (i : ι) (x : ι → ℝ) :
    |gradOp ν i u x-gradOp ν i v x| ≤ B*dim ι := by
  have a := d.grad_int q hb i x
  have b := l.grad_int q hm i x
  have k : gradRow i u x = gradRow i (u-v) x + gradRow i v x := by
    funext s
    simp only [gradRow,inc,Pi.sub_apply,Pi.add_apply]
    ring
  have e : gradOp ν i u x - gradOp ν i v x = gradOp ν i (u-v) x := by
    unfold gradOp
    simp only [k,Pi.add_apply]
    rw [integral_add a b,add_sub_cancel_right]
  rw [e]
  exact d.grad_bound q hb i x

theorem composite_bound (m : Mesh h Hmax) (q : Moment ν)
    (d : ∀ j, Data (U j) M B) (hm : 0 ≤ M) (hb : 0 ≤ B)
    (i : ι) (x : ι → ℝ) :
    |gradOp ν i (RK h (divergence ν (project h U))) x - gradOp ν i (divergence ν U) x| ≤
      5*dim ι^5*(C0 ι*B*Hmax^2) := by
  have hd := dim_nonneg ι
  have hc := C0_nonneg ι
  exact (grad_difference q (divergence_difference m q d hm hb) (by positivity)
    (divergence_exact q d hm) (by positivity) i x).trans_eq (by ring)

def coeff (ι : Type*) [Fintype ι] (α β : ℝ) :=
  (|α| * (dim ι^4/2)+|β| * (5*dim ι^5))*C0 ι

theorem coeff_nonneg (ι : Type*) [Fintype ι] (α β : ℝ) : 0 ≤ coeff ι α β := by
  unfold coeff
  have hd := dim_nonneg ι
  have hc := C0_nonneg ι
  positivity

theorem pointwise (m : Mesh h Hmax) (q : Moment ν)
    (d : ∀ j, Data (U j) M B) (hm : 0 ≤ M) (hb : 0 ≤ B)
    (α β : ℝ) (i : ι) (x : ι → ℝ) :
    |projectedOp ν h α β U i x - exactOp ν α β U i x| ≤
      coeff ι α β * B * Hmax^2 := by
  rw [projectedOp,exactOp,add_sub_add_comm,← mul_sub,← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (bonds_bound d m q hm hb i x) (abs_nonneg α))
    (mul_le_mul_of_nonneg_left (composite_bound m q d hm hb i x) (abs_nonneg β))).trans_eq
      (by unfold coeff;ring)

#print axioms composite_bound
#print axioms pointwise

end NonLocalLib.Application.S12.Interpolation
