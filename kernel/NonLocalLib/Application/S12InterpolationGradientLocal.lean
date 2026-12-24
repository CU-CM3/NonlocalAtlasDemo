module

public import NonLocalLib.Application.S12InterpolationIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · A single first-derivative operator in the local limit

The gradient is written as an odd centered difference.
The linear Taylor term integrates to the requested partial
derivative by the identity covariance. The remainder has
an extra two powers of the horizon after integration.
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

variable {δ : ℝ}

def oddRow (i : ι) (u : ScalarMap ι) (x s : ι → ℝ) :=
  s i*((u (x+s)-u (x-s))/2)

theorem odd_average (m : SymmetricBonds ν δ) (a : ContDiff ℝ 3 u)
    (i : ι) (x : ι → ℝ) : Integrable (oddRow i u x) ν ∧
      (∫ s, oddRow i u x s ∂ν) = gradOp ν i u x := by
  have b := m.grad_integrable a (by norm_num) i x
  have c := m.grad_transformed a (by norm_num) i x continuous_neg (fun _ => norm_neg _)
  have eq : oddRow i u x = fun s => (gradRow i u x s + gradRow i u x (-s))/2 := by
    funext s
    simp only [oddRow,gradRow,inc,Pi.neg_apply,sub_eq_add_neg]
    ring
  rw [eq]
  refine ⟨(b.add c).div_const _,?_⟩
  rw [integral_div,integral_add b c,m.flip]
  unfold gradOp
  ring

theorem first_moment (m : SymmetricBonds ν δ) (u : ScalarMap ι) (i : ι) (x : ι → ℝ) :
    Integrable (fun s => s i*D1 s u x) ν ∧
    (∫ s, s i*D1 s u x ∂ν) = PD i u x := by
  let f (j : ι) (s : ι → ℝ) := (s i*s j)*PD j u x
  have b (j : ι) (_ : j ∈ Finset.univ) : Integrable (f j) ν :=
    (m.toMoment.coordinate_int i j).mul_const _
  have eq : (fun s => s i*D1 s u x) = fun s => ∑ j, f j s := by
    funext s
    simp only [D1,f,Finset.mul_sum,mul_assoc]
  rw [eq]
  refine ⟨integrable_finsetSum _ b,?_⟩
  rw [integral_finsetSum _ b]
  simp only [f,integral_mul_const,m.covariance,unitEntry]
  simp [ite_mul]

theorem grad_local (m : SymmetricBonds ν δ) (c : ContDiff ℝ 3 u)
    (b : Order3 u B) (hb : 0 ≤ B) (i : ι) (x : ι → ℝ) :
    |gradOp ν i u x - PD i u x| ≤ dim ι^4*B*δ^2 := by
  have hd := dim_nonneg ι
  obtain ⟨qi,qe⟩ := odd_average m c i x
  obtain ⟨li,le⟩ := first_moment m u i x
  rw [← qe,← le,show dim ι^4*B*δ^2 = dim ι*(dim ι^3*B)*δ^2 by ring]
  apply m.remainder qi li (by positivity)
  intro s
  rw [oddRow,← mul_sub,abs_mul]
  exact (mul_le_mul (coordinate_bound s i) (centered_first c b hb x s)
    (abs_nonneg _) (norm_nonneg _)).trans_eq (by ring)

#print axioms grad_local

end NonLocalLib.Application.S12.Interpolation
