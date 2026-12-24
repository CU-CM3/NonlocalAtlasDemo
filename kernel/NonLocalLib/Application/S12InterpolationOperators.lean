module

public import NonLocalLib.Application.S12InterpolationKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Single-gradient and centered bond integrals

Leng et al. (2020), (5) and (7), and the paired form of
(42). For a component, one first difference is multiplied
by a bond coordinate. For the projected second-order
operator we use the symmetric pair, which remains
integrable for kernels with infinite first moment.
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

def gradRow (i : ι) (u : ScalarMap ι) (x s : ι → ℝ) :=
  s i * inc s u x

def gradOp (ν : Measure (ι → ℝ)) (i : ι) (u : ScalarMap ι) (x : ι → ℝ) :=
  ∫ s, gradRow i u x s ∂ν

def pairRow (i j : ι) (u : ScalarMap ι) (x s : ι → ℝ) :=
  (s i*s j / lengthSq s) * ((u (x+s)+u (x-s)-2*u x)/2)

def pairOp (ν : Measure (ι → ℝ)) (i j : ι) (u : ScalarMap ι) (x : ι → ℝ) :=
  ∫ s, pairRow i j u x s ∂ν

omit [DecidableEq ι] in
theorem Lip.row_bound (d : Lip u M) (i : ι) (x s : ι → ℝ) :
    |gradRow i u x s| ≤ M*‖s‖^2 := by
  rw [gradRow,abs_mul]
  exact (mul_le_mul (coordinate_bound s i) (d.shift s x) (abs_nonneg _) (norm_nonneg _)).trans_eq
    (by ring)

omit [DecidableEq ι] in
theorem Lip.grad_int (d : Lip u M) (m : Moment ν) (hm : 0 ≤ M) (i : ι) (x : ι → ℝ) :
    Integrable (gradRow i u x) ν := by
  have c := d.cont
  exact m.integrable (by change (ι → ℝ) → ℝ at u; unfold gradRow inc; fun_prop) (d.row_bound i x) hm

omit [DecidableEq ι] in
theorem Lip.grad_bound (d : Lip u M) (m : Moment ν) (hm : 0 ≤ M) (i : ι) (x : ι → ℝ) :
    |gradOp ν i u x| ≤ M*dim ι :=
  m.estimate (d.grad_int m hm i x) (d.row_bound i x) hm

theorem HessBound.pair_bound (d : HessBound u B) (hb : 0 ≤ B)
    (i j : ι) (x s : ι → ℝ) : |pairRow i j u x s| ≤ dim ι^2*B/2*‖s‖^2 := by
  rw [pairRow,abs_mul,abs_div _ 2,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_of_le_one_left (by positivity) (bond_factor s i j)).trans
    ((div_le_div_of_nonneg_right (d.central hb s x) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))

theorem HessBound.pair_int (d : HessBound u B) (m : Moment ν) (hb : 0 ≤ B)
    (c : Continuous u) (i j : ι) (x : ι → ℝ) : Integrable (pairRow i j u x) ν :=
  m.integrable (by change (ι → ℝ) → ℝ at u; unfold pairRow lengthSq; fun_prop) (d.pair_bound hb i j x) (by positivity)

theorem HessBound.pair_estimate (d : HessBound u B) (m : Moment ν) (hb : 0 ≤ B)
    (c : Continuous u) (i j : ι) (x : ι → ℝ) :
    |pairOp ν i j u x| ≤ dim ι^2*B/2*dim ι :=
  m.estimate (d.pair_int m hb c i j x) (d.pair_bound hb i j x) (by positivity)

theorem HessBound.grad_lip (d : HessBound u B) (m : Moment ν) (hb : 0 ≤ B)
    (a : Lip u M) (hm : 0 ≤ M) (i : ι) :
    Lip (gradOp ν i u) (dim ι^3*B) := by
  intro x y
  unfold gradOp
  rw [← integral_sub (a.grad_int m hm i y) (a.grad_int m hm i x)]
  have v := (a.grad_int m hm i y).sub (a.grad_int m hm i x)
  have e (s : ι → ℝ) : |(gradRow i u y - gradRow i u x) s| ≤
      dim ι^2*B*‖y-x‖*‖s‖^2 := by
    rw [Pi.sub_apply,gradRow,gradRow,← mul_sub,abs_mul]
    exact (mul_le_mul (coordinate_bound s i) (d.cross hb s x y)
      (abs_nonneg _) (norm_nonneg _)).trans_eq (by ring)
  exact (m.estimate v e (by positivity)).trans_eq (by ring)

#print axioms HessBound.grad_lip

end NonLocalLib.Application.S12.Interpolation
