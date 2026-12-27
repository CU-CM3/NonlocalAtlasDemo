module

public import NonLocalLib.Application.N16JacobiPrimitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exact finite-radius formula on a diameter
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Jacobi
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped Real RealInnerProductSpace
open NonLocalLib.Kernel

variable {s t a b c d w p q x y z r R δ ε : ℝ} {i j k m n : ℕ}

theorem center (hs : 0 < s) (hl : s < 1) (ht : 0 < t) (hx : (√t)⁻¹ ≤ x) :
    2 * part s t 0 x = primitive s (t*x^2) := by
  let a := (√t)⁻¹
  have ha : 0 < a := by unfold a;positivity
  have he : t*a^2 = 1 := by
    rw [show a = (√t)⁻¹ from rfl,inv_pow,Real.sq_sqrt ht.le,mul_inv_cancel₀ ht.ne']
  have hl' (y : ℝ) (hy : a ≤ y) : 1 ≤ t*y^2 :=
    he.ge.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hy 2) ht.le)
  have hc := (primitive_cont hs hl).comp
    (f:=fun y => t*y^2) (s:=Icc a x) (by fun_prop) (fun y hy => hl' y hy.1)
  have hd (y : ℝ) (hy : a ≤ y) := (part_deriv hs ht 0 (ha.trans_le hy)).const_mul 2
  apply same_deriv (F:=fun y => 2*part s t 0 y) (G:=fun y => primitive s (t*y^2))
    (a:=a) hx (fun y hy => (hd y hy.1).continuousAt.continuousWithinAt) hc
  · intro y hy
    have hp := ha.trans hy.1
    have hm : 1 < t*y^2 := by rw [← he];exact mul_lt_mul_of_pos_left (by nlinarith [hy.1]) ht
    refine ⟨_,hd y hy.1.le,?_⟩
    have h := (primitive_deriv hs hl hm).comp y ((hasDerivAt_pow 2 y).const_mul t)
    convert h using 1
    · rfl
    simp only [quad,mul_zero,zero_mul,add_zero,posPow_of_pos s (sub_pos.mpr hm),Nat.cast_ofNat,
      Nat.reduceSub,pow_one]
    field_simp
  have hq : quad t 0 a ≤ 0 := by simp [quad,he]
  rw [part_zero hs ht ha hq,he]
  simp [primitive,frac,cumulative,Real.zero_rpow hs.ne']

end NonLocalLib.Application.N16.Jacobi
