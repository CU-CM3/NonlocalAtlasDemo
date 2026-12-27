module

public import NonLocalLib.Application.N16JacobiShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reducing both half-chords to a centered one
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

def twin (s t c x : ℝ) :=
  part s t (t*c) (shift c x) + part s t (t*(-c)) (shift (-c) x)

theorem twin_deriv (hs : 0 < s) (ht : 0 < t) (c : ℝ) (hx : 0 < x) :
    HasDerivAt (twin s t c) (2*(posPow s (quad t 0 x)/x)) x := by
  have hi (c : ℝ) := (part_deriv hs ht (t*c) (shift_pos c hx)).comp x (shift_deriv c hx)
  convert (hi c).add (hi (-c)) using 1
  · rfl
  rw [shift_quad hx,shift_quad hx,neg_sq]
  have hsum : shift c x + shift (-c) x = 2*√(x^2+c^2) := by
    simp only [shift,neg_sq]
    ring
  have hp := shift_pos c hx
  have hm := shift_pos (-c) hx
  generalize posPow s (quad t 0 x) = A
  field_simp
  linear_combination A * (2*√(x^2+c^2)) * shift_mul hx c - A*x^2 * hsum

theorem twin_eq (hs : 0 < s) (ht : 0 < t) (c : ℝ) (hx : 0 < x) :
    twin s t c x = 2*part s t 0 x := by
  let a := min x (√t)⁻¹
  have ha : 0 < a := by unfold a;positivity
  have hax : a ≤ x := min_le_left _ _
  have he (y : ℝ) (hy : 0 < y) := (part_deriv hs ht 0 hy).const_mul 2
  apply same_deriv (F:=twin s t c) (G:=fun y => 2*part s t 0 y) hax
    (fun _ hy => (twin_deriv hs ht c (ha.trans_le hy.1)).continuousAt.continuousWithinAt)
    (fun _ hy => (he _ (ha.trans_le hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => ⟨_,twin_deriv hs ht c (ha.trans hy.1),he _ (ha.trans hy.1)⟩)
  have hq : quad t 0 a ≤ 0 := by
    have h := pow_le_pow_left₀ ha.le (show a ≤ (√t)⁻¹ from min_le_right _ _) 2
    rw [inv_pow,Real.sq_sqrt ht.le] at h
    have h' := mul_le_mul_of_nonneg_left h ht.le
    rw [mul_inv_cancel₀ ht.ne'] at h'
    unfold quad
    linarith
  have hq' (d : ℝ) : quad t (t*d) (shift d a) ≤ 0 := by rw [shift_quad ha]; exact hq
  rw [twin,part_zero hs ht (shift_pos c ha) (hq' c),part_zero hs ht (shift_pos (-c) ha) (hq' (-c)),
    part_zero hs ht ha hq,mul_zero,add_zero]

end NonLocalLib.Application.N16.Jacobi
