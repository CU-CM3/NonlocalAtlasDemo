module

public import NonLocalLib.Application.S12InterpolationFactor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · A single lattice impulse gives the published factor

On each closed cardinal cell only four integer sites can
carry nonzero weight. The scalar operator applied to a
Kronecker sample at any integer therefore recovers exactly
the cubic B-spline of (25).
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

def impulse (h : ℝ) (k : ℤ) (x : ℝ) := if x = (k:ℝ)*h then (1:ℝ) else 0

theorem impulse_sample {h : ℝ} (hh : 0 < h) (k n : ℤ) :
    impulse h k ((n:ℝ)*h) = if n = k then 1 else 0 := by
  simp [impulse,mul_left_inj' hh.ne']

theorem factors_sum {h : ℝ} (hh : 0 < h) (f : ℝ → ℝ) (x : ℝ) :
    let n := knot h x
    interpolate h f x =
      factor h x (n-1)*f (((n-1:ℤ):ℝ)*h) +
      factor h x n*f ((n:ℝ)*h) +
      factor h x (n+1)*f (((n+1:ℤ):ℝ)*h) +
      factor h x (n+2)*f (((n+2:ℤ):ℝ)*h) := by
  obtain ⟨a,b,c,d⟩ := four_factors hh x
  dsimp only
  rw [a,b,c,d]
  simp only [interpolate,value,data,atNode,Int.cast_one,Int.cast_add,
    Int.cast_ofNat,add_zero,sub_eq_add_neg]
  ring_nf

theorem impulse_rule {h : ℝ} (hh : 0 < h) (k : ℤ) (x : ℝ) :
    interpolate h (impulse h k) x = factor h x k := by
  rw [factors_sum hh]
  simp only [impulse_sample hh]
  by_cases e : k < knot h x-1 ∨ knot h x+2 < k
  · rw [factor_far hh e]
    split_ifs <;> first | omega | ring
  have choices : k = knot h x-1 ∨ k = knot h x ∨
      k = knot h x+1 ∨ k = knot h x+2 := by omega
  rcases choices with rfl|rfl|rfl|rfl <;> split_ifs <;> first | omega | ring

#print axioms impulse_rule

end NonLocalLib.Application.S12.Interpolation
