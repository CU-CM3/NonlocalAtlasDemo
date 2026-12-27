module

public import NonLocalLib.Application.N16JacobiTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The reciprocal cutoff and the finite chord contribution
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

def quad (t b y : ℝ) := t*y^2 + 2*b*y - 1

def part (s t b y : ℝ) := t^s * y^(2*s)/(2*s) - response s s t b y⁻¹

theorem inv_height (t b : ℝ) (hy : 0 < y) :
    y^2 * height t b y⁻¹ = quad t b y := by
  unfold height quad
  field_simp

theorem scale_sq (s : ℝ) (hy : 0 < y) : (y^2)^s = y^(2*s) := by
  rw [← Real.rpow_natCast_mul hy.le]
  norm_num

theorem ray_inv (s t b : ℝ) (ht : 0 < t) (hy : 0 < y) :
    ray s s t b y⁻¹ / y^2 = (t^s*y^(2*s) - posPow s (quad t b y))/y := by
  rw [ray,posPow_of_pos _ ht,← inv_height t b hy,posPow_mul s (sq_nonneg _) _,
    scale_sq s hy,Real.inv_rpow hy.le,Real.rpow_neg hy.le,inv_inv,Real.rpow_add hy,
    Real.rpow_one]
  field_simp

theorem part_deriv (hs : 0 < s) (ht : 0 < t) (b : ℝ) (hy : 0 < y) :
    HasDerivAt (part s t b) (posPow s (quad t b y) / y) y := by
  have h₁ := ((Real.hasDerivAt_rpow_const (p:=2*s) (Or.inl hy.ne')).const_mul
    (t^s)).div_const (2*s)
  have h₂ := (response_deriv hs hs t b (inv_pos.mpr hy)).comp y
    ((hasDerivAt_id' y).inv hy.ne')
  convert h₁.sub h₂ using 1
  · rfl
  rw [Real.rpow_sub_one hy.ne']
  have h := ray_inv s t b ht hy
  field_simp at h ⊢
  linarith

end NonLocalLib.Application.N16.Jacobi
