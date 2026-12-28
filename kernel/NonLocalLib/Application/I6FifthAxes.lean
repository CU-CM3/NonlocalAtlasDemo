module

public import NonLocalLib.Application.I6FifthWaves
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coordinates and elementary sine factors on a rectangular base
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d : ℕ}

structure Axes (d : ℕ) where
  freq : Fin d → ℝ
  shift : Fin d → ℝ
  pos : ∀ i, 0 < freq i

namespace Axes
variable (E : Axes d) (k : Fin d → ℤ)

def angle (i : Fin d) (x : Plane d) := E.freq i * ⟪frame d i,x⟫ - E.shift i

theorem angle_cont (i : Fin d) : Continuous (E.angle i) :=
  (continuous_const.mul (innerSL ℝ (frame d i)).continuous).sub continuous_const

theorem angle_injective {x y : Plane d} (he : ∀ i, E.angle i x = E.angle i y) : x = y := by
  apply (frame d).repr.injective
  ext i
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply]
  have h := he i
  unfold angle at h
  exact mul_left_cancel₀ (E.pos i).ne' (by linarith only [h])

def wave (i : Fin d) :=
  oscillation ((k i * E.freq i) • frame d i) (k i * E.shift i)

theorem wave_value (i : Fin d) (x : Plane d) :
    (E.wave k i).u x = Real.sin (k i * E.angle i x) := by
  simp only [wave,oscillation,angle,real_inner_smul_left,mul_sub,mul_assoc]

theorem wave_diag (i : Fin d) (x : Plane d) :
    curvature (E.wave k i) (frame d i) x = -(k i * E.freq i)^2 * (E.wave k i).u x := by
  rw [wave,wave_curvature,real_inner_smul_left,real_inner_self_eq_norm_sq,
    (frame d).orthonormal.norm_eq_one,one_pow,mul_one]

theorem wave_off {i j : Fin d} (hne : i ≠ j) (x : Plane d) :
    slope (E.wave k i) (frame d j) x = 0 ∧
    curvature (E.wave k i) (frame d j) x = 0 := by
  simp only [wave,wave_slope,wave_curvature,real_inner_smul_left,
    (frame d).orthonormal.inner_eq_zero hne,mul_zero,zero_pow (by decide : 2 ≠ 0),neg_zero,
    zero_mul,and_self]

def atom (x : Plane d) := ∏ i, Real.sin (k i * E.angle i x)

theorem atom_cont : Continuous (E.atom k) :=
  continuous_finsetProd _ fun i _ =>
    Real.continuous_sin.comp (continuous_const.mul (E.angle_cont i))

def eigen := ∑ i, (k i * E.freq i)^2

theorem eigen_nn : 0 ≤ E.eigen k := Finset.sum_nonneg fun _ _ => sq_nonneg _

#print axioms wave_diag
#print axioms wave_off

end Axes

end NonLocalLib.Application.I6.Graded.Fifth
