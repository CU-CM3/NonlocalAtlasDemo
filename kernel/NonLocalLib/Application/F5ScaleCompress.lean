module

public import NonLocalLib.Application.F5ScaleCenter
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compressing just one direction of a Euclidean ball
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.FlatScale
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q : Space n} {i j k m : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "π₂" => Measure.prod vol vol


def stretch (e : X) (a : ℝ) : ℝ →ₗ[ℝ] X :=
  (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight ((a-1) • e)

def squash (e : X) (a : ℝ) : X →ₗ[ℝ] X :=
  LinearMap.id + (stretch e a).comp (innerSL ℝ e).toLinearMap

theorem squash_det (he : ‖e‖=1) (a : ℝ) : LinearMap.det (squash e a) = a := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let u := Module.Basis.singleton Unit ℝ
  have hc : ((innerSL ℝ e).toLinearMap.comp (stretch e a)) = (a-1) • LinearMap.id := by
    apply LinearMap.ext
    intro t
    change ⟪e,t • (a-1) • e⟫ = (a-1)*t
    rw [real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he]
    ring
  rw [← LinearMap.det_toMatrix b,squash,map_add,LinearMap.toMatrix_id,
    LinearMap.toMatrix_comp _ u,Matrix.det_one_add_mul_comm,← LinearMap.toMatrix_comp,hc]
  simp [Matrix.det_unique]

theorem squash_inner (he : ‖e‖=1) (a : ℝ) (z : X) : ⟪e,squash e a z⟫ = a*⟪e,z⟫ := by
  change ⟪e,z + ⟪e,z⟫ • (a-1) • e⟫ = _
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he]
  ring

theorem squash_bound (he : ‖e‖=1) (ha : 0 ≤ a) (ha' : a ≤ 1) (z : X) :
    ‖squash e a z‖ ≤ ‖z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change ‖z + ⟪e,z⟫ • (a-1) • e‖^2 ≤ _
  rw [norm_add_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,he,
    mul_one,mul_pow,sq_abs,sq_abs,real_inner_smul_right,real_inner_smul_right,real_inner_comm z e]
  have h : 0 ≤ 1-a^2 := by nlinarith
  linarith only [mul_nonneg h (sq_nonneg ⟪z,e⟫)]

def unitBall (n : ℕ) := (volume : Measure (Space n)).real (ball 0 1)

theorem unitBall_pos (n : ℕ) : 0 < unitBall n :=
  ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

theorem squash_volume (he : ‖e‖=1) (ha : 0 ≤ a) (hr : 0 < r) :
    (vol).real (squash e a '' ball (0:X) r) = a*(r^n*unitBall n) := by
  rw [Measure.real,(vol).addHaar_image_linearMap,squash_det he,abs_of_nonneg ha,
    ← dilate_unit hr n,(vol).addHaar_smul_of_nonneg hr.le,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal (by positivity)]
  simp [unitBall,Measure.real,Space]

end NonLocalLib.Application.F5.FlatScale
