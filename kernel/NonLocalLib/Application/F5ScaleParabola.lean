module

public import NonLocalLib.Application.F5ScaleContact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The normal and tangent ball of a translated quadratic test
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


def test (x e : X) (a : ℝ) (y : X) := ⟪e,y⟫ + a * ‖y-x‖^2

def normal (x e : X) (a : ℝ) (q : X) := e + (2*a) • (q-x)

theorem increment (x e q z : X) (a : ℝ) :
    test x e a (q+z) = test x e a q + ⟪normal x e a q,z⟫ + a*‖z‖^2 := by
  rw [test,test,normal,inner_add_right,inner_add_left,real_inner_smul_left,
    show q+z-x = q-x+z by abel,norm_add_sq_real]
  ring

theorem normalize_axis (hu : ‖e‖=1) (ha : 0 < a)
    (h : a*r ≤ 1/8) (hq : dist q x ≤ r/8) :
    ∃ u : X, ‖u‖=1 ∧ ∀ z : X, ⟪u,z⟫ < -(2*a)*‖z‖^2 →
      test x e a (q+z) < test x e a q := by
  let v := normal x e a q
  have h₁ : ‖(2*a) • (q-x)‖ ≤ 1/2 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),← dist_eq_norm]
    linarith only [mul_le_mul_of_nonneg_left hq ha.le,h]
  have hv : 1/2 ≤ ‖v‖ := by
    have hh := norm_sub_le v ((2*a) • (q-x))
    have eq : v-(2*a) • (q-x) = e := add_sub_cancel_right _ _
    rw [eq,hu] at hh
    linarith
  have hp : 0 < ‖v‖ := by linarith
  refine ⟨‖v‖⁻¹ • v,?_,fun z hz => ?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  rw [real_inner_smul_left,inv_mul_lt_iff₀ hp] at hz
  rw [increment]
  change test x e a q + ⟪v,z⟫ + a*‖z‖^2 < _
  linarith only [hz,mul_nonneg (sub_nonneg.mpr hv) (mul_nonneg ha.le (sq_nonneg ‖z‖))]

theorem in_tangent (hu : ‖e‖=1) (hr : 0 < r) (h : a*r ≤ 1/8)
    (hy : y ∈ ball (q-(r/8) • e) (r/8)) :
    ‖y-q‖ < r/4 ∧ ⟪e,y-q⟫ < -(2*a)*‖y-q‖^2 := by
  have hd : dist (q-(r/8) • e) q = r/8 := by
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
      Real.norm_of_nonneg (by positivity),hu,mul_one]
  have hh := mem_ball.mp hy
  constructor
  · rw [← dist_eq_norm]
    linarith only [dist_triangle y (q-(r/8) • e) q,hd,hh]
  have h₂ := pow_lt_pow_left₀ hh (dist_nonneg) (by decide : (2:ℕ) ≠ 0)
  rw [dist_eq_norm,show y - (q-(r/8) • e) = (r/8) • e + (y-q) by abel,norm_add_sq_real,
    norm_smul,Real.norm_of_nonneg (by positivity),hu,real_inner_smul_left] at h₂
  apply (mul_lt_mul_iff_right₀ hr).mp
  linarith only [h₂,mul_le_mul_of_nonneg_right h (sq_nonneg ‖y-q‖),sq_nonneg ‖y-q‖]

end NonLocalLib.Application.F5.FlatScale
