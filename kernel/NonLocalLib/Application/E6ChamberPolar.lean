module

public import NonLocalLib.Application.E6CylinderEvolution
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polarization at an attained mode of the trace energy
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {e : HilbertBasis ℕ ℝ H} {a b : ℕ → ℝ} {x y u v : H}

private theorem affine_constant {x y : ℝ} (h : ∀ t : ℝ, 0 ≤ x + t*y) : y = 0 := by
  by_contra hy
  have hn := h ((-1-x)/y)
  rw [div_mul_cancel₀ _ hy] at hn
  linarith only [hn]

/-- Equality on one mode determines every cross term. -/
theorem polar_mode (T : F →L[ℝ] H) (w : H) (hw : ‖w‖ = 1) {c d : ℝ}
    (h : ∀ U, d * ⟪w,T U⟫^2 ≤ c * ‖U‖^2)
    {P : F} (ht : T P = w) (he : c * ‖P‖^2 = d) (U : F) :
    c * ⟪U,P⟫ = d * ⟪w,T U⟫ := by
  have ha : 2 * (c*⟪U,P⟫ - d*⟪w,T U⟫) = 0 := by
    apply affine_constant (x := c*‖U‖^2 - d*⟪w,T U⟫^2)
    intro t
    have hh := h (U + t • P)
    rw [map_add,map_smul,ht,inner_add_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hw,norm_add_sq_real,real_inner_smul_right,
      norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hh
    linarith only [hh,congrArg (fun z => t^2*z) he]
  linarith only [ha]

end NonLocalLib.Application.E6Cylinder.Trajectories
