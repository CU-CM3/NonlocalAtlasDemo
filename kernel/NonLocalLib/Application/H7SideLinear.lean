module

public import NonLocalLib.Application.H7SideResidualBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Superapproximation for coordinate times a piecewise affine function
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
    {B R W h β δ s α : ℝ} {m : X →ₗ[ℝ] X}
variable [CompleteSpace H] {t p q : ℝ}
variable {L : Direction i m} {Rgt : Direction i (LinearMap.id-m)} {c F : ℝ}
variable {n : X →ₗ[ℝ] X} {T : Direction i n} {P : Response a i V} {e k : H}
open Slide
open Direction Power
variable {r z : ℝ}

namespace Grid
variable (G : Grid L T V h) (O : WeakForm a L T s c F) (hc : 0 < c)
    (D : Ends L T e) (Z : Power L e k (2*s-1)) (J : Bounds a i B) (hf : 0 ≤ F)

include G O in
theorem trial_slope {v : X} (hv : v ∈ V) :
    h*‖L.d v‖ ≤ 3*shiftFactor s*F*h^s*‖v‖ := by
  have hh := G.size.1
  have hx := shiftFactor_pos O.order
  apply (G.slope v hv).trans
  have ht := Real.rpow_le_rpow (show 0 ≤ h/2 by positivity) (half_le_self hh.le) O.order.1.le
  refine (mul_le_mul_of_nonneg_left ((L.fractional_shift O.order v (by positivity : 0 ≤ h/2)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left ht hx.le) (O.left v)
      (norm_nonneg _) (by positivity))) (by norm_num : (0:ℝ) ≤ 3)).trans_eq ?_
  ring

include O hf in
theorem trial_product {v : X} (hv : v ∈ V) :
    ‖G.rest (L.d (m v))‖ ≤ piecewise s F * h^(2*s-1) * ‖v‖ := by
  rw [L.product,map_add]
  have hv₁ := G.value O v
  have h' := (G.cell v hv).trans (G.trial_slope O hv)
  refine ((norm_add_le _ _).trans (add_le_add hv₁ h')).trans ?_
  have hp := Real.rpow_le_rpow_of_exponent_ge G.size.1 G.size.2
    (show 2*s-1 ≤ s by linarith [O.order.2])
  have hx := shiftFactor_pos O.order
  refine le_trans (b:=piecewise s F * h^s * ‖v‖) ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by unfold piecewise; positivity))
      (norm_nonneg _))
  unfold piecewise
  exact le_of_eq (by ring)

#print axioms trial_product

end Grid

end NonLocalLib.Application.H7.OneSided
