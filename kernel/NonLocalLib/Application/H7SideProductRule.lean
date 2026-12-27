module

public import NonLocalLib.Application.H7SideMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The one-sided Riemann–Liouville product rule for the coordinate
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

open Slide
namespace Direction
variable (L : Direction i m)

def frac (hs : s < 1) : X →ₗ[ℝ] H := (L.S.op (sub_pos.mpr hs)).comp L.d

omit [CompleteSpace H] in
theorem frac_eq (hs : s < 1) (u : X) : L.frac hs u = L.S.potential (1-s) (L.d u) := rfl

theorem product_rule (hs : s < 1) (u : X) :
    L.frac hs (m u) = L.x (L.frac hs u) + s • L.S.potential (1-s) (i u) := by
  have hp := sub_pos.mpr hs
  change L.S.op hp (L.d (m u)) = _
  rw [L.product,map_add,op_eq,op_eq,L.clock hp,L.moment hp,frac_eq]
  rw [sub_smul,one_smul]
  abel

theorem product_bound (hs : s ∈ Ioo (0:ℝ) 1) (u : X) :
    ‖L.frac hs.2 (m u) - L.x (L.frac hs.2 u)‖ ≤ s/(1-s) * ‖i u‖ := by
  rw [L.product_rule,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs.1.le]
  exact (mul_le_mul_of_nonneg_left (L.S.potential_bound (sub_pos.mpr hs.2) _) hs.1.le).trans_eq
    (by ring)

#print axioms product_rule

end Direction

end NonLocalLib.Application.H7.OneSided
