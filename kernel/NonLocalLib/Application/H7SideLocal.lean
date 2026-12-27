module

public import NonLocalLib.Application.H7SideGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cell residuals after multiplication by the coordinate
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
variable (G : Grid L T V h)

omit [CompleteSpace H] in
theorem edge (Z : Power L e k p) :
    ‖G.rest k‖ ≤ 2 * edgeFactor p * h^(p-1/2) := by
  rw [mul_assoc]
  apply G.localize
  intro t ht
  apply (Z.power_shift ⟨ht.1,ht.2.trans G.size.2⟩).trans
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2
    (sub_nonneg.mpr Z.order.1.le)) (Real.sqrt_nonneg _)

theorem edge_weight (Z : Power L e k p) (D : Ends L T e) :
    ‖G.rest (L.x k)‖ ≤ 4*h^p := by
  have hp := Z.range.1
  rw [Z.weighted,map_smul,norm_smul,Real.norm_of_nonneg hp.le]
  apply (mul_le_mul_of_nonneg_left (G.front ⟨hp,Z.range.2.le⟩ e) hp.le).trans_eq
  rw [D.unit]
  field_simp

theorem weight_front (hp : p ∈ Ioc (0:ℝ) 1) (u : H) :
    ‖G.rest (L.x (L.S.potential p u))‖ ≤ (6/p)*h^p*‖u‖ := by
  let w := L.S.potential p u
  suffices ‖G.rest (L.x w)‖ ≤ 2*((2/p)*h^p*‖u‖ + h^p*(1/p*‖u‖)) by
    exact this.trans_eq (by ring)
  apply G.localize
  intro t ht
  rw [L.translate t ht.1,sub_right_comm,← map_sub]
  refine (norm_sub_le _ _).trans (add_le_add
    ((L.bound _).trans (L.S.local_bound G.size hp u ht)) ?_)
  rw [norm_smul,Real.norm_of_nonneg ht.1]
  have ha : t ≤ h^p :=
    ht.2.trans (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge G.size.1 G.size.2 hp.2)
  exact mul_le_mul ha ((L.S.short t ht.1 w).trans (L.S.potential_bound hp.1 u))
    (norm_nonneg _) (ht.1.trans ha)

theorem value (O : WeakForm a L T s c F) (u : X) :
    ‖G.rest (i u)‖ ≤ 2*shiftFactor s*F*h^s*‖u‖ := by
  have hs := O.order
  have hu := O.left u
  have hf := shiftFactor_pos hs
  suffices ‖G.rest (i u)‖ ≤ 2*(shiftFactor s * h^s * (F*‖u‖)) by
    exact this.trans_eq (by ring)
  apply G.localize
  intro t ht
  apply (L.fractional_shift hs u ht.1).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 hs.1.le) hf.le)
    hu (norm_nonneg _) (mul_nonneg hf.le (Real.rpow_nonneg G.size.1.le _))

end Grid

end NonLocalLib.Application.H7.OneSided
