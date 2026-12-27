module

public import NonLocalLib.Application.C7InteriorShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C7 · Axial increments in a scalar Hilbert space
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C7.Interior
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open C7Weighted C7Tripods C7Tails

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]


def unit (z : E) := ‖z‖⁻¹ • z

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem unit_le (z : E) : ‖unit z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz,unit]
  simp [unit,norm_smul,hz]

def ax (z : E) : Fields E E →L[ℝ] Fields E ℝ :=
  (innerSL ℝ (unit z)).compLpL 2 volume

def bond (z : E) : Fields E E →L[ℝ] Fields E ℝ :=
  (ax z).comp (diff z)

theorem ax_ae (z : E) (u : Fields E E) :
    ∀ᵐ x : E, ax z u x = ⟪unit z,u x⟫ :=
  (innerSL ℝ (unit z)).coeFn_compLpL u

theorem ax_le (z : E) (u : Fields E E) : ‖ax z u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [ax_ae z u] with x hx
  rw [hx]
  exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (unit_le z))

theorem ax_tr (z h : E) (u : Fields E E) : ax z (tr h u) = tr h (ax z u) := by
  apply Lp.ext
  filter_upwards [ax_ae z (tr h u),tr_ae h u,tr_ae h (ax z u),
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae (ax_ae z u)]
    with x hx hu hv ha
  rw [hx,hu,hv,ha]

theorem ax_diff (z h : E) (u : Fields E E) : ax z (diff h u) = diff h (ax z u) := by
  rw [diff_apply,diff_apply,map_sub,ax_tr]

theorem bond_apply (z : E) (u : Fields E E) : bond z u = diff z (ax z u) := ax_diff _ _ _

theorem bond_diff (z h : E) (u : Fields E E) : bond z (diff h u) = diff h (bond z u) := by
  rw [bond_apply,bond_apply,ax_diff,diff_comm]

theorem bond_le (z : E) (u : Fields E E) : ‖bond z u‖ ≤ ‖diff z u‖ := ax_le _ _

theorem bond_ae (z : E) (u : Fields E E) :
    ∀ᵐ x : E, bond z u x = projected u z x := by
  filter_upwards [ax_ae z (diff z u),diff_ae z u] with x h hx
  change ax z (diff z u) x = _
  rw [h,hx,real_inner_comm]
  rfl

theorem bond_inner (z : E) (u v : Fields E E) :
    ⟪bond z u,bond z v⟫ = ∫ x, projected u z x * projected v z x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [bond_ae z u,bond_ae z v] with x h g
  rw [h,g,Real.inner_apply,mul_comm]

theorem bond_meas (u v : Fields E E) : Measurable (fun z => ⟪bond z u,bond z v⟫) := by
  simp_rw [bond_inner]
  have h (f : Fields E E) : Measurable (fun p : E × E => projected f p.1 p.2) := by
    have hf := (Lp.stronglyMeasurable f).measurable
    unfold projected
    fun_prop
  exact (((h u).mul (h v)).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

end NonLocalLib.Application.C7.Interior
