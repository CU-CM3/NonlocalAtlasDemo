module

public import NonLocalLib.Application.F5ScaleMotion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Volume of a thin strip at an arbitrary center and radius
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.FlatScale
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ : ℝ} {E Ω F : Set (Space n)}
    {e x y p q : Space n} {i j k m : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "π₂" => Measure.prod vol vol


def zone (x e : X) (r d : ℝ) := ball x r ∩ {z | |⟪e,z-x⟫| ≤ d}

theorem zone_meas (x e : X) (r d : ℝ) : MeasurableSet (zone x e r d) :=
  measurableSet_ball.inter (isClosed_le
    (show Continuous (fun z => |⟪e,z-x⟫|) by fun_prop) continuous_const).measurableSet

theorem zone_finite (x e : X) (r d : ℝ) : vol (zone x e r d) ≠ ∞ :=
  ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left)

theorem strip_any (he : ‖e‖=1) (hd : 0 < d) :
    (vol).real (strip e d) ≤ packConstant n * d := by
  rcases le_total d (1/8) with h|h
  · exact strip_volume he hd h
  have hs : strip e d ⊆ ball (0:X) 2 :=
    inter_subset_left.trans (ball_subset_ball (by norm_num))
  have hb := measureReal_mono (μ:=vol) hs measure_ball_lt_top.ne
  unfold packConstant
  apply hb.trans
  have hv : 0 ≤ (vol).real (ball (0:X) 2) := ENNReal.toReal_nonneg
  linarith only [mul_le_mul_of_nonneg_left h hv]

theorem scaled_zone (hr : 0 < r) (x e : X) (d : ℝ) :
    recenter x (zone x e r d) = r • strip e (d/r) := by
  ext y
  rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  change (x + y ∈ ball x r ∧ |⟪e,x+y-x⟫| ≤ d) ↔
    r⁻¹ • y ∈ ball (0:X) 1 ∧ |⟪e,r⁻¹ • y⟫| ≤ d/r
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,mem_ball_zero_iff,norm_smul,
    Real.norm_of_nonneg (by positivity),inv_mul_lt_iff₀ hr,mul_one,
    real_inner_smul_right,abs_mul,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,
    mul_div_cancel₀ _ hr.ne']

theorem volume_zone (x : X) (he : ‖e‖=1) (hr : 0 < r) (hd : 0 < d) :
    (vol).real (zone x e r d) ≤ r^n * (packConstant n * (d/r)) := by
  have eq : vol (zone x e r d) = vol (r • strip e (d/r)) := by
    rw [← scaled_zone hr]
    exact (measure_preimage_add _ _ _).symm
  rw [Measure.real,eq,(vol).addHaar_smul_of_nonneg hr.le,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [Space,finrank_euclideanSpace_fin]
  exact mul_le_mul_of_nonneg_left (strip_any he (by positivity)) (by positivity)

end NonLocalLib.Application.F5.FlatScale
