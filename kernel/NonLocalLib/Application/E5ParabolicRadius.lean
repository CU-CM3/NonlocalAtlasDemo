module

public import NonLocalLib.Application.E6EulerWeakStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mass of the exterior jump kernel at order one
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Parabolic
open MeasureTheory Filter Topology Set Metric
open Module Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open E6MildTests E6Conservation E12Energy E5Tests
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {x y z : E}
    {a b e j s t h k d c p m w l A B C D L M K H α β δ κ θ ε q r R : ℝ}
    {u v f g φ ψ : E → ℝ}
local notation "dim" => finrank ℝ E
local notation "α₁" => exponent E 1

def vol (μ : Measure E) := μ.real (ball 0 1)

omit [Nontrivial E] [BorelSpace E] in
theorem vol_pos (μ : Measure E) [μ.IsAddHaarMeasure] : 0 < vol μ :=
  ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne

theorem volume_ball (μ : Measure E) [μ.IsAddHaarMeasure] (hr : 0 < r) (z : E) :
    μ.real (ball z r) = r^dim*vol μ := by
  unfold Measure.real vol
  rw [Measure.addHaar_ball μ _ hr.le,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  rfl

def exterior (z : E) (R : ℝ) (x : E) := if x ∈ ball z R then 0 else radial α₁ (x-z)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem exterior_nn (z : E) (R : ℝ) (x : E) : 0 ≤ exterior z R x := by
  unfold exterior
  split
  · exact le_rfl
  exact rad_nn _ _

theorem unit_external (μ : Measure E) [μ.IsAddHaarMeasure] :
    Integrable (exterior (0:E) 1) μ := by
  have hg : Integrable (gain 2 α₁) μ := gain_int μ (by unfold exponent; linarith)
    (by unfold exponent; linarith)
  apply (hg.indicator (measurableSet_ball (x:=(0:E)) (ε:=(1:ℝ))).compl).congr
  filter_upwards with y
  by_cases hy : y ∈ ball (0:E) 1
  · rw [indicator_of_notMem (notMem_compl_iff.mpr hy),exterior,ite_eq_left hy]
  have h₁ : 1 ≤ ‖y‖ := by simpa [mem_ball] using hy
  rw [indicator_of_mem (show y ∈ (ball (0:E) 1)ᶜ from hy),exterior,ite_eq_right hy,sub_zero,gain,
    min_eq_right h₁,Real.one_rpow,mul_one]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem scale_exterior (hr : 0 < r) (z x : E) :
    exterior z r x = r^(-α₁) * exterior (0:E) 1 (r⁻¹ • (x-z)) := by
  have he : ‖r⁻¹ • (x-z)‖ = r⁻¹ * ‖x-z‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  have hi : r⁻¹ • (x-z) ∈ ball (0:E) 1 ↔ x ∈ ball z r := by
    rw [mem_ball,dist_zero_right,he,mem_ball,dist_eq_norm,inv_mul_lt_iff₀ hr,mul_one]
  rw [exterior,exterior]
  split_ifs with h₁ h₂ h₃
  · rw [mul_zero]
  · exact (h₂ (hi.mpr h₁)).elim
  · exact (h₁ (hi.mp h₃)).elim
  rw [sub_zero,radial,radial,he,Real.mul_rpow (by positivity) (norm_nonneg _),
    ← mul_assoc,← Real.mul_rpow hr.le (by positivity),mul_inv_cancel₀ hr.ne',Real.one_rpow,one_mul]

def tailC (μ : Measure E) := ∫ y, exterior (0:E) 1 y ∂μ

theorem exterior_integrable (μ : Measure E) [μ.IsAddHaarMeasure] (hr : 0 < r) (z : E) :
    Integrable (exterior z r) μ := by
  simp_rw [funext (scale_exterior hr z)]
  exact (((unit_external μ).comp_smul (inv_ne_zero hr.ne')).comp_sub_right z).const_mul _

omit [Nontrivial E] in
theorem exterior_mass (μ : Measure E) [μ.IsAddHaarMeasure] (hr : 0 < r) (z : E) :
    (∫ y, exterior z r y ∂μ) = tailC μ / r := by
  simp_rw [scale_exterior hr z]
  rw [integral_const_mul,integral_sub_right_eq_self (fun y => exterior (0:E) 1 (r⁻¹ • y)) z,
    Measure.integral_comp_inv_smul_of_nonneg μ _ hr.le,smul_eq_mul,← mul_assoc,← Real.rpow_natCast,
    ← Real.rpow_add hr,show -α₁+(dim:ℝ) = -1 by unfold exponent; ring,
    Real.rpow_neg_one,tailC,div_eq_inv_mul]

end NonLocalLib.Application.E5Parabolic
