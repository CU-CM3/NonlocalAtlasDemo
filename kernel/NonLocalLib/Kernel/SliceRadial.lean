module

public import NonLocalLib.Kernel.SliceSlab
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # The weighted direction measure and the harmless convention at the origin -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
variable {d : ℕ}
variable {J : ℝ → ℝ} {K C : ℝ} {U : Set (Body d)}

def direction (q ξ : Body d) := if ξ = 0 then q else ‖ξ‖⁻¹ • ξ
def radius (ξ : Body d) := if ξ = 0 then (1:ℝ) else ‖ξ‖

theorem direction_meas (q : Body d) : Measurable (direction q) :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    (measurable_id.norm.inv.smul measurable_id)

theorem radius_meas : Measurable (radius (d := d)) :=
  Measurable.ite (measurableSet_singleton 0) measurable_const measurable_id.norm

theorem dir_unit {q : Body d} (hq : ‖q‖ = 1) (ξ : Body d) : ‖direction q ξ‖ = 1 := by
  by_cases hx : ξ = 0
  · simp [direction,hx,hq]
  simp [direction,hx,norm_smul]

theorem radius_pos (ξ : Body d) : 0 < radius ξ := by
  by_cases hx : ξ = 0 <;> simp [radius,hx]

def weight (C : ℝ) (J : ℝ → ℝ) (ξ : Body d) := ENNReal.ofReal (C * J ‖ξ‖ * ‖ξ‖)

def bondMeasure (d : ℕ) (C : ℝ) (J : ℝ → ℝ) :=
  (volume.restrict (Metric.ball (0:Body d) 1)).withDensity (weight C J)

theorem weight_meas (C : ℝ) (hj : Measurable J) : Measurable (weight (d := d) C J) :=
  ((measurable_const.mul (hj.comp measurable_id.norm)).mul measurable_id.norm).ennreal_ofReal

theorem weight_finite (d : ℕ) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ≤ K) :
    IsFiniteMeasure (bondMeasure d C J) := by
  constructor
  rw [bondMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hl : (∫⁻ ξ in Metric.ball (0:Body d) 1, weight C J ξ) ≤
      ∫⁻ _ξ in Metric.ball (0:Body d) 1, ENNReal.ofReal (C*K) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with ξ hx
    rw [Metric.mem_ball,dist_zero_right] at hx
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hJ _ ⟨norm_nonneg _,hx⟩)
      hC) (norm_nonneg _)).trans (mul_le_of_le_one_right (by positivity) hx.le)
  rw [setLIntegral_const] at hl
  exact hl.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)

#print axioms direction_meas
#print axioms radius_meas
#print axioms dir_unit
#print axioms radius_pos
#print axioms weight_meas
#print axioms weight_finite
end NonLocalLib.Kernel.SliceLimit
