module
public import NonLocalLib.Kernel.StressLimit
public import NonLocalLib.Kernel.SliceReadings
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cancellation of a singular difference quotient by the radial weight
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {d : ℕ} {U : Set (Body d)} {δ : ℕ → ℝ}
  {q x ξ : Body d} {G : Body d → Body d} {w : Body d → ℝ}
  {μ : Measure (Body d)}

theorem radius_ball (d : ℕ) (C : ℝ) (J : ℝ → ℝ) :
    ∀ᵐ ξ ∂bondMeasure d C J, radius ξ ≤ 1 := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem measurableSet_ball] with ξ hx
  rw [mem_ball,dist_zero_right] at hx
  unfold radius
  split <;> simp [hx.le]

theorem norm_le_radius (ξ : Body d) : ‖ξ‖ ≤ radius ξ := by
  unfold radius
  split <;> simp_all

theorem inverse_radius (d : ℕ) (hj : Measurable J) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hJ : ∀ r ∈ Ico (0:ℝ) 1, J r ∈ Icc 0 K) :
    Integrable (fun ξ => (radius ξ)⁻¹) (bondMeasure d C J) := by
  let : IsFiniteMeasure (volume.restrict (ball (0:Body d) 1)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let W := fun ξ : Body d => (weight C J ξ).toNNReal
  have hm : Measurable W := (weight_meas C hj).ennreal_toNNReal
  have he : weight C J = fun ξ : Body d => (W ξ : ℝ≥0∞) :=
    funext fun _ => (ENNReal.coe_toNNReal ENNReal.ofReal_ne_top).symm
  rw [bondMeasure,he,integrable_withDensity_iff_integrable_smul₀ hm.aemeasurable]
  refine Integrable.of_bound (hm.smul radius_meas.inv).aestronglyMeasurable (C*K) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with ξ hx
  rw [mem_ball,dist_zero_right] at hx
  have hb := hJ ‖ξ‖ ⟨norm_nonneg _,hx⟩
  have hn := hb.1
  have hw : (W ξ : ℝ) = C*J ‖ξ‖*‖ξ‖ := ENNReal.toReal_ofReal (by positivity)
  rw [NNReal.smul_def,hw,smul_eq_mul,Real.norm_of_nonneg
    (mul_nonneg (by positivity) (inv_nonneg.mpr (radius_pos ξ).le)),← div_eq_mul_inv]
  apply (div_le_iff₀ (radius_pos ξ)).mpr
  exact mul_le_mul (mul_le_mul_of_nonneg_left hb.2 hC) (norm_le_radius ξ)
    (norm_nonneg _) (by positivity)

#print axioms radius_ball
#print axioms norm_le_radius
#print axioms inverse_radius

end NonLocalLib.Kernel.BondPassage
