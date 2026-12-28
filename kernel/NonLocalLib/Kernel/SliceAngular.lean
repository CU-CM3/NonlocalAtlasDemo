module

public import NonLocalLib.Kernel.SliceRadialMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Second angular moment of the physical influence measure -/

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

open Module Metric MeasureTheory.Measure NonLocalLib.Kernel.Isotropic

variable {k : ℝ → ℝ}

theorem quotient_integrable (hj : Measurable J) (hK : 0 ≤ K)
    (hJ : ∀ r ∈ Ico (0:ℝ) 1, |J r| ≤ K) (x : Body d) :
    Integrable (fun z : Body d => quotient J ‖z‖ * ⟪x,z⟫^2) := by
  let F (z : Body d) := quotient J ‖z‖ * ⟪x,z⟫^2
  have hm : Measurable F := ((quotient_meas hj).comp measurable_id.norm).mul
    (show Continuous (fun z : Body d => ⟪x,z⟫^2) by fun_prop).measurable
  have he : (ball (0:Body d) 1).indicator F = F := by
    ext z
    by_cases hz : ‖z‖ < 1 <;> simp [Set.indicator,F,quotient,hz]
  change Integrable F
  rw [← he,integrable_indicator_iff measurableSet_ball]
  apply (integrableOn_const (μ := volume) (C := K*‖x‖^2) measure_ball_lt_top.ne).mono'
    hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  rw [Metric.mem_ball,dist_zero_right] at hz
  change ‖quotient J ‖z‖ * ⟪x,z⟫^2‖ ≤ _
  by_cases hn : z = 0
  · simpa [hn] using mul_nonneg hK (sq_nonneg ‖x‖)
  have h := norm_pos_iff.mpr hn
  rw [quotient,ite_eq_left hz,Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos h,
    abs_of_nonneg (sq_nonneg ⟪x,z⟫)]
  have hs : ⟪x,z⟫^2 ≤ (‖x‖*‖z‖)^2 :=
    sq_le_sq.mpr ((abs_real_inner_le_norm x z).trans (le_abs_self _))
  refine (mul_le_mul (div_le_div_of_nonneg_right (hJ _ ⟨h.le,hz⟩) h.le) hs
    (sq_nonneg _) (by positivity)).trans ?_
  calc
    _ = K * ‖x‖^2 * ‖z‖ := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hz.le

theorem angular_product [NeZero d] (hj : Measurable J) (hK : 0 ≤ K)
    (hJ : ∀ r ∈ Ico (0:ℝ) 1, |J r| ≤ K) {q : Body d} (hq : ‖q‖ = 1) (x y : Body d) :
    (∫ ξ in ball (0:Body d) 1, J ‖ξ‖ * ‖ξ‖ * (⟪x,direction q ξ⟫ * ⟪y,direction q ξ⟫)) =
      volume.real (ball (0:Body d) 1) * radialMass d J * ⟪x,y⟫ := by
  have hi := quotient_integrable (d := d) hj hK hJ
  have hs := (unscaled_trace _ hi hq).trans (quotient_trace d J)
  rw [mul_assoc] at hs
  have hi' := mul_left_cancel₀ (by exact_mod_cast (NeZero.ne d) : (d:ℝ) ≠ 0) hs
  rw [← integral_indicator measurableSet_ball]
  have he := unscaled_product _ hi hq x y
  simp_rw [quotient_identity J q x y,hi'] at he
  exact he.trans (mul_comm _ _)

#print axioms quotient_integrable
#print axioms angular_product
end NonLocalLib.Kernel.SliceLimit
