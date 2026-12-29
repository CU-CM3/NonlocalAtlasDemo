module
public import NonLocalLib.Kernel.SliceRadialMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equivalence between positive total influence and the radial fracture moment
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {d : ℕ} [NeZero d] {J : ℝ → ℝ} {K : ℝ}

def ballInfluence (d : ℕ) (J : ℝ → ℝ) :=
  ∫ x in ball (0:Body d) 1, J ‖x‖

theorem radial_integral (d : ℕ) [NeZero d] (J : ℝ → ℝ) :
    (∫ x in ball (0:Body d) 1, J ‖x‖ * ‖x‖) =
    d * volume.real (ball (0:Body d) 1) * radialMass d J := by
  rw [← quotient_trace,← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x = 0
  · simp [h,quotient]
  by_cases ht : ‖x‖ < 1
  · rw [indicator_of_mem (show x ∈ ball (0:Body d) 1 by simpa using ht),
      quotient,ite_eq_left ht]
    have := norm_ne_zero_iff.mpr h
    field_simp
  rw [indicator_of_notMem (show x ∉ ball (0:Body d) 1 by simpa using ht),
    quotient,ite_eq_right ht,zero_mul]

theorem positive_moment_iff (hj : Measurable J)
    (hl : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ J t) (hk : ∀ t ∈ Ico (0:ℝ) 1, J t ≤ K) :
    0 < radialMass d J ↔ 0 < ballInfluence d J := by
  let A := ball (0:Body d) 1
  let μ := (volume : Measure (Body d)).restrict A
  let f := fun x : Body d => J ‖x‖
  have hm : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ K ∧ ‖x‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem (show MeasurableSet A from measurableSet_ball)] with x hx
    have h : ‖x‖ < 1 := by simpa [A] using hx
    exact ⟨hl _ ⟨norm_nonneg _,h⟩,hk _ ⟨norm_nonneg _,h⟩,h.le⟩
  have hi : Integrable f μ := (integrableOn_const (C:=K) measure_ball_lt_top.ne).mono'
    (hj.comp measurable_id.norm).aestronglyMeasurable
    (hm.mono fun _ h => by rw [Real.norm_eq_abs,abs_of_nonneg h.1]; exact h.2.1)
  have hi' := hi.mul_bdd measurable_id.norm.aestronglyMeasurable (c:=1)
    (hm.mono fun x h => by simpa using h.2.2)
  have hn : ∀ᵐ x ∂μ, x ≠ 0 := ae_restrict_of_ae (by
    rw [ae_iff]; simp)
  have he : Function.support (fun x => f x * ‖x‖) =ᵐ[μ] Function.support f := by
    filter_upwards [hn] with x hx
    simp [Function.mem_support,hx]
  have hv := ENNReal.toReal_pos (measure_ball_pos (volume : Measure (Body d)) 0 zero_lt_one).ne'
    measure_ball_lt_top.ne
  have hc : 0 < (d:ℝ) * volume.real (ball (0:Body d) 1) :=
    mul_pos (by exact_mod_cast NeZero.pos d) hv
  rw [← mul_pos_iff_of_pos_left hc,← radial_integral,ballInfluence]
  exact ((integral_pos_iff_support_of_nonneg_ae (hm.mono fun x h => mul_nonneg h.1
    (norm_nonneg x)) hi').trans (by rw [measure_congr he])).trans
    (integral_pos_iff_support_of_nonneg_ae (hm.mono fun _ h => h.1) hi).symm

#print axioms radial_integral
#print axioms positive_moment_iff

end NonLocalLib.Kernel.SliceLimit
