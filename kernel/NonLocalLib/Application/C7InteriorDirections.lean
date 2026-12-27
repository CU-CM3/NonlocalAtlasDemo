module

public import NonLocalLib.Application.C7InteriorProjection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C7 · A strictly positive directional average on any open ball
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


variable {w : E} {ρ : ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem axial_bound (z v : E) : ⟪unit z,v⟫^2 ≤ ‖v‖^2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _)
    ((abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (unit_le z))) 2

theorem directions_pos (w : E) (hρ : 0 < ρ) {v : E} (hv : ‖v‖ = 1) :
    0 < ∫ z in ball w ρ, ⟪unit z,v⟫^2 := by
  have hi : IntegrableOn (fun z => ⟪unit z,v⟫^2) (ball w ρ) := by
    exact (integrableOn_const measure_ball_lt_top.ne (C := ‖v‖^2)).mono_nonneg
      (by unfold unit; fun_prop) (Eventually.of_forall fun z => sq_nonneg _)
      (Eventually.of_forall fun z => axial_bound z v)
  rw [integral_pos_iff_support_of_nonneg (fun z => sq_nonneg _) hi,
    Measure.restrict_apply' measurableSet_ball]
  let G := fun z : E => ⟪z,v⟫
  have ho : IsOpen (Function.support G) := (continuous_id.inner continuous_const).isOpen_support
  have hn : (Function.support G ∩ ball w ρ).Nonempty := by
    by_cases he : ⟪w,v⟫ = 0
    · refine ⟨w + (ρ/2) • v,?_,?_⟩
      · change ⟪w + (ρ/2) • v,v⟫ ≠ 0
        rw [inner_add_left,he,real_inner_smul_left,real_inner_self_eq_norm_sq,hv]
        positivity
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left,norm_smul,hv,Real.norm_of_nonneg (by positivity)]
        linarith
    exact ⟨w,he,mem_ball_self hρ⟩
  refine ((ho.inter isOpen_ball).measure_pos volume hn).trans_le (measure_mono ?_)
  intro z hz
  have he : ⟪z,v⟫ ≠ 0 := hz.1
  have hne : z ≠ 0 := by intro h; simp [h] at he
  refine ⟨?_,hz.2⟩
  change ⟪unit z,v⟫ ^ 2 ≠ 0
  rw [unit,real_inner_smul_left]
  exact pow_ne_zero _ (mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hne)) he)

theorem directions [Nontrivial E] (w : E) (hρ : 0 < ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : E, c * ‖v‖^2 ≤ ∫ z in ball w ρ, ⟪unit z,v⟫^2 := by
  let f (v : E) := ∫ z in ball w ρ, ⟪unit z,v⟫^2
  have h : ContinuousOn f (sphere 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_of_dominated (F := fun v : sphere (0:E) 1 => fun z : E =>
        ⟪unit z,v.val⟫^2) (bound := fun _ => (1:ℝ))
      (fun v => by unfold unit; fun_prop) ?_ (integrableOn_const measure_ball_lt_top.ne)
        (Eventually.of_forall fun z => by fun_prop)
    intro v
    have hv : ‖v.val‖ = 1 := by simp
    filter_upwards with z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (axial_bound _ _).trans_eq (by rw [hv, one_pow])
  obtain ⟨x,hx,hm⟩ := (isCompact_sphere (0:E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) h
  refine ⟨f x,directions_pos w hρ (by simpa [mem_sphere] using hx),fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hmin : f x ≤ f (unit v) := hm (by simp [unit,norm_smul,hn])
  refine (mul_le_mul_of_nonneg_right hmin (sq_nonneg _)).trans_eq ?_
  unfold f
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with z
  rw [← mul_pow, show ⟪unit z,unit v⟫ * ‖v‖ = ⟪unit z,v⟫ by
    unfold unit; rw [real_inner_smul_right]; field_simp]

end NonLocalLib.Application.C7.Interior
