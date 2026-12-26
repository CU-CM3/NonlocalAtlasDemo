module

public import NonLocalLib.Application.G8ContinueCompare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Hardy estimates with a positive cutoff
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {z : E} {r : ℝ}
open Real NonLocalLib.Kernel.Campanato
variable [Nontrivial E] {Ω : Set E} {u v γ : E → ℝ} {G H : E → E →L[ℝ] ℝ}
  {s a L R : ℝ}


theorem compare (U : Weighted μ (ball 0 R) (power a) u G)
    (ha : 0 ≤ a) (hs : 0 < s) (hst : s < 1) (hr : 0 < r) :
    mass μ R (a+2) r u ≤
      8 * (s ^ finrank ℝ E)⁻¹ * energy μ (ball 0 R) (power a) G +
      8 * s ^ (a+2-finrank ℝ E) * mass μ R (a+2) (s*r) u := by
  obtain ⟨f,hc,hf,hd,ht,hw⟩ := U.approx
  let M := mass μ R (a+2) (s*r) u
  let V := energy μ (ball 0 R) (power a) G
  let A := s ^ (a+2-finrank ℝ E)
  let B := (s ^ finrank ℝ E)⁻¹
  have hp : 0 < A := by unfold A; positivity
  have hq : 0 < B := by unfold B; positivity
  have hl := (((hw.const_mul (8*B*(r^a)⁻¹)).add
    (ht.const_mul (8*A*((s*r)^(a+2))⁻¹ + 2*(r^(a+2))⁻¹))).const_add (8*B*V + 8*A*M))
  rw [mul_zero,mul_zero,add_zero,add_zero] at hl
  apply ge_of_tendsto hl
  refine Eventually.of_forall fun n => ?_
  have h₁ := mass_compare U.value (hf n) (by linarith : 0 ≤ a+2) hr
  have h₂ := smooth_compare (μ := μ) (R := R) (hc n) ha hs hst hr
  have h₃ := mul_le_mul_of_nonneg_left (grad_compare U (hd n) ha hr) hq.le
  have h₄ := mul_le_mul_of_nonneg_left
    (mass_compare (hf n) U.value (by linarith : 0 ≤ a+2) (mul_pos hs hr)) hp.le
  simp_rw [sub_sq_comm (f n _) (u _)] at h₄
  dsimp [M,V,A,B] at *
  linarith only [h₁,h₂,h₃,h₄]

omit [Nontrivial E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem nested_mass (U : MemLp u 2 (μ.restrict (ball 0 R))) (ha : 0 ≤ a)
    (hs : 0 < s) (hr : 0 < r) (hR : r ≤ R) :
    mass μ R a (s*r) u ≤ mass μ R a r u +
       ((s*r)^a)⁻¹ * ∫ x in ball 0 r, u x^2 ∂μ := by
  let S := ball (0:E) r
  let B := ball (0:E) R
  have hS : MeasurableSet S := measurableSet_ball
  have hi : IntegrableOn (S.indicator (fun x => u x^2)) B μ :=
    U.integrable_sq.indicator hS
  have hk := shell_integrable U ha hr
  have he : ∫ x in B, S.indicator (fun y => u y^2) x ∂μ =
      ∫ x in S, u x^2 ∂μ := by
    rw [setIntegral_indicator hS,inter_eq_self_of_subset_right (ball_subset_ball hR)]
  unfold mass
  rw [← he,←integral_const_mul,←integral_add hk (hi.const_mul _)]
  apply integral_mono (shell_integrable U ha (mul_pos hs hr)) (hk.add (hi.const_mul _))
  intro x
  change shell a (s*r) x * u x^2 ≤ shell a r x * u x^2 +
     ((s*r)^a)⁻¹ * S.indicator (fun y => u y^2) x
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    exact (mul_le_mul_of_nonneg_right (shell_le x ha (mul_pos hs hr)) (sq_nonneg _)).trans
      (le_add_of_nonneg_left (mul_nonneg (shell_pos _ _ hr).le (sq_nonneg _)))
  rw [indicator_of_notMem hx,mul_zero,add_zero]
  have hnr : r ≤ ‖x‖ := by simpa [S,mem_ball] using hx
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply inv_anti₀ (rpow_pos_of_pos (lt_of_lt_of_le hr (le_max_left _ _)) _)
  exact rpow_le_rpow (by positivity) ((max_eq_right hnr).le.trans (le_max_right _ _)) ha

end NonLocalLib.Application.G8.Balls
