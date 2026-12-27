module

public import NonLocalLib.Application.B7FlowStrong
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Strong approximation in the space of energy paths
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B7.Flow
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open ContinuousLinearMap

variable {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ}

variable {m L M : ℝ} {J : V →L[ℝ] H} {A : Paths T V →L[ℝ] Paths T V}


omit [CompleteSpace V] in
theorem norm_sq_int (u : Paths T V) :
    Integrable (fun t => ‖u t‖^2) (clock T) ∧ (∫ t, ‖u t‖^2 ∂clock T) = ‖u‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using
    And.intro (L2.integrable_inner (𝕜 := ℝ) u u) (L2.inner_def (𝕜 := ℝ) u u).symm

theorem smooth_paths (hj : Function.Injective J) (u : Paths T V) :
    Tendsto (fun n => lift T (smooth J n) u) atTop (𝓝 u) := by
  let F (n : ℕ) := lift T (smooth J n) u - u
  have h (n : ℕ) : ∀ᵐ t ∂clock T, F n t = smooth J n (u t) - u t := by
    filter_upwards [lift_ae (smooth J n) u,Lp.coeFn_sub (lift T (smooth J n) u) u]
      with t ht he
    rw [show F n t = _ from he,Pi.sub_apply,ht]
  have lim : Tendsto (fun n => ∫ t, ‖F n t‖^2 ∂clock T) atTop (𝓝 (∫ _ : ℝ, (0:ℝ) ∂clock T)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => 4 * ‖u t‖^2)
      (fun n => (norm_sq_int (F n)).1.aestronglyMeasurable)
      ((norm_sq_int u).1.const_mul _) ?_ ?_
    · intro n
      filter_upwards [h n] with t ht
      rw [Real.norm_of_nonneg (sq_nonneg _),ht]
      have hl : ‖smooth J n (u t)-u t‖ ≤ 2*‖u t‖ :=
        (norm_sub_le _ _).trans (by linarith [smooth_le J n (u t)])
      exact (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans_eq (by ring)
    filter_upwards [ae_all_iff.mpr h] with t ht
    simp_rw [ht]
    simpa using ((smooth_tendsto hj (u t)).sub_const (u t)).norm.pow 2
  have he (n : ℕ) : (∫ t, ‖F n t‖^2 ∂clock T) = ‖F n‖^2 := (norm_sq_int _).2
  simp_rw [he,integral_zero] at lim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,F] using lim.sqrt

end NonLocalLib.Application.B7.Flow
