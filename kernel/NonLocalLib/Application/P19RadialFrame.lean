module
public import NonLocalLib.Application.P19ChainedPrice
public import NonLocalLib.Kernel.InfluenceMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · A nondegenerate frame supplied by the actual radial density
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.Horizon
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel NonLocalLib.Kernel.Observation
open scoped Classical
variable {n : ℕ} {R δ t K a β : ℝ}
local notation "X" => Space n
variable {D : Set (Space n)} {u : Space n → Space n} {J f : ℝ → ℝ}
variable {μ : Measure (Space n)} [IsFiniteMeasure μ] {m : ℕ}

theorem unit_directions (ξ : X) : ‖direction ξ‖ ≤ 1 := by
  by_cases h : ξ = 0
  · simp [h,direction]
  simp [direction,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem radial_frame (n : ℕ) (J : ℝ → ℝ) :
    Frame (bonds n J) direction :=
  ⟨bonds_ac _ _, by unfold direction; fun_prop, .of_forall unit_directions⟩

theorem radial_covariance [NeZero n] (hJ : Influence n J)
    (hi : 0 < SliceLimit.ballInfluence n J) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : X, c * ‖y‖^2 ≤ ∫ ξ, ⟪y,direction ξ⟫^2 ∂bonds n J := by
  have := finite_bonds hJ
  have hμ : bonds n J ≠ 0 := by
    intro hz
    have hj := bonds_formula hJ (fun _ => 1)
    rw [hz] at hj
    simp only [mul_one,integral_zero_measure] at hj
    exact hi.ne hj
  obtain ⟨c,hc,he⟩ := cov_min (bonds_size n J) (bonds_ac _ _) hμ
  refine ⟨c,hc,fun y => (he y).trans ?_⟩
  have hm : Measurable (fun ξ : X => ⟪y,direction ξ⟫) :=
    continuous_inner.measurable.comp (measurable_const.prodMk (radial_frame n J).measurable)
  have hint : Integrable (fun ξ : X => ⟪y,direction ξ⟫^2) (bonds n J) := by
    refine (integrable_const (‖y‖^2)).mono' (hm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with ξ
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (unit_directions _))) _
  apply integral_mono_ae (cov_int (bonds_size n J) y) hint
  filter_upwards [bonds_size n J] with ξ hξ
  have h : ‖ξ‖ • direction ξ = ξ := by
    by_cases hz : ξ = 0
    · simp [hz]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) _
  calc
    ⟪y,ξ⟫^2 = ⟪y,‖ξ‖ • direction ξ⟫^2 := by rw [h]
    _ ≤ _ := by
      rw [real_inner_smul_right,mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hξ)

#print axioms unit_directions
#print axioms radial_frame
#print axioms radial_covariance

end NonLocalLib.Application.P19.Horizon
