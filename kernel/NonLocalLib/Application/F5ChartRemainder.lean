module

public import NonLocalLib.Application.F5ChartSlope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Obtaining the derivative from a uniform geometric remainder
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Chart
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature FlatScale Passage
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ D M C B : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q w : Space n} {i j : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : H →ₗᵢ[ℝ] Space n} {u : Space n → ℝ}
variable {y' z' : H} {f : H → ℝ} {A : H → H →L[ℝ] ℝ}

def Estimate (f : H → ℝ) (A : H → H →L[ℝ] ℝ) (α C : ℝ) : Prop :=
  ∀ y, ‖y‖ < 9/16 → ∀ z, ‖z‖ < 9/16 →
    |f z - f y - A y (z-y)| ≤ C * ‖z-y‖^α * ‖z-y‖

theorem from_geometry (hl : Frame e L) (ha : 0 < α) (hc : 0 < C)
    (hg : Good E e α C) (hf : ∀ y, ‖y‖ < 9/16 →
      point L e y (f y) ∈ edge E ∧ ‖point L e y (f y)‖ < 3/4) :
    ∃ A : H → H →L[ℝ] ℝ, (∀ y, ‖y‖ < 9/16 → ‖A y‖ ≤ 2) ∧
      Estimate f A α (6*C*(3:ℝ)^α) := by
  let P := fun y => point L e y (f y)
  have hh (y : H) : ∃ w : X, ‖y‖ < 9/16 → TangentAt E (P y) e w α C := by
    by_cases hy : ‖y‖ < 9/16
    · obtain ⟨w,hw⟩ := hg _ (hf y hy).1 (hf y hy).2
      exact ⟨w,fun _ => hw⟩
    exact ⟨0,fun h => (hy h).elim⟩
  choose w hw using hh
  refine ⟨fun y => incline L e (w y),fun y hy => incline_bound (hw y hy) L,?_⟩
  intro y hy z hz
  have h₀ := hw y hy
  have h₁ : P z - P y = point L e (z-y) (f z - f y) := point_diff _ _ _ _
  have hn := chord_length hl h₀ (hf z hz).1 (hf z hz).2 h₁
  have hp := h₀.power (P z) (hf z hz).1
  have ht := (congrArg abs (linear_eq h₀ L (z-y) (f z - f y)))
  rw [abs_mul,← h₁] at ht
  have h₂ : C * ‖P z - P y‖^α * ‖P z - P y‖ ≤
      C * (3 * ‖z-y‖)^α * (3 * ‖z-y‖) :=
    mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hn ha.le) hc.le) hn (norm_nonneg _) (by positivity)
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤3) (norm_nonneg _)] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₀.transverse
    (abs_nonneg (f z - f y - incline L e (w y) (z-y)))
  linarith only [h₃,ht,hp,h₂,abs_nonneg (f z - f y - incline L e (w y) (z-y))]

theorem Estimate.derivative (h : Estimate f A α C) (ha : 0 < α)
    (hy : ‖y'‖ < 9/16) : HasFDerivAt f (A y') y' := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc
  have h₁ : Continuous (fun z : H => C * ‖z-y'‖^α) :=
    continuous_const.mul ((Real.continuous_rpow_const ha.le).comp
      (continuous_id.sub continuous_const).norm)
  have h₂ : C * ‖y'-y'‖^α < c := by simpa [Real.zero_rpow ha.ne'] using hc
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hy),
    (h₁.tendsto y').eventually (gt_mem_nhds h₂)] with z hz hz'
  rw [Real.norm_eq_abs]
  exact (h _ hy _ hz).trans (mul_le_mul_of_nonneg_right (le_of_lt hz') (norm_nonneg _))

end NonLocalLib.Application.F5.Chart
