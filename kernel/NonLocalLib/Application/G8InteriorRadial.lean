module

public import NonLocalLib.Application.G8InteriorProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A radial kernel whose divergence compares adjacent averaging radii
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Interior
open MeasureTheory Filter Topology Set Metric
open Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z p q v w : E} {R r s t a b c d A B C M L K σ : ℝ} {i j k : ℕ}

local notation "dim" => finrank ℝ E

def weight (x : E) := scalar dim ‖x‖
def coef (x : E) := primitive dim ‖x‖
def field (x : E) : E →L[ℝ] ℝ := coef x • innerSL ℝ x

theorem vanish_small (hx : ‖x‖ < 1/4) : weight x = 0 ∧ coef x = 0 := by
  have h₁ := ramp_left (t:=‖x‖) (by linarith)
  have h₂ := ramp_left (t:=2*‖x‖) (by linarith)
  simp [weight,coef,scalar,primitive,h₁.deriv_eq,h₁.self_of_nhds,h₂.self_of_nhds]

theorem vanish_large (hx : 1 ≤ ‖x‖) : weight x = 0 ∧ field x = 0 := by
  have h₁ := ramp_right (t:=‖x‖) (by linarith)
  have h₂ := ramp_right (t:=2*‖x‖) (by linarith)
  simp [weight,field,coef,scalar,primitive,h₁.deriv_eq,h₁.self_of_nhds,h₂.self_of_nhds]

theorem weight_smooth : ContDiff ℝ ∞ (weight (E:=E)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : x = 0
  · subst x
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0:E) (by norm_num : (0:ℝ)<1/4)] with x hx
    exact (vanish_small (mem_ball_zero_iff.mp hx)).1
  exact (scalar_smooth dim).contDiffAt.comp x (contDiffAt_id.norm ℝ h)

theorem coef_smooth : ContDiff ℝ ∞ (coef (E:=E)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : x = 0
  · subst x
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0:E) (by norm_num : (0:ℝ)<1/4)] with x hx
    exact (vanish_small (mem_ball_zero_iff.mp hx)).2
  exact (primitive_smooth dim).contDiffAt.comp x (contDiffAt_id.norm ℝ h)

theorem field_smooth : ContDiff ℝ ∞ (field (E:=E)) :=
  coef_smooth.smul (innerSL ℝ (E:=E)).contDiff

variable [FiniteDimensional ℝ E]

theorem weight_compact : HasCompactSupport (weight (E:=E)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) 1) <| by
    intro x hx
    exact mem_closedBall_zero_iff.mpr (le_of_not_gt fun hh => hx (vanish_large hh.le).1)

theorem field_compact : HasCompactSupport (field (E:=E)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) 1) <| by
    intro x hx
    exact mem_closedBall_zero_iff.mpr (le_of_not_gt fun hh => hx (vanish_large hh.le).2)

omit [FiniteDimensional ℝ E] in
theorem weight_nonneg (x : E) : 0 ≤ weight x :=
  div_nonneg (mul_nonneg (ramp_nonneg _) (norm_nonneg _)) (by positivity : 0 ≤ ‖x‖^dim)

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
def mass := ∫ x : E, weight x ∂μ

theorem mass_pos [Nontrivial E] : 0 < mass μ := by
  obtain ⟨x,hx⟩ := exists_ne (0:E)
  obtain ⟨t,ht,hp⟩ := ramp_increases
  have hn := norm_pos_iff.mpr hx
  let y := (t/‖x‖) • x
  have hy : ‖y‖ = t := by
    unfold y
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hn.ne']
  apply integral_pos_of_integrable_nonneg_ne_zero (x:=y)
    weight_smooth.continuous (weight_smooth.continuous.integrable_of_hasCompactSupport
      weight_compact) weight_nonneg
  unfold weight scalar
  rw [hy]
  positivity

end NonLocalLib.Application.G8.Interior
