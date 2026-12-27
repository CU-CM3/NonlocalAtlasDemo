module

public import NonLocalLib.Application.E5ParabolicDistances
public import NonLocalLib.Application.E6ContinueWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Localization and exterior decay of the half-Laplacian of a cutoff
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Parabolic
open MeasureTheory Filter Topology Set Metric
open Module Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open E6Continue.Linear E6StepMoment
open E6MildTests E6Conservation E12Energy E5Tests
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {x y z : E}
    {a b e j s t k d c p m w l A B C D L M K H α β δ κ θ ε q r R : ℝ}
    {u v f g φ ψ : E → ℝ}
local notation "dim" => finrank ℝ E
local notation "α₁" => exponent E 1

abbrev Cutoff (μ : Measure E) (c K R : ℝ) (z : E) (φ : E → ℝ) :=
  Window μ 1 c K (R/4) z φ

abbrev response (μ : Measure E) (c : ℝ) (φ : E → ℝ) := E6Conservation.image μ α₁ c φ

theorem cutoffs (μ : Measure E) [μ.IsAddHaarMeasure] (c : ℝ) :
    ∃ K > (0:ℝ), ∀ R > (0:ℝ), ∀ z : E, ∃ φ, Cutoff μ c K R z φ := by
  obtain ⟨K,hK,h⟩ := windows μ (by norm_num : (1:ℝ) ∈ Ioo (0:ℝ) 2) c
  exact ⟨K,hK,fun R hR => h _ (by positivity)⟩

section
variable (h : Cutoff μ c K R z φ)
include h

omit [Nontrivial E] [μ.IsAddHaarMeasure] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem cutoff_zero (hx : x ∉ ball z (R/2)) : φ x = 0 :=
  h.outside x (by linarith [show R/2 ≤ dist x z from not_lt.mp hx])

omit [Nontrivial E] [μ.IsAddHaarMeasure] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem response_cap (x : E) : |response μ c φ x| ≤ 4*K/R := by
  apply (h.flux x).trans_eq
  rw [Real.rpow_neg_one]
  ring

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem cutoff_int : Integrable φ μ :=
  h.smooth.continuous.integrable_of_hasCompactSupport h.compact

theorem response_int : Integrable (response μ c φ) μ :=
  (image_control (h.smooth.of_le (by simp)) h.compact
    (fun y => (abs_of_nonneg (h.range y).1).trans_le (h.range y).2)
    (gain_int μ (by unfold exponent; linarith : (dim:ℝ) < α₁)
      (by unfold exponent; linarith)) c).1

theorem cut_mass (hr : 0 < R) :
    (R/4)^dim * vol μ ≤ (∫ y, φ y ∂μ) ∧ (∫ y, φ y ∂μ) ≤ R^dim * vol μ := by
  have lo := h.range
  have hi := cutoff_int h
  constructor
  · rw [← volume_ball μ (by positivity : 0 < R/4) z]
    apply le_trans _ (setIntegral_le_integral (s:=ball z (R/4)) hi (Eventually.of_forall (fun x => (lo x).1)))
    have he : (∫ y in ball z (R/4), φ y ∂μ) = ∫ _ in ball z (R/4), (1:ℝ) ∂μ :=
      setIntegral_congr_fun measurableSet_ball (fun y hy => h.inside y hy)
    rw [he,setIntegral_const,smul_eq_mul,mul_one]
  rw [← volume_ball μ hr z,← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s:=ball z R) (fun x hx => cutoff_zero h (fun e => hx (ball_subset_ball (by linarith : R/2 ≤ R) e)))]
  have := MeasureTheory.isFiniteMeasure_restrict.mpr
    (show μ (ball z R) ≠ ⊤ from measure_ball_lt_top.ne)
  apply (integral_mono hi.restrict (integrable_const (1:ℝ)) (fun x => (lo x).2)).trans_eq
  rw [setIntegral_const,smul_eq_mul,mul_one]

end

end NonLocalLib.Application.E5Parabolic
