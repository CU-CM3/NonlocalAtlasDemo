module

public import NonLocalLib.Application.E5ParabolicOutside
public import NonLocalLib.Application.E5ParabolicTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform loss of localized mass under a controlled adverse tail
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
    {a b e j s t h k d c p m w l A B C D L M K H α β δ κ θ ε q r R : ℝ}
    {u v f g φ ψ : E → ℝ}
local notation "dim" => finrank ℝ E
local notation "α₁" => exponent E 1

def expense (μ : Measure E) (c K : ℝ) := (4*K+2*c*spread E)*vol μ

omit [BorelSpace E] [Nontrivial E] in
theorem expense_pos (μ : Measure E) [μ.IsAddHaarMeasure] (hc : 0 < c) (hK : 0 < K) :
    0 < expense μ c K := by
  have h₁ := spread_pos E
  have h₂ := vol_pos μ
  unfold expense
  positivity

omit [NormedSpace ℝ E] [NormedAddCommGroup E] [BorelSpace E]
    [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem Limited.multiply (hu : Limited μ u) (hv : Integrable v μ) :
    Integrable (fun x => u x * v x) μ := by
  obtain ⟨hm,B,hb⟩ := hu
  exact hv.bdd_mul hm.aestronglyMeasurable (c:=B) (by simpa [Cap,Real.norm_eq_abs] using hb)

theorem mass_loss (hw : Cutoff μ c K R z φ) (hr : 0 < R) (hc : 0 < c)
    (hA : 0 < A) (hu : Limited μ u)
    (h₀ : ∀ᵐ x ∂μ, x ∈ ball z R → u x ∈ Icc (0:ℝ) A)
    (he : burden μ z R u ≤ A/R) :
    (∫ x, u x * response μ c φ x ∂μ) ≤ expense μ c K * (R^dim*A/R) := by
  let B := 2*c*spread E * (R^dim * vol μ)
  have hv := vol_pos μ
  have hS := spread_pos E
  have hB : 0 < B := by unfold B; positivity
  have hi := (hu.multiply (response_int hw))
  have hm := (integrable_indicator_iff measurableSet_ball).mpr
    (show IntegrableOn (fun _ => A*(4*K/R)) (ball z R) μ from
      integrableOn_const measure_ball_lt_top.ne)
  apply (integral_mono_ae hi (hm.add ((debit_int hr hu (z:=z)).const_mul B)) ?_).trans
  · simp only [Pi.add_apply]
    rw [integral_add hm ((debit_int hr hu (z:=z)).const_mul B),integral_indicator measurableSet_ball,
      setIntegral_const,smul_eq_mul,volume_ball μ hr,integral_const_mul]
    apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hB.le))
    unfold B expense
    exact le_of_eq (by ring)
  filter_upwards [h₀] with x hx
  change u x * response μ c φ x ≤ (ball z R).indicator (fun _ => A*(4*K/R)) x +
    B * debit z R u x
  by_cases hx' : x ∈ ball z R
  · rw [indicator_of_mem hx']
    apply le_add_of_le_of_nonneg _ (mul_nonneg hB.le (debit_nonneg _ _ _ _))
    apply (mul_le_mul_of_nonneg_left (le_abs_self _) (hx hx').1).trans
    exact mul_le_mul (hx hx').2 (response_cap hw x) (abs_nonneg _) hA.le
  rw [indicator_of_notMem hx',zero_add,debit,← mul_assoc,mul_comm (B * _)]
  obtain ⟨h₁,h₂⟩ := outside hw hr hc hx'
  have h₃ : u x * response μ c φ x = (-u x) * |response μ c φ x| := by
    rw [abs_of_nonpos h₁,neg_mul_neg]
  rw [h₃]
  exact (mul_le_mul_of_nonneg_right (le_max_left _ 0) (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left h₂ (le_max_right _ _))

end NonLocalLib.Application.E5Parabolic
