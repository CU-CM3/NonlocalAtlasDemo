module

public import NonLocalLib.Application.E5ParabolicContact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inside and outside contributions at a contact pair
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Parabolic
open MeasureTheory Filter Topology Set Metric
open Module Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open NonLocalLib.Kernel ImplicitFlow
open E6EulerSpatial E6EulerWeakStep
open E6Continue.Linear E6StepMoment
open E6MildTests E6Conservation E12Energy E5Tests
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {x y z : E}
    {a b e j s t h k d c p m w l A B C D L M K H α β δ κ θ ε q r R : ℝ}
    {u v f g φ ψ : E → ℝ}
local notation "dim" => finrank ℝ E
local notation "α₁" => exponent E 1
local notation "bond" => jumps μ 1 c
variable {G P T : Energy (jumps μ 1 c)} {D₁ W₀ W₁ : E → ℝ}

variable (hw : Touch μ c K R z d φ ψ u)

def reward (z : E) (R d : ℝ) (u : E → ℝ) (y : E) :=
  (ball z R).indicator (fun w => (u w-d)*floorK E R) y - spread E * debit z R u y

namespace Touch
include hw
omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure]

theorem active (hx : x ∈ ball z R → 0 ≤ u x) (hv : 0 < probe d φ ψ u x) :
    reward z R d u x ≤ 0 := by
  obtain ⟨hi,hp,_⟩ := hw.support hx hv
  rw [reward,indicator_of_mem (ball_subset_ball (by linarith [hw.radius] : R/2 ≤ R) hi)]
  apply sub_nonpos.mpr
  apply le_trans _ (mul_nonneg (spread_pos E).le (debit_nonneg z R u x))
  apply mul_nonpos_of_nonpos_of_nonneg _ (floor_pos E hw.radius).le
  rw [defect] at hp
  linarith [mul_le_of_le_one_right hw.height (hw.inner.range x).2]

theorem inactive (hi : x ∈ ball z (R/2)) (hy : y ∈ ball z R → 0 ≤ u y)
    (hn : probe d φ ψ u y = 0) (hne : x ≠ y) :
    reward z R d u y ≤ -defect d φ u y * radial α₁ (x-y) := by
  have hr := hw.radius
  by_cases hy' : y ∈ ball z R
  · have hf : defect d φ u y ≤ 0 := le_of_not_gt fun e => (hw.contact e (hy hy')).ne' hn
    rw [reward,indicator_of_mem hy']
    apply (sub_le_self _ (mul_nonneg (spread_pos E).le (debit_nonneg z R u y))).trans
    apply mul_le_mul _ (inner_lower hr (ball_subset_ball (by linarith : R/2 ≤ R) hi)
      hy' hne) (floor_pos E hr).le (neg_nonneg.mpr hf)
    rw [defect]
    linarith [mul_le_of_le_one_right hw.height (hw.inner.range y).2]
  have ho : y ∉ ball z (R/2) := fun e => hy' (ball_subset_ball (by linarith : R/2 ≤ R) e)
  rw [reward,indicator_of_notMem hy',zero_sub,debit,defect,cutoff_zero hw.inner ho,
    mul_zero,zero_sub,neg_neg,← mul_assoc]
  have hk := far_point hr hy' hi
  have hb := mul_le_mul_of_nonneg_right hk (le_max_right (-u y) 0)
  linarith only [hb,mul_le_mul_of_nonneg_right (le_max_left (-u y) 0) (rad_nn α₁ (x-y))]

theorem compare_pair (hx : x ∈ ball z R → 0 ≤ u x) (hy : y ∈ ball z R → 0 ≤ u y)
    :
    probe d φ ψ u x * reward z R d u y + probe d φ ψ u y * reward z R d u x ≤
      (defect d φ u x - defect d φ u y) *
        (probe d φ ψ u x - probe d φ ψ u y) * radial α₁ (x-y) := by
  rcases (hw.size x).1.eq_or_lt with h₁|h₁ <;> rcases (hw.size y).1.eq_or_lt with h₂|h₂
  · simp [← h₁,← h₂]
  · obtain ⟨hi,hp,_⟩ := hw.support hy h₂
    have hu := hw.inactive hi hx h₁.symm (by rintro rfl; exact h₂.ne h₁)
    rw [show radial α₁ (y-x) = radial α₁ (x-y) by rw [radial,radial,norm_sub_rev]] at hu
    rw [← h₁]
    linarith only [mul_le_mul_of_nonneg_left hu h₂.le,
      mul_nonneg (mul_nonneg h₂.le hp.le) (rad_nn α₁ (x-y))]
  · obtain ⟨hi,hp,_⟩ := hw.support hx h₁
    have hu := hw.inactive hi hy h₂.symm (by rintro rfl; exact h₁.ne h₂)
    rw [← h₂]
    linarith only [mul_le_mul_of_nonneg_left hu h₁.le,
      mul_nonneg (mul_nonneg h₁.le hp.le) (rad_nn α₁ (x-y))]
  apply le_trans (add_nonpos (mul_nonpos_of_nonneg_of_nonpos h₁.le (hw.active hy h₂))
    (mul_nonpos_of_nonneg_of_nonpos h₂.le (hw.active hx h₁)))
  apply mul_nonneg _ (rad_nn _ _)
  rw [(hw.support hx h₁).2.2,(hw.support hy h₂).2.2]
  rcases le_total (defect d φ u x) (defect d φ u y) with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (clip_mono h))
  exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (clip_mono h))

end Touch

end NonLocalLib.Application.E5Parabolic
