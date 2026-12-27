module

public import NonLocalLib.Application.G8InteriorScales
public import NonLocalLib.Application.G8InteriorRadii
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Passing local mass bounds to the original gradient
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Interior
open MeasureTheory Filter Topology Set Metric
open Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z p q v w : E} {R r s t a b c d A B C M L K σ : ℝ} {i j k : ℕ}
variable {Ω U : Set E} {u F ψ : E → ℝ} {G : E → E →L[ℝ] ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : E → Y} {P : E → Y}
variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
local notation "dim" => finrank ℝ E
local notation "vol₁" => μ.real (ball (0:E) 1)
variable [Nontrivial E]

theorem lower [CompleteSpace Y] (hg : Integrable g μ) (hR : 0 < R)
    (hh : ∀ j, amount μ (avg μ g (rad R j)) r x ≤ C) :
    mass μ * amount μ g r x ≤ C := by
  let h := fun (j : ℕ) (y : E) => min ‖avg μ g (rad R j) y‖ (mass μ * ‖g y‖)
  let ν := μ.restrict (ball x r)
  have hm := mass_pos μ
  have hl : Integrable (fun y => mass μ * ‖g y‖) ν := (hg.norm.const_mul _).integrableOn
  have ha (j) : Integrable (h j) ν :=
    (show Integrable (fun y => ‖avg μ g (rad R j) y‖) ν from
      int_ball (avg_continuous hg _).norm _ _).inf hl
  have h₁ : Tendsto (fun j => ∫ y, h j y ∂ν) atTop
      (𝓝 (∫ y, mass μ * ‖g y‖ ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun y => mass μ * ‖g y‖)
    · exact fun j => (ha j).aestronglyMeasurable
    · exact hl
    · intro j
      refine Eventually.of_forall fun y => ?_
      have hp : 0 ≤ h j y := by unfold h; positivity
      rw [Real.norm_of_nonneg hp]
      exact min_le_right _ _
    · filter_upwards [ae_restrict_of_ae (s:=ball x r) (average_points hg)] with y hy
      have h₂ := (hy.comp (rad_lim_pos hR)).norm
      rw [norm_smul,Real.norm_of_nonneg hm.le] at h₂
      have h₃ := h₂.min (tendsto_const_nhds (x:=mass μ * ‖g y‖))
      rw [min_self] at h₃
      exact h₃
  rw [integral_const_mul] at h₁
  apply le_of_tendsto h₁
  filter_upwards with j
  exact (integral_mono (ha j) (int_ball (avg_continuous hg _).norm x r)
    (fun _ => min_le_left _ _)).trans (hh j)

theorem step_amount (h : Weak μ Ω u G F) (ht : 0 < t) (hr : 0 < r)
    (hi : closedBall x (2*max t r) ⊆ Ω)
    (hm : 0 ≤ M) (hp : ∀ z : E, ‖field z‖ ≤ M)
    (hs : amount μ F (2*max t r) x ≤ (max t r)^dim * C) :
    amount μ (avg μ G (t/2)) r x ≤ amount μ (avg μ G t) r x + t * (r^dim * vol₁ * (M*C)) := by
  have h₀ := bound_scale field_kernel h.source ht hr hm hp hs
  apply LE.le.trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₀ ht.le))
  unfold amount
  have h₁ := int_ball (avg_continuous h.grad t).norm x r (μ:=μ)
  have h₂ : Integrable (fun y => ‖wave μ field F t y‖) (μ.restrict (ball x r)) :=
    int_ball (field_kernel.continuous h.source t).norm x r
  rw [← integral_const_mul,← integral_add h₁ (h₂.const_mul t)]
  apply setIntegral_mono_on (int_ball (avg_continuous h.grad (t/2)).norm x r)
    (h₁.add (h₂.const_mul t)) measurableSet_ball
  intro y hy
  have hb : closedBall y t ⊆ Ω := by
    intro z hz
    apply hi
    rw [mem_closedBall] at hz ⊢
    linarith [dist_triangle z y x,mem_ball.mp hy,le_max_left t r,le_max_right t r]
  have hh' := norm_sub_norm_le (avg μ G (t/2) y) (avg μ G t y)
  rw [h.increment ht hb,norm_smul,Real.norm_of_nonneg ht.le] at hh'
  exact sub_le_iff_le_add'.mp hh'

end NonLocalLib.Application.G8.Interior
