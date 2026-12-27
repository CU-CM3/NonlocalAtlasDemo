module

public import NonLocalLib.Application.H7SideIntegrate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common constant independent of the time step, mesh, load and data regime
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {C D K M r t τ : ℝ}
variable {θ φ R d α : ℝ} {μ : Measure ℝ} {smooth : Bool} {ζ : ℂ}
    {L N J : ℂ → E}
open NonLocalLib.Application.H9Continue
open NonLocalLib.Kernel.SectorIntegral
variable {err : E} {A : Narrow K d θ}

theorem uniform_inversion (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (M : ℝ) (hm : 0 ≤ M) (hk : 1 ≤ K) :
    ∃ θ C : ℝ, π/2 < θ ∧ θ < π ∧ 0 ≤ C ∧
    ∀ (T U : E →ₗ[ℂ] E) (μ : Measure ℝ) (t τ r α : ℝ) (smooth : Bool) (f g err : E)
      (L N J : ℂ → E), 0 < α → α < 1 → 0 < τ → τ ≤ t → 0 ≤ r →
      Sectorial T K → Sectorial U K → (∀ x, ‖T x-U x‖ ≤ M*r*‖x‖) →
      Inversion T U f g L N J μ smooth K τ t (cutoffRadius τ θ) θ α err →
      ‖err‖ ≤ C*(τ*t^(sigma smooth α-1) + r*t^(sigma smooth α-α))*‖f‖ := by
  obtain ⟨d,θ,a⟩ := narrow_exists hk
  obtain ⟨D,hD,clk⟩ := clock_bound
  let W := max ((1+gain K^2)*M) (timeCost K (budget D))
  have hW := (a.cost hD).trans (le_max_right ((1+gain K^2)*M) _)
  refine ⟨θ,contourCost θ * W,a.angle,a.limit,mul_nonneg a.contour hW,?_⟩
  intro T U μ t τ r α smooth f g err L N J ha ha' ht hτ hr S Q e b
  have hp := ht.trans_le hτ
  have hl : τ*t⁻¹ ≤ π := by
    rw [← div_eq_mul_inv]
    exact ((div_le_one hp).mpr hτ).trans (by linarith [pi_gt_three])
  have sc := cutoff_sector ht (inv_pos.mpr hp) hl a.angle a.limit
  apply (b.integrate a sc ha.le ha'.le hD clk S Q (mul_nonneg hm hr) e).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [mul_assoc (contourCost θ) W]
  apply mul_le_mul_of_nonneg_left _ a.contour
  have x : (1+gain K^2)*M ≤ W := le_max_left _ _
  have y : timeCost K (budget D) ≤ W := le_max_right _ _
  linarith [mul_le_mul_of_nonneg_right x (show 0 ≤ r*t^(sigma smooth α-α) by positivity),
    mul_le_mul_of_nonneg_right y (show 0 ≤ τ*t^(sigma smooth α-1) by positivity)]

end NonLocalLib.Application.H7.OneSided
