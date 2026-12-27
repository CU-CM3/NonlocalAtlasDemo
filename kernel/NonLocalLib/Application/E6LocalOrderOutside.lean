module

public import NonLocalLib.Application.E6LocalOrderPairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control off the enlarged support by an operator of order one
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue.Spectral.LocalOrder
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff RealInnerProductSpace
open E6TimePairing E6Dissipation E6Coercivity E6EulerSpatial
open Variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r m a b h p q K B s d δ ε A D : ℝ} {φ ψ w v u g f : E → ℝ} {ξ z : E}
    {S M H : ℕ → ℝ} {V : ℕ → E → ℝ}

variable [Nontrivial E]

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem tail_control (hk : HasCompactSupport φ) :
    ∃ r : ℝ, ∀ x : E, r < ‖x‖ → ∀ σ ≥ (1:ℝ), ∀ z : E,
      |probe σ φ (z,x)| ≤ |probe 1 φ (z,x)| := by
  obtain ⟨R,hR⟩ := (IsCompact.isBounded hk).subset_closedBall (0:E)
  have hh (y : E) (hy : R < ‖y‖) : φ y = 0 := by
    by_contra ht
    have h := mem_closedBall.mp (hR (subset_tsupport φ ht))
    rw [dist_zero_right] at h
    exact hy.not_ge h
  refine ⟨R + 1, fun x hx σ hs z => ?_⟩
  rcases le_total 1 ‖z‖ with hz|hz
  · simp only [probe,abs_mul,abs_of_nonneg (rad_nn _ _)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hz (neg_le_neg (add_le_add le_rfl hs))) (abs_nonneg _)
  · have ha : R < ‖x + z‖ := by linarith [norm_sub_le (x+z) z, show ‖x+z-z‖ = ‖x‖ by simp]
    have hb : R < ‖x - z‖ := by linarith [norm_add_le (x-z) z, show ‖x-z+z‖ = ‖x‖ by simp]
    simp [probe,second,hh x (by linarith),hh _ ha,hh _ hb]

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
