module
public import NonLocalLib.Kernel.ThinMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative identification of one-sided mean values by measurable neighborhoods
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}
variable {L K σ δ : ℝ} {P : Set E}
variable {F : Type*} [NormedAddCommGroup F] {u : E → F} {c : F}

theorem trace_of_thin {M : ℝ} (hi : Integrable u volume)
    (hM : 0 ≤ M) (hb : ∀ᵐ y ∂volume, ‖u y‖ ≤ M)
    (h : ∀ ε : ℝ, 0 < ε → ∃ P : Set E, MeasurableSet P ∧
      (∀ y ∈ P, ‖u y-c‖ ≤ ε) ∧ thinCap Pᶜ x n) : capTrace u x n c := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨P,hp,hg,ht⟩ := h (ε/2) (half_pos hε)
  have hv := unit_ball_positive E
  let a := ε/2 * volume.real (ball (0:E) 1) / (M + ‖c‖ + 1)
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [self_mem_nhdsWithin,ht a ha] with r hr hs
  have hr' : 0 < r := hr
  change dist (capError u x n c r / volume.real (ball x r)) 0 < ε
  have h0 : 0 ≤ capError u x n c r := integral_nonneg (fun _ => norm_nonneg _)
  rw [Real.dist_eq,sub_zero,ball_scaling x hr',abs_of_nonneg (by positivity),div_lt_iff₀ (by positivity)]
  have hl := cap_split hi hb hp hg (half_pos hε).le x n r
  rw [ball_scaling x hr'] at hl
  have hw := mul_lt_mul_of_pos_right hs (show 0 < M + ‖c‖ + 1 by positivity)
  have heq : a * r^finrank ℝ E * (M + ‖c‖ + 1) =
      ε/2 * volume.real (ball (0:E) 1) * r^finrank ℝ E := by unfold a; field_simp
  rw [heq] at hw
  linarith [show 0 ≤ volume.real (capRegion x n r ∩ Pᶜ) from measureReal_nonneg]

#print axioms trace_of_thin

end NonLocalLib.Kernel.Slicing
