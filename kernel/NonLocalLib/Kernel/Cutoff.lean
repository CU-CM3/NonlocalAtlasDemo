module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering mass from expanding cutoff tests

Work at a fixed terminal time and test the difference of the two traces.
Only the cutoff pairings are passed to the limit. No exchange of an
infinite-volume limit with time differentiation is used.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Cutoff
open MeasureTheory Filter Set Topology Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u f : X → ℝ} {φ : ℕ → X → ℝ}

/-- Measurable cutoffs tending to one, bounded by one in absolute value. -/
structure Exhausts (μ : Measure X) (φ : ℕ → X → ℝ) : Prop where
  meas : ∀ n, AEStronglyMeasurable (φ n) μ
  bound : ∀ n, ∀ᵐ x ∂μ, |φ n x| ≤ 1
  point : ∀ᵐ x ∂μ, Tendsto (fun n => φ n x) atTop (𝓝 1)

def change (μ : Measure X) (φ : ℕ → X → ℝ) (u f : X → ℝ) (n : ℕ) :=
  ∫ x, (u x - f x) * φ n x ∂μ

theorem massLimit (hφ : Exhausts μ φ) (hu : Integrable u μ) (hf : Integrable f μ) :
    Tendsto (change μ φ u f) atTop (𝓝 ((∫ x, u x ∂μ) - ∫ x, f x ∂μ)) := by
  rw [← integral_sub hu hf]
  unfold change
  refine tendsto_integral_of_dominated_convergence (fun x => |u x - f x|)
    (fun n => (hu.sub hf).aestronglyMeasurable.mul (hφ.meas n)) (hu.sub hf).abs ?_ ?_
  · intro n
    filter_upwards [hφ.bound n] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hx
  · filter_upwards [hφ.point] with x hx
    simpa only [mul_one] using hx.const_mul (u x - f x)

theorem recover (hφ : Exhausts μ φ) (hu : Integrable u μ) (hf : Integrable f μ)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (test : ∀ᶠ n in atTop, |change μ φ u f n| ≤ b n) :
    (∫ x, u x ∂μ) = ∫ x, f x ∂μ := by
  have h := le_of_tendsto_of_tendsto (massLimit hφ hu hf).abs hb test
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- Negative powers of an expanding length kill a uniformly bounded flux. -/
theorem power (hφ : Exhausts μ φ) (hu : Integrable u μ) (hf : Integrable f μ)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {p K : ℝ} (hp : p < 0)
    (test : ∀ᶠ n in atTop, |change μ φ u f n| ≤ K * R n ^ p) :
    (∫ x, u x ∂μ) = ∫ x, f x ∂μ := by
  have hh : Tendsto (fun n => R n ^ p) atTop (𝓝 0) := by
    simpa only [neg_neg, Function.comp_def] using (tendsto_rpow_neg_atTop (neg_pos.mpr hp)).comp hR
  exact recover hφ hu hf (by simpa using hh.const_mul K) test

end NonLocalLib.Kernel.Cutoff
