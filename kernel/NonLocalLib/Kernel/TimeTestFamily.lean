module
public import NonLocalLib.Kernel.TestTransport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Testing local strong convergence through transported short segments
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {d : ℕ} {U : Set (Body d)} {δ : ℕ → ℝ}
  {μ : Measure (Body d)} [IsFiniteMeasure μ] [IsFiniteMeasure (volume.restrict U)]
  {F G E : Pair d → ℝ} {A W : ℕ → Pair d → ℝ}

structure TestFamily (μ : Measure (Body d)) (U : Set (Body d)) (W : ℕ → Pair d → ℝ)
    (E : Pair d → ℝ) (M : ℝ) : Prop where
  meas : ∀ n, Measurable (W n)
  meas' : Measurable E
  bound : ∀ n, ∀ᵐ y ∂μ.prod (volume.restrict U), |W n y| ≤ M
  bound' : ∀ᵐ y ∂μ.prod (volume.restrict U), |E y| ≤ M
  localize : ∀ η > (0:ℝ), ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop,
    ∀ᵐ ξ ∂μ, ∀ x, ∀ t : ℝ, 0 ≤ t → t ≤ r →
      |W n (step t (ξ,x)) - E (ξ,x)| ≤ η ∧ (x ∉ U → W n (step t (ξ,x)) = 0)

theorem averaged_pair
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {A : ℕ → α → ℝ} {G E : α → ℝ}
    (he : Measurable E) (hb : ∀ᵐ y ∂ν, |E y| ≤ M)
    (ha : ∀ n, Integrable (A n) ν) (hg : Integrable G ν)
    (h : Tendsto (fun n => ∫ y, |A n y-G y| ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y, E y * A n y ∂ν) atTop (𝓝 (∫ y, E y * G y ∂ν)) := by
  have h' := h.const_mul M
  rw [mul_zero] at h'
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h')
  have hB : ∀ᵐ y ∂ν, ‖E y‖ ≤ M := by simpa only [Real.norm_eq_abs] using hb
  rw [← integral_sub ((ha n).bdd_mul he.aestronglyMeasurable hB)
    (hg.bdd_mul he.aestronglyMeasurable hB), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (((ha n).sub hg).abs.const_mul M) ?_
  filter_upwards [hb] with y hy
  rw [← mul_sub,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)

#print axioms averaged_pair

end NonLocalLib.Kernel.BondPassage
