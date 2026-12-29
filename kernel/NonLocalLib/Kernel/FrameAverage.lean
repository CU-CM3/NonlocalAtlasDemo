module
public import NonLocalLib.Kernel.SamplingMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rank-one observations of vector-valued fields
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Observation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [FiniteDimensional ℝ F]
variable {U : Set E} {u : ℕ → E → F} {w G : E → F} {t : ℕ → ℝ} {r M : ℝ}
variable {μ : Measure E} [IsFiniteMeasure μ] {A : E → F} {x : E}

theorem unit_project {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (y z : F) (hz : ‖z‖ ≤ 1) : ‖⟪y,z⟫ • z‖ ≤ ‖y‖ := by
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans
    ((norm_inner_le_norm y z).trans (mul_le_of_le_one_right (norm_nonneg _) hz))

/-- A measured family of rank-one observations. -/
structure Frame (μ : Measure E) (A : E → F) : Prop where
  ac : μ ≪ volume
  measurable : Measurable A
  unit : ∀ᵐ ξ ∂μ, ‖A ξ‖ ≤ 1

def average (μ : Measure E) (A : E → F) (s : ℝ) (w : E → F) (x : E) :=
  ∫ ξ, ⟪w (x + s • ξ), A ξ⟫ • A ξ ∂μ

def readAt (μ : Measure E) (A : E → F) (y : F) :=
  ∫ ξ, ⟪y, A ξ⟫ • A ξ ∂μ

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem Frame.read_integrable (h : Frame μ A) (y : F) :
    Integrable (fun ξ => ⟪y,A ξ⟫ • A ξ) μ := by
  have hm : Measurable (fun ξ => ⟪y,A ξ⟫) :=
    continuous_inner.measurable.comp (measurable_const.prodMk h.measurable)
  exact (integrable_const _).mono' (hm.smul h.measurable).aestronglyMeasurable
    (h.unit.mono fun ξ hξ => unit_project y (A ξ) hξ)

omit [InnerProductSpace ℝ F] [BorelSpace F] [FiniteDimensional ℝ F] [IsFiniteMeasure μ] in
theorem Frame.moved (h : Frame μ A) (hb : ∀ᵐ y, ‖w y‖ ≤ M)
    (x : E) (hr : 0 < r) : ∀ᵐ ξ ∂μ, ‖w (x + r • ξ)‖ ≤ M :=
  h.ac.ae_le (ae_moved hb x hr)

theorem Frame.average_int (h : Frame μ A) (hw : Measurable w)
    (hb : ∀ᵐ y, ‖w y‖ ≤ M) (x : E) (hr : 0 < r) :
    Integrable (fun ξ => ⟪w (x + r • ξ), A ξ⟫ • A ξ) μ := by
  have hm : Measurable (fun ξ => ⟪w (x+r • ξ),A ξ⟫) :=
    continuous_inner.measurable.comp
      ((hw.comp (show Measurable (fun ξ => x+r • ξ) by fun_prop)).prodMk h.measurable)
  refine (integrable_const M).mono' (hm.smul h.measurable).aestronglyMeasurable ?_
  filter_upwards [h.unit,h.moved hb x hr] with ξ hξ he
  exact (unit_project _ _ hξ).trans he

#print axioms unit_project
#print axioms Frame.read_integrable
#print axioms Frame.moved
#print axioms Frame.average_int

end NonLocalLib.Kernel.Observation
