module

public import NonLocalLib.Application.G8VoidsPairs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Only overlapping neighborhoods can increase the second moment
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Voids
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    {P : Measure X} {μ : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {F : X → E → ℝ} {A : ℝ}

def joint (P : Measure X) (F : X → E → ℝ) (x y : E) :=
  ∫ ω, F ω x * F ω y ∂P

theorem UnitKernel.point (h : UnitKernel F) (P : Measure X) [IsProbabilityMeasure P] (x : E) :
    flipMean P F x ∈ Icc 0 1 := bounded_avg (fun ω => h.bounds ω x)

theorem UnitKernel.pair (h : UnitKernel F) (P : Measure X) [IsProbabilityMeasure P] (x y : E) :
    joint P F x y ∈ Icc 0 1 :=
  bounded_avg (fun ω => prod_unit (h.bounds ω x) (h.bounds ω y))

theorem UnitKernel.row (h : UnitKernel F) (x : E) {B : Set E}
    (hb : MeasurableSet B) (ha : μ.real B ≤ A)
    (hfar : ∀ y ∉ B, joint P F x y ≤ flipMean P F x * flipMean P F y) :
    (∫ y, joint P F x y ∂μ) ≤ (∫ y, flipMean P F x * flipMean P F y ∂μ) + A := by
  let p := flipMean P F
  have hi : Integrable (fun y => p x * p y) μ :=
    bounded_int (measurable_const.mul (h.other P))
      (fun y => prod_unit (h.point P x) (h.point P y))
  have hj := (integrable_const (μ := μ) (1:ℝ)).indicator hb
  apply le_trans _ (add_le_add le_rfl ha)
  rw [← integral_indicator_one hb]
  refine le_trans ?_ (integral_add hi hj).le
  refine integral_mono_of_nonneg (Eventually.of_forall fun y => (h.pair P x y).1)
    (hi.add hj) (Eventually.of_forall fun y => ?_)
  change joint P F x y ≤ p x * p y + B.indicator (fun _ => (1:ℝ)) y
  by_cases hy : y ∈ B
  · rw [indicator_of_mem hy]
    exact (h.pair P x y).2.trans (le_add_of_nonneg_left
      (prod_unit (h.point P x) (h.point P y)).1)
  rw [indicator_of_notMem hy,add_zero]
  exact hfar y hy

theorem UnitKernel.control (h : UnitKernel F)
    (hsep : ∀ x, ∃ B : Set E, MeasurableSet B ∧ μ.real B ≤ A ∧
      ∀ y ∉ B, joint P F x y ≤ flipMean P F x * flipMean P F y) :
    (∫ ω, (average μ F ω)^2 ∂P) ≤ (∫ ω, average μ F ω ∂P)^2 + A := by
  rw [h.second,h.expected]
  let L := fun x => ∫ y, flipMean P F x * flipMean P F y ∂μ
  have hi : Integrable L μ := by
    simp only [L,integral_const_mul]
    exact (bounded_int (h.other P) (h.point P)).mul_const _
  have he := integral_add hi (integrable_const (μ := μ) A)
  simp only [integral_const,probReal_univ,one_smul] at he
  refine le_trans ?_ he.le
  apply integral_mono_of_nonneg _ (hi.add (integrable_const _))
  · filter_upwards with x
    obtain ⟨B,hb,ha,hfar⟩ := hsep x
    exact h.row x hb ha hfar
  filter_upwards with x
  exact integral_nonneg fun y => (h.pair P x y).1

end NonLocalLib.Application.G8.Voids
