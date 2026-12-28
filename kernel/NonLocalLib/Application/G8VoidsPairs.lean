module

public import NonLocalLib.Application.G8VoidsMeans
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Calculating the second moment of an uncovered mass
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

theorem prod_unit {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) : a*b ∈ Icc 0 1 :=
  ⟨mul_nonneg ha.1 hb.1,(mul_le_mul_of_nonneg_left hb.2 ha.1).trans (by rw [mul_one]; exact ha.2)⟩

theorem UnitKernel.factor (h : UnitKernel F) {g : X → ℝ}
    (hg : Measurable g) (hb : ∀ x, g x ∈ Icc 0 1) :
    UnitKernel (fun x y => g x * F x y) :=
  ⟨(hg.comp measurable_fst).mul h.meas, fun x y => prod_unit (hb x) (h.bounds x y)⟩

theorem UnitKernel.second (h : UnitKernel F) :
    (∫ ω, (average μ F ω)^2 ∂P) =
      ∫ x, ∫ y, ∫ ω, F ω x * F ω y ∂P ∂μ ∂μ := by
  have hμ (ω : X) : average μ F ω ∈ Icc 0 1 := bounded_avg (h.bounds ω)
  have hs := (h.factor (h.mean μ) hμ).swap P μ
  have he (ω : X) :
      average μ (fun w y => average μ F w * F w y) ω = (average μ F ω)^2 := by
    simp only [average,integral_const_mul,sq]
  simp_rw [he] at hs
  apply hs.trans
  apply integral_congr_ae
  filter_upwards with x
  have ht := (h.factor (h.left x) (fun ω => h.bounds ω x)).swap P μ
  refine Eq.trans ?_ ht
  apply integral_congr_ae
  filter_upwards with ω
  simp only [average,integral_const_mul,mul_comm]

theorem UnitKernel.expected (h : UnitKernel F) :
    (∫ ω, average μ F ω ∂P)^2 =
      ∫ x, ∫ y, flipMean P F x * flipMean P F y ∂μ ∂μ := by
  rw [h.swap P μ]
  simp_rw [integral_const_mul,integral_mul_const,sq]

end NonLocalLib.Application.G8.Voids
