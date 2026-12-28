module

public import NonLocalLib.Application.G8VoidsResults
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact expectation using one kernel factor and the center-minus-neighbor convention
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G7.Increment
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {X E : Type*} [MeasurableSpace X] [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} {P : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    {Z : ℕ → X → E} {Φ : ℝ → ℝ} {f : E → ℝ} {p h A B C : ℝ}
    {x y : E} {n d : ℕ}

def term (Φ : ℝ → ℝ) (f : E → ℝ) (p h : ℝ) (x y : E) :=
  Φ (dist x y / h) * |f x - f y|^(p-2) * (f x - f y)

def operator (z : ℕ → E) (n : ℕ) (Φ : ℝ → ℝ) (f : E → ℝ) (p h : ℝ) (x : E) :=
  ∑ j ∈ Finset.range n, term Φ f p h x (z j)

omit [MeasurableSpace E] [BorelSpace E] in
theorem continuous_term (ht : Continuous Φ) (hf : Continuous f) (hp : 3 ≤ p)
    (h : ℝ) (x : E) : Continuous (term Φ f p h x) := by
  unfold term
  exact ((ht.comp ((continuous_const.dist continuous_id).div_const _)).mul
    ((continuous_const.sub hf).abs.rpow_const (fun _ => Or.inr (by linarith)))).mul
      (continuous_const.sub hf)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [BorelSpace E] in
theorem expectation (hz : ∀ i, MeasurePreserving (Z i) P μ)
    (hi : Integrable (term Φ f p h x) μ) (n : ℕ) :
    (∫ ω, operator (fun i => Z i ω) n Φ f p h x ∂P) =
      n * ∫ y, term Φ f p h x y ∂μ := by
  have he (j : ℕ) : (∫ ω, term Φ f p h x (Z j ω) ∂P) =
      ∫ y, term Φ f p h x y ∂μ := by
    rw [← integral_map (hz j).measurable.aemeasurable
      (by rw [(hz j).map_eq]; exact hi.aestronglyMeasurable : AEStronglyMeasurable
        (term Φ f p h x) (P.map (Z j))), (hz j).map_eq]
  unfold operator
  have hh (j : ℕ) (_ : j ∈ Finset.range n) :
      Integrable (fun ω => term Φ f p h x (Z j ω)) P :=
    (hz j).integrable_comp_of_integrable hi
  rw [integral_finsetSum _ hh]
  simp_rw [he]
  simp

end NonLocalLib.Application.G7.Increment
