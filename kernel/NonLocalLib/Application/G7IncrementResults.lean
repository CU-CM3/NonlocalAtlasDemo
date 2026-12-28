module

public import NonLocalLib.Application.G7IncrementCritical
public import NonLocalLib.Application.G7IncrementBall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G7 · The expectation step and a stationary-center rate for (66)

Calder, arXiv:1711.10144v4 (2018), pp. 6, 31–33.
SHA256 7b7291d5d8d0f367349f2923b39c8510ecd968b0d32ef10c998a4d5029f5ea62.

We keep exactly one kernel factor from (13) and the sign of (66).
We study the sampled contribution at a fixed center. Fixed labels
would contribute a separate deterministic sum. It vanishes beyond
the support radius. Only stationary centers have the displayed order
bound here. Neither the coefficient in (67) nor (68) is certified.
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

omit [MeasurableSpace E] [BorelSpace E] in
theorem outside {ι : Type*} [Fintype ι] (L : ι → E)
    (hs : ∀ t ≥ 2, Φ t = 0) (hh : 0 < h)
    (hd : ∀ i, 2*h ≤ dist x (L i)) (f : E → ℝ) (p : ℝ) :
    ∑ i, term Φ f p h x (L i) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [term,hs _ ((le_div_iff₀ hh).mpr (hd i)),zero_mul,zero_mul]

omit [IsProbabilityMeasure P] in
-- claim: G7-t8@1
/-- Exact expectation for every continuous test on a compact metric
space, and the higher-order bound at a stationary center. The measure
bound is only needed on the kernel ball. -/
theorem sampled_operator [CompactSpace E] (hz : ∀ i, MeasurePreserving (Z i) P μ)
    (ht : Continuous Φ) (hf : Continuous f) (hp : 3 ≤ p)
    (hs : ∀ t ≥ 2, Φ t = 0) (hh : 0 < h) (hh' : h ≤ 1)
    (x : E) (n : ℕ) :
    (∫ ω, operator (fun i => Z i ω) n Φ f p h x ∂P) =
      n * ∫ y, term Φ f p h x y ∂μ ∧
    ∀ (A B C : ℝ) (d : ℕ), 0 ≤ A → (∀ t ∈ Icc (0:ℝ) 2, |Φ t| ≤ A) →
      μ.real (ball x (2*h)) ≤ B*h^d → Stationary f x (2*h) C →
      |∫ ω, operator (fun i => Z i ω) n Φ f p h x ∂P| ≤
        n * (B*A*(4*C)^(p-1) * h^((d:ℝ)+p+1)) := by
  have hi := compact_integrable (μ := μ) ht hf hp h x
  have he := expectation hz hi n
  refine ⟨he,?_⟩
  intro A B C d ha hA hb hcrit
  rw [he,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
  exact mul_le_mul_of_nonneg_left
    (supported_bound hi hp hh hh' hcrit.nonneg ha hs hA (oscillation hcrit) hb)
    (Nat.cast_nonneg _)

#print axioms sampled_operator

end NonLocalLib.Application.G7.Increment
