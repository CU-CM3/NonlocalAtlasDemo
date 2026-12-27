module

public import NonLocalLib.Application.F1EndpointRecover
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The bound on one side of a median for arbitrary finite-energy functions
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F1.Endpoint
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {d : ℕ} {p s q θ r a b c x y z t : ℝ} {k n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {X Y : E}
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
open Module
namespace Region
variable {D : Region E}
variable {u : ℕ → ℝ}
open Finset

theorem charged (g : Orders (finrank ℝ E) s p) (e : D.FiniteEnergy s p f)
    (h : Levels D.μ f u) (n : ℕ) :
    ∑ k ∈ range n, cost (increment u) (ratio (finrank ℝ E) s p) p k ≤
      D.constant*(1-s)*D.energy s p f := by
  refine (sum_le_sum (s := range n) (fun i _ => discharge g e h i)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (e.sum_le h.mono g.one n) (mul_pos D.constant_pos g.drop).le

def budget (D : Region E) (s p : ℝ) (f : E → ℝ) :=
  charge (ratio (finrank ℝ E) s p) p * (geometric * (D.constant*(1-s)*D.energy s p f))

theorem positive (g : Orders (finrank ℝ E) s p) (e : D.FiniteEnergy s p f)
    (h : Median D.μ f a) :
    Integrable (above (critical (finrank ℝ E) s p) a f) D.μ ∧
      (∫ x, above (critical (finrank ℝ E) s p) a f x ∂D.μ)^ratio (finrank ℝ E) s p ≤
        D.budget s p f := by
  obtain ⟨u,rfl,hu⟩ := h.levels e.measurable
  have nn := mul_nonneg (mul_pos D.constant_pos g.drop).le (D.energy_nn s p f)
  exact hu.recover e.measurable g.one g.less g.gap g.small nn (charged g e hu)

omit [BorelSpace E] [MeasurableSpace E] [FiniteDimensional ℝ E] in
theorem kernel_neg (s p : ℝ) (f : E → ℝ) :
    kernel s p (fun x => -f x) = kernel s p f := by
  funext z
  rw [kernel,kernel,raw,raw,neg_sub_neg,abs_sub_comm]

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem FiniteEnergy.neg (e : D.FiniteEnergy s p f) :
    D.FiniteEnergy s p (fun x => -f x) :=
  ⟨e.measurable.neg,by rw [kernel_neg];exact e.finite⟩

end Region

end NonLocalLib.Application.F1.Endpoint
