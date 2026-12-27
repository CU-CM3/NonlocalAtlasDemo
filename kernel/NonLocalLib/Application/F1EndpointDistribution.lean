module

public import NonLocalLib.Application.F1EndpointOrders
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper-level measures and both one-sided limits
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F1.Endpoint
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {d : ℕ} {p s q θ r a b c x y z t : ℝ} {k n : ℕ}
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} {b₀ : ℝ}

def tail (μ : Measure X) (f : X → ℝ) (a : ℝ) := μ.real {x | a < f x}

theorem tail_anti (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ) :
    Antitone (tail μ f) :=
  fun _ _ h => measureReal_mono (fun _ u => lt_of_le_of_lt h u)

theorem tail_limit (μ : Measure X) [IsProbabilityMeasure μ] (hf : Measurable f)
    {l : Filter ℝ} [l.IsCountablyGenerated] {U : Set X} (hU : MeasurableSet U)
    (h : ∀ x, ∀ᶠ b in l, b < f x ↔ x ∈ U) :
    Tendsto (tail μ f) l (𝓝 (μ.real U)) := by
  let I (A : Set X) := A.indicator (fun _ => (1:ℝ))
  have hi (A : Set X) (ha : MeasurableSet A) : Integrable (I A) μ :=
    (integrable_const _).indicator ha
  have he (A : Set X) (ha : MeasurableSet A) : (∫ x, I A x ∂μ) = μ.real A := by
    unfold I
    rw [integral_indicator ha,setIntegral_const,smul_eq_mul,mul_one]
  have ht (a : ℝ) : MeasurableSet {x | a < f x} := measurableSet_lt measurable_const hf
  have e : tail μ f = fun a => ∫ x, I {x | a < f x} x ∂μ := funext fun a => (he _ (ht a)).symm
  rw [e,← he U hU]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    (.of_forall fun a => (hi _ (ht a)).aestronglyMeasurable) _ (integrable_const _)
  · apply Eventually.of_forall
    intro x
    apply EventuallyEq.tendsto
    filter_upwards [h x] with a ha
    simp only [I,Set.indicator,mem_ofPred_eq,ha]
  · exact .of_forall fun a => .of_forall (fun x => by
      simp only [I,Set.indicator];split <;> norm_num)

theorem tail_right (μ : Measure X) [IsProbabilityMeasure μ] (hf : Measurable f) (a : ℝ) :
    Tendsto (tail μ f) (𝓝[>] a) (𝓝 (tail μ f a)) := by
  apply tail_limit μ hf (measurableSet_lt measurable_const hf)
  intro x
  by_cases h : a < f x
  · filter_upwards [(gt_mem_nhds h).filter_mono nhdsWithin_le_nhds] with b hb
    exact iff_of_true hb h
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact iff_of_false (fun e => h (lt_trans hb e)) h

theorem tail_left (μ : Measure X) [IsProbabilityMeasure μ] (hf : Measurable f) (a : ℝ) :
    Tendsto (tail μ f) (𝓝[<] a) (𝓝 (μ.real {x | a ≤ f x})) := by
  apply tail_limit μ hf (measurableSet_le measurable_const hf)
  intro x
  by_cases h : a ≤ f x
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact iff_of_true (lt_of_lt_of_le hb h) h
  filter_upwards [(lt_mem_nhds (lt_of_not_ge h)).filter_mono nhdsWithin_le_nhds] with b hb
  exact iff_of_false (not_lt.mpr (le_of_lt hb)) h

end NonLocalLib.Application.F1.Endpoint
