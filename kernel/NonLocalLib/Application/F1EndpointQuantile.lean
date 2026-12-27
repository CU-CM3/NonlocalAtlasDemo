module

public import NonLocalLib.Application.F1EndpointDistribution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Levels with controlled strict and weak upper sets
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

def safe (μ : Measure X) (f : X → ℝ) (r : ℝ) := {b | tail μ f b ≤ r}

def quantile (μ : Measure X) (f : X → ℝ) (r : ℝ) := sInf (safe μ f r)

theorem safe_some (μ : Measure X) [IsProbabilityMeasure μ] (hf : Measurable f) (hr : 0 < r) :
    (safe μ f r).Nonempty := by
  have h : Tendsto (tail μ f) atTop (𝓝 (μ.real ∅)) := by
    apply tail_limit μ hf MeasurableSet.empty
    intro x
    filter_upwards [eventually_ge_atTop (f x)] with b hb
    exact iff_of_false (not_lt.mpr hb) (notMem_empty _)
  rw [measureReal_empty] at h
  obtain ⟨b,hb⟩ := (h.eventually (gt_mem_nhds hr)).exists
  exact ⟨b,hb.le⟩

theorem safe_bdd (μ : Measure X) [IsProbabilityMeasure μ] (hf : Measurable f) (hr : r < 1) :
    BddBelow (safe μ f r) := by
  have h : Tendsto (tail μ f) atBot (𝓝 (μ.real univ)) := by
    apply tail_limit μ hf MeasurableSet.univ
    intro x
    filter_upwards [eventually_lt_atBot (f x)] with b hb
    exact iff_of_true hb (mem_univ _)
  rw [probReal_univ] at h
  obtain ⟨b,hb⟩ := eventually_atBot.mp (h.eventually (lt_mem_nhds hr))
  refine ⟨b,fun a ha => le_of_not_gt fun t => ?_⟩
  exact (not_le.mpr (hb a t.le)) ha

theorem quantile_laws (μ : Measure X) [IsProbabilityMeasure μ] (hf : Measurable f)
    (hr : r ∈ Ioo (0:ℝ) 1) :
    tail μ f (quantile μ f r) ≤ r ∧ r ≤ μ.real {x | quantile μ f r ≤ f x} := by
  constructor
  · apply le_of_tendsto (tail_right μ hf _)
    filter_upwards [self_mem_nhdsWithin] with a ha
    obtain ⟨b,hb,u⟩ := exists_lt_of_csInf_lt (safe_some μ hf hr.1) ha
    exact (tail_anti μ f u.le).trans hb
  · apply ge_of_tendsto (tail_left μ hf _)
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact le_of_not_gt fun e => (not_le.mpr ha) (csInf_le (safe_bdd μ hf hr.2) e.le)

theorem quantile_mono (μ : Measure X) [IsProbabilityMeasure μ] (hf : Measurable f)
    (ha : 0 < a) (hb : b < 1) (e : a ≤ b) : quantile μ f b ≤ quantile μ f a :=
  csInf_le_csInf (safe_bdd μ hf hb) (safe_some μ hf ha)
    (fun x (hx : tail μ f x ≤ a) => hx.trans e)

end NonLocalLib.Application.F1.Endpoint
