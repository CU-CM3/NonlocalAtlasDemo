module

public import NonLocalLib.Application.G8BarrierSections
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Neighbor counts for an independent last vertex
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Barrier
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open Voids ProbabilityTheory
variable {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    {P : Measure X} {μ : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {Z : ℕ → X → E} {n : ℕ} {S : Set E} {t b : ℝ}

variable [MetricSpace E] [BorelSpace E] [SecondCountableTopology E]
    {r A : ℝ} {d : ℕ}

def neighbors (n : ℕ) (r : ℝ) (q : E × (↥(Finset.range n) → E)) :=
  ∑ i : ↥(Finset.range n), (closedBall q.1 r).indicator (fun _ => (1:ℝ)) (q.2 i)

theorem measurable_neighbors (n : ℕ) (r : ℝ) :
    Measurable (@neighbors E _ n r) := by
  let F := E × (↥(Finset.range n) → E)
  apply Finset.measurable_fun_sum
  intro i _
  have ha : Measurable (fun p : F => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hb : MeasurableSet {p : F | dist (p.2 i) p.1 ≤ r} :=
    measurableSet_le (ha.dist measurable_fst) measurable_const
  have hh := (measurable_const : Measurable (fun _ : F => (1:ℝ))).indicator hb
  have he : (fun p : F => (closedBall p.1 r).indicator (fun _ => (1:ℝ)) (p.2 i)) =
      {p : F | dist (p.2 i) p.1 ≤ r}.indicator (fun _ => (1:ℝ)) := by
    ext p
    simp only [indicator,mem_ofPred_eq,mem_closedBall]
  rw [he]
  exact hh

omit [MeasurableSpace X] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem neighbors_eq (Z : ℕ → X → E) (n : ℕ) (ω : X) (x : E) (r : ℝ) :
    neighbors n r (x,others Z n ω) = hits (fun i => Z i ω) n (closedBall x r) := by
  unfold neighbors hits others
  rw [← Finset.sum_attach (Finset.range n)]
  rfl

omit [IsProbabilityMeasure μ] in
theorem centers (h : Sample P μ Z) (n : ℕ) (r b : ℝ) (ht : 0 ≤ t)
    (ha : ∀ x : E, P.real {ω | b ≤ hits (fun i => Z i ω) n (closedBall x r)} ≤ t) :
    P.real {ω | b ≤ hits (fun i => Z i ω) n (closedBall (Z n ω) r)} ≤ t := by
  simp_rw [← neighbors_eq] at ha ⊢
  exact by_sections (h.laws n).measurable (others_meas h n) (independent_last h n)
    (measurableSet_le measurable_const (measurable_neighbors n r)) ht ha

end NonLocalLib.Application.G8.Barrier
