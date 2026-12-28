module

public import NonLocalLib.Application.G8VoidsOverlap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The random fraction at distance at least r from all n observations
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Voids
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open ProbabilityTheory
variable {X E : Type*} [MeasurableSpace X] [MeasurableSpace E] [MetricSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {P : Measure X} {μ : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {Z : ℕ → X → E} {r R A : ℝ} {n : ℕ} {x y : E}

def emptyBall (Z : ℕ → X → E) (n : ℕ) (r : ℝ) (ω : X) (x : E) : ℝ :=
  (voidAt Z n (ball x r)).indicator (fun _ => 1) ω

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem Sample.balls (h : Sample P μ Z) (n : ℕ) (r : ℝ) : UnitKernel (emptyBall Z n r) := by
  constructor
  · let A := {z : X × E | z.1 ∈ voidAt Z n (ball z.2 r)}
    have he : A = ⋂ i ∈ Finset.range n, {z | r ≤ dist (Z i z.1) z.2} := by
      ext z
      simp [A,void_iff]
    have hm : MeasurableSet A := by
      rw [he]
      exact MeasurableSet.biInter (Set.to_countable _) fun i _ =>
        measurableSet_le measurable_const (((h.laws i).measurable.comp measurable_fst).dist
          measurable_snd)
    exact measurable_const.indicator hm
  intro ω x
  by_cases he : ω ∈ voidAt Z n (ball x r) <;> simp [emptyBall,he]

omit [IsProbabilityMeasure P] [SecondCountableTopology E] in
theorem Sample.fixed (h : Sample P μ Z) (n : ℕ) (r : ℝ) (x : E) :
    flipMean P (emptyBall Z n r) x = (1-μ.real (ball x r))^n := by
  rw [← h.probability n measurableSet_ball]
  exact integral_indicator_one (h.event n measurableSet_ball)

omit [IsProbabilityMeasure P] [SecondCountableTopology E] in
theorem Sample.disjoint (h : Sample P μ Z) (n : ℕ) (r : ℝ) (x : E)
    (y : E) (hy : y ∉ ball x (2*r)) :
    joint P (emptyBall Z n r) x y ≤
      flipMean P (emptyBall Z n r) x * flipMean P (emptyBall Z n r) y := by
  have hd : Disjoint (ball x r) (ball y r) := by
    apply ball_disjoint_ball
    rw [← two_mul,dist_comm]
    exact le_of_not_gt hy
  rw [h.fixed,h.fixed,← h.probability n measurableSet_ball,
    ← h.probability n (B := ball y r) measurableSet_ball]
  apply le_trans _ (h.negative n measurableSet_ball measurableSet_ball hd)
  rw [← integral_indicator_one ((h.event n measurableSet_ball).inter
    (h.event n measurableSet_ball))]
  refine le_of_eq (integral_congr_ae (Eventually.of_forall fun ω => ?_))
  by_cases hx : ω ∈ voidAt Z n (ball x r) <;> by_cases hy' : ω ∈ voidAt Z n (ball y r)
    <;> simp [emptyBall,hx,hy']

end NonLocalLib.Application.G8.Voids
