module

public import NonLocalLib.Application.G8BarrierSwap
public import NonLocalLib.Application.G8BarrierUpper
public import NonLocalLib.Application.G8VoidsLabels
public import NonLocalLib.Application.G8BarrierOverlap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous control of all sample degrees without conditioning on a fixed graph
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

def sparse (z : ℕ → E) (n d : ℕ) (r A : ℝ) : Prop :=
  ∀ i < n, count z n (z i) (2*r) ≤ (n:ℝ≥0∞) * (ENNReal.ofReal (1 + level A d) *
    ENNReal.ofReal r ^ d)

omit [MeasurableSpace E] [SecondCountableTopology E] [BorelSpace E] in
theorem as_count (z : ℕ → E) (n : ℕ) (x : E) (r : ℝ) :
    count z n x r = ENNReal.ofReal (hits z n (closedBall x r)) := by
  simpa [count] using (constant_sum z n (closedBall x r) 1).symm

omit [MeasurableSpace E] [SecondCountableTopology E] [BorelSpace E] in
theorem sparse_of_small {z : ℕ → E} (ha : 0 < A) (hr : 0 < r)
    (hn : 1 ≤ n*r^d)
    (hh : ∀ i < n, hits z n (closedBall (z i) (2*r)) < 1 + level A d*n*r^d) :
    sparse z n d r A := by
  intro i hi
  have he : hits z n (closedBall (z i) (2*r)) ≤ n * ((1 + level A d) * r^d) := by
    linarith only [hh i hi,hn]
  have hl : 0 < 1 + level A d := by unfold level; positivity
  rw [as_count]
  simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg (α := ℝ) n),ENNReal.ofReal_mul hl.le,
    ENNReal.ofReal_natCast,ENNReal.ofReal_pow hr.le] using ENNReal.ofReal_le_ofReal he

theorem sparse_exception (h : Sample P μ Z) (ha : Growth μ d A) (hp : 0 < A)
    (hr : 0 < r) (hn : 1 ≤ n*r^d) :
    P.real {ω | ¬ sparse (fun i => Z i ω) n d r A} ≤ n * exp (-(n*r^d)) := by
  let bad := fun i => {ω | 1 + level A d*n*r^d ≤
    hits (fun j => Z j ω) n (closedBall (Z i ω) (2*r))}
  apply le_trans _ ((measureReal_biUnion_finset_le (μ := P) (Finset.range n) bad).trans _)
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    by_contra hc
    apply hω
    apply sparse_of_small hp hr hn
    intro i hi
    exact lt_of_not_ge (fun hge => hc (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hi,hge⟩))
  apply le_trans (b := ∑ _i ∈ Finset.range n, exp (-(n*r^d)))
  · apply Finset.sum_le_sum
    intro i hi
    exact any_center h (Finset.mem_range.mp hi) _ _ (exp_pos _).le
      (fun _ hy x => upper_tail hy ha hr n x)
  simp

end NonLocalLib.Application.G8.Barrier
