module
public import NonLocalLib.Kernel.MovingTests
public import NonLocalLib.Kernel.ObservedError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A moving-scale observation for every integrable test
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Observation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [FiniteDimensional ℝ F]
variable {U : Set E} {u : ℕ → E → F} {w G : E → F} {t : ℕ → ℝ} {r M : ℝ}

/-- The scale may depend on the member of the sequence. This permits
integer multiples of a shrinking horizon tending to a positive radius.
The same weak subsequence serves all centres, scales and integrable tests. -/
theorem Tested.integrable_test [IsFiniteMeasure (volume.restrict U)] (hU : MeasurableSet U)
    (hz : ∀ n y, y ∉ U → u n y = 0)
    (hu : ∀ n, Measurable (u n)) (hM : 0 ≤ M) (hb : ∀ n, ∀ᵐ y, ‖u n y‖ ≤ M)
    (hw : Tested U u) (x : E) (ht : ∀ n, 0 < t n) (hr : 0 < r)
    (hv : Tendsto t atTop (𝓝 r))
    (hg : Integrable G) :
    CauchySeq (fun n => observed x (t n) G (u n)) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have h : 0 < ε/4/(M+1) := by positivity
  obtain ⟨A,hA,he,hc,ha⟩ := hg.exists_hasCompactSupport_integral_sub_le h
  obtain ⟨z,hz'⟩ := hw.moving hU hz hu hM hb x ht hr hv hc hA
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hz'.cauchySeq (ε/4) (by positivity)
  have he' (n) : dist (observed x (t n) G (u n)) (observed x (t n) A (u n)) ≤ ε/4 := by
    refine (observed_error (hu n) (hb n) hg ha x (ht n)).trans
      ((mul_le_mul_of_nonneg_left he hM).trans ?_)
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) h.le).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  refine ⟨N,fun m hm n hn => ?_⟩
  have H := dist_triangle4 (observed x (t m) G (u m)) (observed x (t m) A (u m))
    (observed x (t n) A (u n)) (observed x (t n) G (u n))
  rw [dist_comm (observed x (t n) A (u n))] at H
  linarith [he' m,he' n,hN m hm n hn]

#print axioms Tested.integrable_test

end NonLocalLib.Kernel.Observation
