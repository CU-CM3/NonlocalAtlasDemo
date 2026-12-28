module

public import NonLocalLib.Kernel.IncrementLimits
public import NonLocalLib.Application.H3FifthHistories
public import NonLocalLib.Application.H3FifthOrdinary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Independent observations across a time cut

A vector of partial sums at arbitrary earlier times is a measurable function of the past, even if observations coincide.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Clock

open MeasureTheory Set Filter Topology
open scoped ENNReal
open ProbabilityTheory Real
open NonLocalLib.Kernel IndependentLimits NonLocalLib.Application.H3Fifth
open Spatial Renewal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [NormedSpace ℝ E] {I : Type*}
    {Y : ℕ → Ω → E} {s t : ℝ}

theorem count_mono (r : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) : ⌊r*s⌋₊ ≤ ⌊r*t⌋₊ := by
  rcases le_total 0 r with h | h
  · exact Nat.floor_mono (mul_le_mul_of_nonneg_left hst h)
  rw [Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h hs)]
  exact Nat.zero_le _

def run (r : ℝ) (L : E →L[ℝ] E) (Y : ℕ → Ω → E) (ω : Ω) (t : ℝ) :=
  L (walk Y ⌊r*t⌋₊ ω)

omit [IsProbabilityMeasure P] in
theorem separated (hm : ∀ j, Measurable (Y j)) (hi : iIndepFun Y P)
    (r : ℝ) (L : E →L[ℝ] E) : Separated I P (run r L Y) := by
  intro s t hs hst z hz
  let k := ⌊r*s⌋₊
  let f (x : Iio k → E) (i : I) :=
    L (∑ j ∈ Finset.range ⌊r*z i⌋₊, if h : j < k then x ⟨j,h⟩ else 0)
  have hf : Measurable f := by
    refine Measurable.of_eval fun i => L.continuous.measurable.comp ?_
    apply Finset.measurable_fun_sum
    intro j hj
    have h : j < k := (Finset.mem_range.mp hj).trans_le (count_mono r (hz i).1 (hz i).2)
    simp only [h,↓reduceDIte]
    exact measurable_pi_apply _
  have hx : (fun ω i => run r L Y ω (z i)) = f ∘ Stopping.history Y k := by
    funext ω i
    unfold f run walk
    apply congrArg L
    apply Finset.sum_congr rfl
    intro j hj
    have h : j < k := (Finset.mem_range.mp hj).trans_le (count_mono r (hz i).1 (hz i).2)
    simp only [h,↓reduceDIte,Stopping.history]
  have hy : (fun ω => run r L Y ω t - run r L Y ω s) =
      L ∘ intervalBlock Y k (⌊r*t⌋₊-k) := by
    funext ω
    rw [run,run,← map_sub,walk_diff (count_mono r hs hst.le)]
    rfl
  rw [hx,hy]
  exact (Stopping.future_independent hm hi k _).comp hf L.continuous.measurable

theorem interval (hm : ∀ j, Measurable (Y j)) (hi : iIndepFun Y P)
    (hd : ∀ j, IdentDistrib (Y j) (Y 0) P P) (r : ℝ) (L : E →L[ℝ] E)
    (hs : 0 ≤ s) (hst : s < t) :
    IdentDistrib (fun ω => run r L Y ω t - run r L Y ω s)
      (fun ω => L (walk Y (⌊r*t⌋₊-⌊r*s⌋₊) ω)) P P := by
  simp only [run,← map_sub,walk_diff (count_mono r hs hst.le)]
  exact (independent_block hm hi hd _ _).comp L.continuous.measurable

#print axioms separated
#print axioms interval

end NonLocalLib.Application.H3.Clock
