module

public import NonLocalLib.Application.H3JumpSchedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# H3 · A single error budget for all cells of a counting path

Sum the bounds for pairs of ordered excursions using the exact
telescoping count increments. Simultaneous renewal times require no
minimum waiting time or bound on the multiplicity of a jump.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Jump

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Application.H3Fifth
open ProbabilityTheory Spatial LimitWalk Stopping
open Skorokhod

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Y : ℕ → Ω → E} {B : ℝ → E ≃L[ℝ] E}
    {A : W → ℝ → E} {a δ ε η r T : ℝ} {k m n : ℕ} {F : E ≃L[ℝ] E}

variable {N : ℝ → ℕ} {u : ℕ → ℝ} {s t h : ℝ}

def cost (N : ℝ → ℕ) (h : ℝ) (i : ℕ) :=
  N (tick h (i+1)) - N (tick h i)

def fault (Y : ℕ → Ω → E) (F : E ≃L[ℝ] E) (N : ℝ → ℕ) (a h : ℝ) (n : ℕ) :=
  ⋃ i ∈ Finset.range n, twice (shift Y (N (tick h i))) F a (cost N h i)

omit [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem failures (hp : Schedule N) (ha : 0 < a) (hh : 0 < h) :
    {ω | ¬ Cells (track Y F N ω) (2*a) h n} ⊆ fault Y F N a h n := by
  intro ω hω
  by_contra hf
  apply hω
  intro i hi
  apply split_cell hp (tick_nn hh _) (tick_mono hh (Nat.lt_succ_self _)) ha
  exact fun e => hf (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hi,e⟩)

theorem cost_eq (hp : Schedule N) (hh : 0 < h) (r : ℝ) (i : ℕ) :
    (cost N h i:ℝ)/r = (N (tick h (i+1)):ℝ)/r - (N (tick h i):ℝ)/r := by
  rw [cost,Nat.cast_sub (hp.mono (tick_nn hh _) (tick_mono hh (Nat.lt_succ_self _)).le),sub_div]

omit [IsProbabilityMeasure P] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem Control.budget (hc : Control P Y F r a η δ) (hp : Schedule N)
    (hr : 0 < r) (hh : 0 < h) (hη : 0 ≤ η)
    (hl : ∀ i < n, (cost N h i:ℝ)/r ≤ δ) :
    P.real (fault Y F N a h n) ≤ η * ((N (tick h n):ℝ)/r) := by
  have he := measureReal_biUnion_finset_le (μ := P) (Finset.range n)
    (fun i => twice (shift Y (N (tick h i))) F a (cost N h i))
  refine he.trans ((Finset.sum_le_sum (f := fun i =>
    P.real (twice (shift Y (N (tick h i))) F a (cost N h i)))
    (g := fun i => η * ((cost N h i:ℝ)/r))
    (fun i hi => (hc _ _ (hl i (Finset.mem_range.mp hi))).2)).trans ?_)
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hη
  simp_rw [cost_eq hp hh r]
  rw [Finset.sum_range_sub (fun i => (N (tick h i):ℝ)/r)]
  exact sub_le_self _ (by positivity)

omit [IsProbabilityMeasure P] in
theorem Sample.measurable_twice (p : Sample P Y) (F : E ≃L[ℝ] E) (a : ℝ) (m : ℕ) :
    MeasurableSet (twice Y F a m) :=
  MeasurableSet.iUnion fun i => ((crossed_past Y F a m i.val).measurable p.meas).inter
    ((escape_past _ _ _ _).measurable (p.shifted i.val).meas)

#print axioms Control.budget
#print axioms failures

end NonLocalLib.Application.H3.Jump
