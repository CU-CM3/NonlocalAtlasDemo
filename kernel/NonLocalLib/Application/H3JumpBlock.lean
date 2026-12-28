module

public import NonLocalLib.Application.H3FifthMaximal
public import NonLocalLib.Application.H3FifthDirectLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# H3 · Excursion events for arbitrary blocks

Work in jump indices. A block may start after any fixed number of
jumps. All probability estimates are uniform in the starting index.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Jump

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Application.H3Fifth
open ProbabilityTheory Spatial LimitWalk Stopping

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Y : ℕ → Ω → E} {B : ℝ → E ≃L[ℝ] E}
    {A : W → ℝ → E} {a δ ε η r T : ℝ} {k m n : ℕ} {F : E ≃L[ℝ] E}

structure Sample (P : Measure Ω) (Y : ℕ → Ω → E) : Prop where
  meas : ∀ i, Measurable (Y i)
  indep : iIndepFun Y P
  same : ∀ i, IdentDistrib (Y i) (Y 0) P P

def shift (Y : ℕ → Ω → E) (k j : ℕ) := Y (k+j)

def far (Y : ℕ → Ω → E) (F : E ≃L[ℝ] E) (a : ℝ) (k : ℕ) :=
  {ω | a < ‖F (walk Y k ω)‖}

def escape (Y : ℕ → Ω → E) (F : E ≃L[ℝ] E) (a : ℝ) (m : ℕ) :=
  {ω | ∃ k ≤ m, a < ‖F (walk Y k ω)‖}

omit [MeasurableSpace Ω] in
theorem far_past (Y : ℕ → Ω → E) (F : E ≃L[ℝ] E) (a : ℝ) (k : ℕ) :
    Past Y k (far Y F a k) := by
  simpa only [test,Set.mem_ofPred_eq,not_le.mpr (Nat.lt_succ_self k),false_or,far] using
    test_past Y F.continuous.measurable a (k+1) k

omit [MeasurableSpace Ω] in
theorem escape_past (Y : ℕ → Ω → E) (F : E ≃L[ℝ] E) (a : ℝ) (m : ℕ) :
    Past Y m (escape Y F a m) := by
  let D (k : ℕ) := {ω | k ≤ m ∧ a < ‖F (walk Y k ω)‖}
  have hd (k) : Past Y m (D k) := by
    by_cases hk : k ≤ m
    · simpa only [D,hk,true_and,far] using (far_past Y F a k).later hk
    exact ⟨∅,MeasurableSet.empty,by ext; simp [D,hk]⟩
  convert Past.union hd using 1
  ext
  simp [D,escape]

namespace Sample
variable (p : Sample P Y)
include p

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [IsProbabilityMeasure P]
    [SecondCountableTopology E] [BorelSpace E] in
theorem shifted (k : ℕ) : Sample P (shift Y k) := by
  have e : Function.Injective (fun i : ℕ => k+i) := fun _ _ e => Nat.add_left_cancel e
  have h := p.indep.precomp e
  exact ⟨fun i => p.meas (k+i),h,fun i => (p.same (k+i)).trans (p.same (k+0)).symm⟩

theorem far_shift (k m : ℕ) (F : E ≃L[ℝ] E) (a : ℝ) :
    P.real (far (shift Y k) F a m) = P.real (far Y F a m) :=
  congrArg ENNReal.toReal ((independent_block p.meas p.indep p.same k m).measure_mem_eq
    (s := {x : E | a < ‖F x‖}) (measurableSet_lt measurable_const F.continuous.measurable.norm))

theorem max_real (hη : 0 ≤ η) (h : ∀ k ≤ m, P.real (far Y F a k) ≤ η) :
    P.real (escape Y F (2*a) m) ≤ 2*η := by
  have h' := maximal p.meas p.indep p.same F (m := m) (C := a)
    (η := ENNReal.ofReal η) (fun k hk =>
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hη).mpr (h k hk))
  rw [measureReal_def]
  refine (ENNReal.toReal_mono (by finiteness) h').trans ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_ofReal hη,two_mul]

#print axioms max_real
end Sample

end NonLocalLib.Application.H3.Jump
