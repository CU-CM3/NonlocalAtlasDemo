module

public import NonLocalLib.Application.H3FifthPastEvents

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Stopping before a cut strictly below the next grid point
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
namespace Stopping
open Spatial LimitWalk
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ → E ≃L[ℝ] E} {K : ℝ → E →L[ℝ] E} {n m L : ℕ} {C d a : ℝ}
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Y : ℕ → Ω → E} {A : W → ℝ → E} {V : W → E}
variable {η : ℝ≥0∞} {u : ℕ → ℝ}
variable {τ : Ω → ℕ} {k j : ℕ} {S : Set Ω}
variable {T : Set Ω} {σ : Ω → ℝ} {h : ℝ}

omit [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup E]
    [MeasurableSpace Ω] in
theorem Time.before (ht : Time Y r σ) (hr : 0 < r) (hs : s ≤ ((k:ℝ)+1)/r) :
    Past Y k {ω | σ ω < s} := by
  let a (j : ℕ) := s - 1/((j:ℝ)+1)
  have ha (j : ℕ) : a j < s := sub_lt_self _ (by positivity)
  have he : {ω | σ ω < s} = ⋃ j, {ω | σ ω ≤ a j} := by
    ext ω
    rw [mem_iUnion]
    constructor
    · intro hω
      change σ ω < s at hω
      obtain ⟨j,hj⟩ := exists_nat_one_div_lt (sub_pos.mpr hω)
      exact ⟨j,show σ ω ≤ s-1/((j:ℝ)+1) from by linarith⟩
    rintro ⟨j,hj⟩
    exact lt_of_le_of_lt hj (ha j)
  rw [he]
  apply Past.union
  intro j
  by_cases h : 0 ≤ a j
  · apply (ht.measurable _ h).later
    apply Nat.le_of_lt_succ
    rw [Nat.floor_lt (mul_nonneg hr.le h),Nat.cast_succ]
    exact (lt_div_iff₀' hr).mp ((ha j).trans_le hs)
  refine ⟨∅,MeasurableSet.empty,?_⟩
  ext ω
  simp only [preimage_empty,notMem_empty,mem_ofPred_eq,false_iff]
  exact not_le.mpr ((lt_of_not_ge h).trans_le (ht.nonnegative ω))

omit [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup E]
    [MeasurableSpace Ω] in
theorem Time.fiber (ht : Time Y r σ) (hr : 0 < r) (k : ℕ) :
    Past Y k {ω | ⌊r*σ ω⌋₊ = k} := by
  have h₁ := ht.before hr (k := k) le_rfl
  have h₂ := ht.before hr (k := k) (div_le_div_of_nonneg_right
    (show (k:ℝ) ≤ k+1 by linarith) hr.le)
  convert h₁.inter h₂.compl using 1
  ext ω
  change ⌊r*σ ω⌋₊ = k ↔ σ ω < ((k:ℝ)+1)/r ∧ ¬ σ ω < (k:ℝ)/r
  rw [lt_div_iff₀' hr,lt_div_iff₀' hr,not_lt,and_comm]
  exact Nat.floor_eq_iff (mul_nonneg hr.le (ht.nonnegative ω))

#print axioms Time.fiber

end Stopping

end NonLocalLib.Application.H3Fifth
