module

public import NonLocalLib.Application.H3FifthFirstHit

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · The first-passage index is determined by the jumps already seen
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

omit [NormedSpace ℝ E] [MeasurableSpace Ω] in
theorem hit_stops (Y : ℕ → Ω → E) {F : E → E} (hf : Measurable F) (C : ℝ) (m : ℕ) :
    Stops Y (hit Y F C m) := by
  intro k
  let D (j : ℕ) := {ω | j < k ∧ j ∈ test Y F C m ω}
  have hd (j : ℕ) : Past Y k (D j) := by
    by_cases hj : j < k
    · simpa only [D,hj,true_and] using (test_past Y hf C m j).later hj.le
    exact ⟨∅,MeasurableSet.empty,by ext; simp [D,hj]⟩
  have hu := (test_past Y hf C m k).inter (Past.union hd).compl
  convert hu using 1
  ext ω
  change hit Y F C m ω = k ↔ k ∈ test Y F C m ω ∧ ω ∉ ⋃ j, D j
  have hm : m ∈ test Y F C m ω := Or.inl le_rfl
  have he : hit Y F C m ω ∈ test Y F C m ω := Nat.sInf_mem ⟨m,hm⟩
  constructor
  · rintro rfl
    refine ⟨he,?_⟩
    intro h
    obtain ⟨j,hj,hj'⟩ := mem_iUnion.mp h
    exact hj.not_ge (Nat.sInf_le hj')
  rintro ⟨hk,hne⟩
  apply le_antisymm (Nat.sInf_le hk)
  exact le_of_not_gt fun hs => hne (mem_iUnion.mpr ⟨_,hs,he⟩)

#print axioms hit_stops

end Stopping

end NonLocalLib.Application.H3Fifth
