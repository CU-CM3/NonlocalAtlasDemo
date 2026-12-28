module

public import NonLocalLib.Application.H3FifthPastEvents
public import NonLocalLib.Application.H3FifthPredictable

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · First passage past a norm barrier with a deterministic cap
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

def test (Y : ℕ → Ω → E) (F : E → E) (C : ℝ) (m : ℕ) (ω : Ω) :=
  {k : ℕ | m ≤ k ∨ C < ‖F (walk Y k ω)‖}

def hit (Y : ℕ → Ω → E) (F : E → E) (C : ℝ) (m : ℕ) (ω : Ω) :=
  sInf (test Y F C m ω)

variable {F : E → E}

omit [NormedSpace ℝ E] [MeasurableSpace Ω] [BorelSpace E] [MeasurableSpace E]
    [SecondCountableTopology E] in
theorem hit_le (Y : ℕ → Ω → E) (F : E → E) (C : ℝ) (m : ℕ) (ω : Ω) :
    hit Y F C m ω ≤ m := Nat.sInf_le (Or.inl le_rfl : m ∈ test Y F C m ω)

omit [NormedSpace ℝ E] [MeasurableSpace Ω] [BorelSpace E] [MeasurableSpace E]
    [SecondCountableTopology E] in
theorem hit_event {ω : Ω} (hk : k ≤ m) (h : C < ‖F (walk Y k ω)‖) :
    C < ‖F (walk Y (hit Y F C m ω) ω)‖ := by
  have hh : k ∈ test Y F C m ω := Or.inr h
  have he : hit Y F C m ω ≤ k := Nat.sInf_le hh
  have ht : hit Y F C m ω ∈ test Y F C m ω := Nat.sInf_mem ⟨k,hh⟩
  rcases ht with h₁|h₁
  · rw [le_antisymm he (hk.trans h₁)]
    exact h
  exact h₁

omit [NormedSpace ℝ E] [MeasurableSpace Ω] in
theorem test_past (Y : ℕ → Ω → E) (hf : Measurable F) (C : ℝ) (m k : ℕ) :
    Past Y k {ω | k ∈ test Y F C m ω} := by
  let sum (x : Iio k → E) := ∑ i : Fin k, x ⟨i.val,i.isLt⟩
  have hm : Measurable sum := by unfold sum; fun_prop
  have he (ω : Ω) : sum (history Y k ω) = walk Y k ω :=
    Fin.sum_univ_eq_sum_range (fun j => Y j ω) k
  by_cases hk : m ≤ k
  · refine ⟨univ,MeasurableSet.univ,?_⟩
    ext ω
    simp [test,hk]
  refine ⟨{x | C < ‖F (sum x)‖},measurableSet_lt measurable_const (hf.comp hm).norm,?_⟩
  ext ω
  simp [test,hk,he]

#print axioms hit_event

end Stopping

end NonLocalLib.Application.H3Fifth
