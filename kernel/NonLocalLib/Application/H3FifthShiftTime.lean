module

public import NonLocalLib.Application.H3FifthStrictTime
public import NonLocalLib.Application.H3FifthPredictable

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · The number of jumps in a deterministic delay is known at the stopping time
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
theorem Time.cut (ht : Time Y r σ) (hr : 0 < r) (k : ℕ) (s : ℝ) :
    Past Y k ({ω | ⌊r*σ ω⌋₊ = k} ∩ {ω | σ ω < s}) := by
  rcases le_total s (((k:ℝ)+1)/r) with hs|hs
  · exact (ht.fiber hr k).inter (ht.before hr hs)
  rw [Set.inter_eq_self_of_subset_left]
  · exact ht.fiber hr k
  intro ω hω
  change ⌊r*σ ω⌋₊ = k at hω
  apply lt_of_lt_of_le _ hs
  rw [lt_div_iff₀' hr,← hω]
  exact Nat.lt_floor_add_one (r*σ ω)

def indexAt (r : ℝ) (σ : Ω → ℝ) (ω : Ω) := ⌊r*σ ω⌋₊

def delay (r : ℝ) (σ : Ω → ℝ) (h : ℝ) (ω : Ω) :=
  ⌊r*(σ ω+h)⌋₊-⌊r*σ ω⌋₊

omit [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup E]
    [MeasurableSpace Ω] in
theorem Time.known (ht : Time Y r σ) (hr : 0 < r) (hh : 0 ≤ h) :
    Known Y (indexAt r σ) (delay r σ h) := by
  intro k j
  let a := ((k+j:ℕ):ℝ)
  have h₁ := ht.cut hr k ((a+1)/r-h)
  have h₂ := ht.cut hr k (a/r-h)
  convert h₁.inter h₂.compl using 1
  ext ω
  have h₃ : ⌊r*(σ ω+h)⌋₊ = k+j ↔ σ ω < (a+1)/r-h ∧ ¬ σ ω < a/r-h := by
    rw [lt_sub_iff_add_lt,lt_sub_iff_add_lt,lt_div_iff₀' hr,lt_div_iff₀' hr,not_lt,and_comm]
    exact Nat.floor_eq_iff (mul_nonneg hr.le (add_nonneg (ht.nonnegative _) hh))
  have h₄ := Nat.floor_mono (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right hh : σ ω ≤ σ ω+h) hr.le)
  change (⌊r*σ ω⌋₊ = k ∧ ⌊r*(σ ω+h)⌋₊-⌊r*σ ω⌋₊ = j) ↔
    (⌊r*σ ω⌋₊ = k ∧ σ ω < (a+1)/r-h) ∧ ¬ (⌊r*σ ω⌋₊ = k ∧ σ ω < a/r-h)
  by_cases he : ⌊r*σ ω⌋₊ = k
  · simp only [he,true_and,← h₃]
    omega
  simp [he]

#print axioms Time.known

end Stopping

end NonLocalLib.Application.H3Fifth
