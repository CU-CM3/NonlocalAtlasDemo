module

public import NonLocalLib.Application.H3FifthSmallShifts

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Past observations and future spatial blocks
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

def history (Y : ℕ → Ω → E) (k : ℕ) (ω : Ω) (i : Iio k) := Y i ω

def future (Y : ℕ → Ω → E) (k : ℕ) (ω : Ω) (i : Ici k) := Y i ω

/-- An event determined by the first k spatial jumps. -/
def Past (Y : ℕ → Ω → E) (k : ℕ) (S : Set Ω) :=
  ∃ D : Set (Iio k → E), MeasurableSet D ∧ history Y k ⁻¹' D = S

/-- The discrete stopping-time condition in terms of exact fibers. -/
def Stops (Y : ℕ → Ω → E) (τ : Ω → ℕ) :=
  ∀ k : ℕ, Past Y k {ω | τ ω = k}

omit [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup E] in
theorem Past.measurable (h : Past Y k S) (hm : ∀ i, Measurable (Y i)) :
    MeasurableSet S := by
  obtain ⟨D,hD,rfl⟩ := h
  exact (show Measurable (history Y k) from Measurable.of_eval fun i => hm i) hD

omit [NormedSpace ℝ E] [IsProbabilityMeasure P] in
theorem future_independent (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P) (k n : ℕ) :
    IndepFun (history Y k) (intervalBlock Y k n) P := by
  let f (x : Ici k → E) := ∑ i ∈ Finset.range n, x ⟨k+i,Nat.le_add_right _ _⟩
  have hf : Measurable f := by
    unfold f
    fun_prop
  have hh : IndepFun (history Y k) (future Y k) P :=
    hi.indepFun_set (Iio k) (Ici k) (Set.disjoint_left.mpr
      fun i h₁ h₂ => not_lt_of_ge (show k ≤ i from h₂) (show i < k from h₁)) hm
  exact hh.comp measurable_id hf

omit [NormedSpace ℝ E] in
theorem Past.event (h : Past Y k S) (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (hd : ∀ i, IdentDistrib (Y i) (Y 0) P P) (n : ℕ) {D : Set E} (hD : MeasurableSet D) :
    P (S ∩ intervalBlock Y k n ⁻¹' D) = P S * P (walk Y n ⁻¹' D) := by
  obtain ⟨G,hG,rfl⟩ := h
  rw [(future_independent hm hi k n).measure_inter_preimage_eq_mul G D hG hD]
  have he := independent_block hm hi hd k n
  rw [← Measure.map_apply_of_aemeasurable he.aemeasurable_fst hD, he.map_eq,
    Measure.map_apply_of_aemeasurable he.aemeasurable_snd hD]

#print axioms Past.event

end Stopping

end NonLocalLib.Application.H3Fifth
