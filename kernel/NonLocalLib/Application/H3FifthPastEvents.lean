module

public import NonLocalLib.Application.H3FifthHistories
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Information available before a spatial observation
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
theorem Past.later (h : Past Y k S) (hk : k ≤ n) : Past Y n S := by
  obtain ⟨D,hD,rfl⟩ := h
  let restrict (x : Iio n → E) (i : Iio k) := x ⟨i.val,lt_of_lt_of_le i.property hk⟩
  have hm : Measurable restrict := Measurable.of_eval fun _ => measurable_pi_apply _
  exact ⟨restrict ⁻¹' D,hm hD,rfl⟩

omit [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup E]
    [MeasurableSpace Ω] in
theorem Past.inter (h : Past Y k S) (ht : Past Y k T) : Past Y k (S ∩ T) := by
  obtain ⟨D,hD,rfl⟩ := h
  obtain ⟨G,hG,rfl⟩ := ht
  exact ⟨D ∩ G,hD.inter hG,rfl⟩

omit [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup E]
    [MeasurableSpace Ω] in
theorem Past.compl (h : Past Y k S) : Past Y k Sᶜ := by
  obtain ⟨D,hD,rfl⟩ := h
  exact ⟨Dᶜ,hD.compl,rfl⟩

omit [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup E]
    [MeasurableSpace Ω] in
theorem Past.union {F : ℕ → Set Ω} (h : ∀ n, Past Y k (F n)) : Past Y k (⋃ n, F n) := by
  unfold Past at h
  choose D hD he using h
  exact ⟨⋃ n, D n,MeasurableSet.iUnion hD,by rw [preimage_iUnion]; simp only [he]⟩

/-- A stopping time for the filtration of the jumps seen by time t.
The process has recorded exactly floor(r t) jumps by then. -/
structure Time (Y : ℕ → Ω → E) (r : ℝ) (σ : Ω → ℝ) : Prop where
  nonnegative : ∀ ω, 0 ≤ σ ω
  measurable : ∀ t ≥ 0, Past Y ⌊r*t⌋₊ {ω | σ ω ≤ t}

#print axioms Past.later

end Stopping

end NonLocalLib.Application.H3Fifth
