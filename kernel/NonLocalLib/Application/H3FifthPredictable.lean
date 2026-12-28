module

public import NonLocalLib.Application.H3FifthHistories

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Selecting the next block length using only observations up to the stopping time
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open scoped Function
namespace Stopping
open Spatial LimitWalk
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ → E ≃L[ℝ] E} {K : ℝ → E →L[ℝ] E} {n m L : ℕ} {C d a : ℝ}
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Y : ℕ → Ω → E} {A : W → ℝ → E} {V : W → E}
variable {η : ℝ≥0∞} {u : ℕ → ℝ}
variable {τ : Ω → ℕ} {k j : ℕ} {S : Set Ω}

variable {l : Ω → ℕ}

/-- The length of the next block is decided at the stopped index. -/
def Known (Y : ℕ → Ω → E) (τ l : Ω → ℕ) :=
  ∀ k j : ℕ, Past Y k {ω | τ ω = k ∧ l ω = j}

omit [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup E]
    [MeasurableSpace Ω] in
theorem Stops.known (h : Stops Y τ) (f : ℕ → ℕ) : Known Y τ (fun ω => f (τ ω)) := by
  intro k j
  by_cases he : f k = j
  · convert h k using 1
    ext ω
    simp only [mem_ofPred_eq]
    exact ⟨And.left,fun hx => ⟨hx,by rw [hx,he]⟩⟩
  refine ⟨∅,MeasurableSet.empty,?_⟩
  ext ω
  simp only [preimage_empty,notMem_empty,mem_ofPred_eq,false_iff,not_and]
  exact fun hx => by rw [hx]; exact he

omit [NormedSpace ℝ E] in
theorem Known.probability (h : Known Y τ l)
    (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (hd : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    {D : Set E} (hD : MeasurableSet D)
    (hb : ∀ ω, P (walk Y (l ω) ⁻¹' D) ≤ η) :
    P {ω | intervalBlock Y (τ ω) (l ω) ω ∈ D} ≤ η := by
  let S (p : ℕ × ℕ) := {ω | τ ω = p.1 ∧ l ω = p.2}
  have h₁ : (∑' p, P (S p)) = 1 := by
    have hs : Pairwise (Disjoint on S) := by
      intro p q hne
      apply Set.disjoint_left.mpr
      intro ω hp hq
      exact hne (Prod.ext (hp.1.symm.trans hq.1) (hp.2.symm.trans hq.2))
    have hu : (⋃ p, S p) = univ :=
      Set.eq_univ_of_forall (fun ω => mem_iUnion.mpr ⟨(τ ω,l ω),rfl,rfl⟩)
    rw [← measure_iUnion hs (fun p => (h p.1 p.2).measurable hm),hu,measure_univ]
  let F (p : ℕ × ℕ) := S p ∩ intervalBlock Y p.1 p.2 ⁻¹' D
  have h₂ : {ω | intervalBlock Y (τ ω) (l ω) ω ∈ D} ⊆ ⋃ p, F p :=
    fun ω hω => mem_iUnion.mpr ⟨(τ ω,l ω),⟨rfl,rfl⟩,hω⟩
  refine ((measure_mono h₂).trans (measure_iUnion_le F)).trans ?_
  have h₃ : (∑' p, P (S p) * η) = η := by
    rw [ENNReal.tsum_mul_right,h₁,one_mul]
  refine le_trans (tsum_le_tsum ?_) h₃.le
  intro p
  dsimp only [F,S]
  rw [(h p.1 p.2).event hm hi hd _ hD]
  by_cases he : (S p).Nonempty
  · obtain ⟨ω,hω⟩ := he
    apply mul_le_mul_right
    rw [← hω.2]
    exact hb ω
  change P (S p) * _ ≤ P (S p) * η
  rw [Set.not_nonempty_iff_eq_empty.mp he,measure_empty,zero_mul,zero_mul]

#print axioms Known.probability

end Stopping

end NonLocalLib.Application.H3Fifth
