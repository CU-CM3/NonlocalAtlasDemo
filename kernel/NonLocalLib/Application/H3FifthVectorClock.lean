module

public import NonLocalLib.Application.H3FifthRealIncrements

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Vector observation times, including zero and repeated times
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Function
namespace LimitWalk
open Spatial Renewal Payoff
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [NormedSpace ℝ E]
    {B : ℝ → E ≃L[ℝ] E} {Y : ℕ → Ω → E} {K : ℝ → E →L[ℝ] E}
    {V : W → E} {A : W → ℝ → E} {η : ℝ≥0∞} {q : ℝ → ℝ}
variable [Fintype I] {z : I → ℝ}
    {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
    {R : Measure G} {L : Measure H} [IsProbabilityMeasure R] [IsProbabilityMeasure L]
    {N : G → ℝ → ℕ} {J : ℕ → G → ℝ} {U : H → ℝ → ℝ} {b g : ℝ → ℝ}

def vector (Y : Ω → ℝ → E) (ω : Ω) (t : I → ℝ) (i : I) := Y ω (t i)

def nonnegative (A : W → ℝ → E) (w : W) (r : ℝ) := A w (max r 0)

omit [NormedSpace ℝ E] [SecondCountableTopology E] [BorelSpace E] [NormedAddCommGroup E]
    [Fintype I] in
theorem measurable_vector {X : Ω → ℝ → E} (hm : Measurable (uncurry X)) :
    Measurable (uncurry (vector X (I := I))) :=
  Measurable.of_eval fun i => hm.comp
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

omit [NormedSpace ℝ E] [SecondCountableTopology E] in
theorem measurable_limit (ha : ∀ w, IsCadlag (A w))
    (hm : ∀ t, Measurable (fun w => A w t)) :
    Measurable (uncurry (nonnegative A)) :=
  (Change.joint ha hm).comp (measurable_fst.prodMk (measurable_snd.max measurable_const))

theorem measurable_scaled (hm : ∀ i, Measurable (Y i)) (B : ℝ → E ≃L[ℝ] E) (r : ℝ) :
    Measurable (uncurry (scaled B Y r)) := by
  have h₁ : Measurable (fun a : Ω × ℕ => walk Y a.2 a.1) := by
    apply measurable_from_prod_countable_left
    intro n
    change Measurable (fun ω => ∑ j ∈ Finset.range n, Y j ω)
    fun_prop
  have h₂ : Measurable (fun a : Ω × ℝ => ⌊r*max a.2 0⌋₊) := by fun_prop
  exact (B r).continuous.measurable.comp (h₁.comp (measurable_fst.prodMk h₂))

theorem finite_threshold (I : Type*) [Fintype I] (hη : 0 < η) :
    ∃ a : ℝ≥0∞, 0 < a ∧ (∑ _ : I, a) < η := by
  have ht : Tendsto (fun a : ℝ≥0∞ => ∑ _ : I, a) (𝓝[>] 0) (𝓝 0) := by
    have hs : Tendsto (fun a : ℝ≥0∞ => a) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using tendsto_finsetSum (Finset.univ : Finset I) (fun _ _ => hs)
  have h₁ : ∀ᶠ a in 𝓝[>] (0:ℝ≥0∞), 0 < a := self_mem_nhdsWithin
  exact (h₁.and (ht.eventually (gt_mem_nhds hη))).exists

#print axioms measurable_scaled

end LimitWalk

end NonLocalLib.Application.H3Fifth
