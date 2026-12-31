module

public import NonLocalLib.Application.G6GraphDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G6, draw the samples and control the degree on a common event
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {ε : ℕ → ℝ}

/-- Index k corresponds to the positive sample size k+1. -/
def pointsLaw (z : ℕ → E) (k : ℕ) : Measure E :=
  (((k+1:ℕ):ℝ≥0∞)⁻¹) • ∑ i ∈ Finset.range (k+1), Measure.dirac (z i)

omit [MetricSpace E] [BorelSpace E] in
theorem pointsLaw_prob (z : ℕ → E) (k : ℕ) :
    IsProbabilityMeasure (pointsLaw z k) := by
  constructor
  simp [pointsLaw,
    ENNReal.inv_mul_cancel,show (k:ℝ≥0∞)+1 ≠ 0 by positivity]

attribute [local instance] pointsLaw_prob

omit [MetricSpace E] [BorelSpace E] in
theorem pointsLaw_labels (z : ℕ → E) (k : ℕ) :
    MeasurePreserving (fun i : Fin (k+1) => z i.val) (equalMass (Fin (k+1)))
      (pointsLaw z k) :=
  ⟨measurable_of_countable _,prefix_measure z (k+1)⟩

/-- The two rates in (1.16), evaluated at their actual sample sizes. -/
structure Bandwidth (d : ℕ) (ε : ℕ → ℝ) : Prop where
  positive : ∀ n > 0, 0 < ε n
  vanishes : Tendsto ε atTop (𝓝 0)
  rate : Tendsto (fun n => cloudRate d n / ε n) atTop (𝓝 0)

def stepSize (ε : ℕ → ℝ) (k : ℕ) := ε (k+1)

omit [BorelSpace E] [IsProbabilityMeasure μ] in
theorem put_sampling {z : ℕ → E} {d : ℕ} {D : Set E} {C : ℝ}
    (hB : Bandwidth d ε) (hb : Bornology.IsBounded D) (hf : ∀ᵐ x ∂μ, x ∈ D)
    (hc : 0 < C) {T : ℕ → E → E}
    (hp : ∀ n > 0, MeasurePreserving (T n) μ
      ((n:ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (z i)) ∧
      MapsTo (T n) D D ∧ ∀ x, ∃ i < n, T n x = z i)
    (ht : ∀ᶠ n in atTop, ∀ x ∈ D, dist (T n x) x ≤ C * cloudRate d n) :
    ∃ S : Sampling μ (pointsLaw z) (stepSize ε),
      S.move = (fun k => T (k+1)) ∧ ∀ k, MapsTo (S.move k) D D := by
  obtain ⟨R,hR,hD⟩ := (Metric.isBounded_iff_exists_ge 1).mp hb
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.and (positive_rate d))
  let δ := fun k : ℕ => if N ≤ k+1 then C * cloudRate d (k+1) else R
  let S : Sampling μ (pointsLaw z) (stepSize ε) := {
    pos := fun k => hB.positive (k+1) (Nat.succ_pos k)
    small := hB.vanishes.comp (tendsto_add_atTop_nat 1)
    move := fun k => T (k+1)
    points := fun k => (Finset.range (k+1)).image z
    finite := by
      intro k x
      obtain ⟨i,hi,h⟩ := (hp _ (Nat.succ_pos k)).2.2 x
      exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,h.symm⟩
    push := fun k => (hp _ (Nat.succ_pos k)).1
    offset := δ
    nonneg := by
      intro k
      dsimp [δ]
      split
      next hl => exact (mul_pos hc (hN _ hl).2).le
      next => linarith
    bound := by
      intro k
      filter_upwards [hf] with x hx
      dsimp [δ]
      split
      next hl => rw [dist_comm];exact (hN _ hl).1 x hx
      next => exact hD hx ((hp _ (Nat.succ_pos k)).2.1 hx)
    rate := by
      have h := (hB.rate.comp (tendsto_add_atTop_nat 1)).const_mul C
      rw [mul_zero] at h
      apply h.congr'
      filter_upwards [eventually_ge_atTop N] with k hk
      simp only [Function.comp_apply,stepSize,δ,ite_eq_left (show N ≤ k+1 by omega),
        mul_div_assoc] }
  exact ⟨S,rfl,fun k => (hp _ (Nat.succ_pos k)).2.1⟩

#print axioms pointsLaw_prob
#print axioms pointsLaw_labels
#print axioms put_sampling

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {ρ : E → ℝ}
    {a b : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {Z : ℕ → X → E} {z : ℕ → E}
open Module
attribute [local instance] pointsLaw_prob

/-- The empirical degree divided by the number of labels. -/
def row (η : ℝ → ℝ) (z : ℕ → E) (ε : ℕ → ℝ) (k : ℕ) :=
  degree η (pointsLaw z k) (finrank ℝ E) (stepSize ε k)

theorem row_sum (h : Profile η) (hB : Bandwidth (finrank ℝ E) ε)
    (k : ℕ) (i : Fin (k+1)) :
    row η z ε k (z i.val) =
      (∑ j : Fin (k+1), NonLocalLib.Kernel.RadialGraph.weight η (finrank ℝ E)
        (ε (k+1)) (fun l : Fin (k+1) => z l.val) i j) / (k+1:ℝ) := by
  simpa [row,stepSize] using h.empirical_degree (finrank ℝ E)
    (hB.positive _ (Nat.succ_pos k)) (pointsLaw_labels z k) i

omit [IsProbabilityMeasure μ] in
theorem Region.nontrivial (h : Region D μ ρ a b) : Nontrivial E :=
  Module.finrank_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 2) h.dimension)

/-- An event independent of bandwidth and kernel. Its one sequence of
maps sends the continuum distribution to each empirical measure. -/
theorem matched (h : Region D μ ρ a b) (hw : Draws P μ Z) :
    ∀ᵐ ω ∂P, ∃ T : ℕ → E → E, ∀ ε : ℕ → ℝ, Bandwidth (finrank ℝ E) ε →
      ∃ S : Sampling μ (pointsLaw (fun i => Z i ω)) (stepSize ε),
        S.move = T ∧ ∀ k, MapsTo (S.move k) D D := by
  let := h.nontrivial
  obtain ⟨C,hc,he⟩ := NonLocalLib.Application.G5.Matching.theorem25_all hw
    h.domain h.connected h.bounded h.boundary h.concentrated h.law h.lower h.pos h.bounds
  filter_upwards [he] with ω hh
  obtain ⟨T,hp,ht⟩ := hh
  exact ⟨fun k => T (k+1),fun _ hB =>
    put_sampling hB h.bounded h.concentrated hc hp (ht h.dimension).1⟩

theorem degree_limit (h : Region D μ ρ a b) (hp : Profile η)
    (hm : moment η (finrank ℝ E))
    (S : Sampling μ (pointsLaw z) (stepSize ε)) :
    DegreeLimit μ (fun n => row η z ε n ∘ S.move n)
      (fun x => mass η (volume : Measure E) * D.indicator ρ x) := by
  let := h.nontrivial
  exact h.data.transported hp (kernel_data hp hm).1 h.balls S

/-- On a single probability-one event, the physical mean degrees
pulled back by the sample maps converge to β times ρ. The same
sequence is eventually uniformly bounded above and away from zero. -/
theorem empirical_degrees (h : Region D μ ρ a b) (hw : Draws P μ Z) :
    ∀ᵐ ω ∂P, ∃ T : ℕ → E → E, ∀ ε : ℕ → ℝ, Bandwidth (finrank ℝ E) ε →
      ∃ S : Sampling μ (pointsLaw (fun i => Z i ω)) (stepSize ε),
        S.move = T ∧ (∀ k, MapsTo (S.move k) D D) ∧
        ∀ η, Profile η → moment η (finrank ℝ E) →
          DegreeLimit μ (fun k => row η (fun i => Z i ω) ε k ∘ T k)
            (fun x => mass η (volume : Measure E) * D.indicator ρ x) := by
  filter_upwards [matched h hw] with ω hω
  obtain ⟨T,hT⟩ := hω
  refine ⟨T,fun ε hε => ?_⟩
  obtain ⟨S,hm,hs⟩ := hT ε hε
  exact ⟨S,hm,hs,fun _ hp hk => hm ▸ degree_limit h hp hk S⟩

#print axioms row_sum
#print axioms Region.nontrivial
#print axioms matched
#print axioms degree_limit
#print axioms empirical_degrees

end NonLocalLib.Application.G6.Physical
