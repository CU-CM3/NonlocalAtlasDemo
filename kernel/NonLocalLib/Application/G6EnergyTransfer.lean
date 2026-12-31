module

public import NonLocalLib.Application.G6CloudSampling
public import NonLocalLib.Application.G6TransportTopology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G6, the ordered graph sums and simultaneous transfer of both limits
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {ρ : E → ℝ}
    {a b : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
variable {z : ℕ → E}
open Module SamplingLimit
attribute [local instance] pointsLaw_prob

omit [IsProbabilityMeasure μ] in
/-- Both ordered sums have the normalization used by the paper. -/
theorem graph_sums (hp : Profile η) (hB : Bandwidth (finrank ℝ E) ε)
    (S : Sampling μ (pointsLaw z) (stepSize ε)) (k : ℕ) (u : E → ℝ) :
    let x := fun i : Fin (k+1) => z i.val
    let W := NonLocalLib.Kernel.RadialGraph.weight η (finrank ℝ E) (ε (k+1)) x
    let D := fun i => ∑ j, W i j
    energy η (pointsLaw z k) (finrank ℝ E) 2 (stepSize ε k) u =
      (∑ i, ∑ j, W i j * (u (x i)-u (x j))^2) / ((k+1:ℝ)^2 * ε (k+1)^2) ∧
    normalized η (pointsLaw z) (stepSize ε) k u =
      (∑ i, ∑ j, W i j * (u (x i)/√(D i)-u (x j)/√(D j))^2) /
        ((k+1:ℝ) * ε (k+1)^2) := by
  intro x W D
  have hr := hB.positive _ (Nat.succ_pos k)
  constructor
  · simpa [stepSize,x,W,Real.norm_eq_abs] using hp.empirical_energy
      (v:=u) (p:=2) (finrank ℝ E) hr (pointsLaw_labels z k)
      (by simpa using S.finite_mem k u)
  · simpa [normalized,stepSize,x,W,D] using normalized_sum (v:=u) hp (finrank ℝ E)
      hr (pointsLaw_labels z k) (S.finite_mem k _)

omit [IsProbabilityMeasure μ] in
theorem cloud_in (h : Region D μ ρ a b) (S : Sampling μ (pointsLaw z) (stepSize ε))
    (hs : ∀ k, MapsTo (S.move k) D D) (k : ℕ) : ∀ᵐ x ∂pointsLaw z k, x ∈ closure D := by
  rw [← (S.push k).map_eq,ae_map_iff (p:=fun x => x ∈ closure D) (S.push k).measurable.aemeasurable isClosed_closure.measurableSet]
  exact h.concentrated.mono fun _ hx => subset_closure (hs _ hx)

/-- The density on the continuum is evaluated on D only. -/
theorem normalized_tl (h : Region D μ ρ a b) (hp : Profile η)
    (hm : moment η (finrank ℝ E))
    (S : Sampling μ (pointsLaw z) (stepSize ε)) (hs : ∀ k, MapsTo (S.move k) D D)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {u : E → ℝ} (hu : MemLp u 2 μ)
    (v : ℕ → E → ℝ) :
    Tendsto (fun n => tl μ (pointsLaw z (φ n)) u (v n)) atTop (𝓝 0) ↔
    Tendsto (fun n => tl μ (pointsLaw z (φ n))
      (down (fun x => mass η (volume : Measure E) * D.indicator ρ x) u)
      (down (row η z ε (φ n)) (v n))) atTop (𝓝 0) :=
  roots_iff (v:=v) S h.bounded.isCompact_closure
    (h.concentrated.mono fun _ hx => subset_closure hx) (cloud_in h S hs)
    (degree_limit h hp hm S) hφ (by simpa using hu)

#print axioms graph_sums
#print axioms cloud_in
#print axioms normalized_tl

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {ρ : E → ℝ}
    {a b : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
variable {z : ℕ → E} {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {Z : ℕ → X → E}
open Module SamplingLimit
attribute [local instance] pointsLaw_prob

/-- The unnormalized and normalized conclusions for a given continuum
functional, expressed with the original transport distance. -/
structure CloudResult (μ : Measure E) (η : ℝ → ℝ) (z : ℕ → E) (ε : ℕ → ℝ)
    (F G : (E → ℝ) → ℝ≥0∞) : Prop where
  ordinary : TLlimit μ (pointsLaw z) (fun n =>
    energy η (pointsLaw z n) (finrank ℝ E) 2 (stepSize ε n)) F
  ordinary_compact : TLcompact μ (pointsLaw z) (fun n =>
    energy η (pointsLaw z n) (finrank ℝ E) 2 (stepSize ε n))
  scaled : TLlimit μ (pointsLaw z) (normalized η (pointsLaw z) (stepSize ε)) G
  scaled_compact : TLcompact μ (pointsLaw z) (normalized η (pointsLaw z) (stepSize ε))

/-- A common probability-one event for both energies, for all admissible
profiles and bandwidths. The only remaining inputs are continuum ones. -/
theorem transfer (h : Region D μ ρ a b) (hw : Draws P μ Z) :
    ∀ᵐ ω ∂P, ∀ ε, Bandwidth (finrank ℝ E) ε → ∀ η, Profile η →
      moment η (finrank ℝ E) → ∀ F, LocalLimit μ η (finrank ℝ E) 2 F →
      LocalCompact μ η (finrank ℝ E) 2 →
      CloudResult μ η (fun i => Z i ω) ε F
        (fun u => F (down (fun x => mass η (volume : Measure E) * D.indicator ρ x) u)) := by
  let := h.nontrivial
  filter_upwards [matched h hw] with ω hω
  obtain ⟨_,hm⟩ := hω
  intro ε hε η hp hk F H J
  obtain ⟨S,_,hs⟩ := hm ε hε
  have h₁ := dirichlet hp S H J
  have h₂ := normalized_limit hp h.data (kernel_data hp hk).1 h.balls S H J
  have hμ := h.concentrated.mono fun _ hx => subset_closure hx
  exact ⟨to_limit h.bounded.isCompact_closure hμ (cloud_in h S hs) h₁.1,to_compact h₁.2,
    to_limit h.bounded.isCompact_closure hμ (cloud_in h S hs) h₂.1,to_compact h₂.2⟩

#print axioms transfer

end NonLocalLib.Application.G6.Physical
