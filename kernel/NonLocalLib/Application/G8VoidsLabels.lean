module

public import NonLocalLib.Application.G8VoidsBound
public import NonLocalLib.Application.G8VoidsCutoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G8 · From independent point clouds to local label control for (14)

Calder and Slepčev, arXiv:1810.04351v2 (2019), pp. 4–5, 14, 21.
SHA256 0093ab40a5a062d1c18644e883ed68ec6562d95800aa89e50d2e0fcb4ea27f10.

Vertices are indexed by samples and distinct label sites. An explicit
Lipschitz trial field is constant around each label. The probability
and uniform energy estimates are conclusions, not input bounds.
Identifying the continuum trace and the full TL² convergence still
require further work.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Voids
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {ρ : E → ℝ≥0∞} {B : ℝ}

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] {Z : ℕ → X → E}
open Module

variable {ι : Type*} [Fintype ι] {D : Set E} {L : ι → E} {g : ι → ℝ}
    {γ : E → ℝ} {η : ℝ → ℝ} {C : ℝ≥0∞}

-- claim: G8-t3-1@1
/-- Theorem 3.1, the cutoff argument on p. 14 and the label estimate
on p. 21. The cutoff can be infinite. The errors are normalized by
εᵈ on balls of radius ε/4, uniformly over nearby centers. -/
theorem graph_labels (h : Sample P μ Z) (hd : 2 ≤ finrank ℝ E)
    (hμ : μ = volume.withDensity ρ) (hp : 0 < B) (hb : ∀ᵐ x ∂volume, ρ x ≤ ENNReal.ofReal B)
    (hc : C ≠ 0) (hc' : C ≠ ⊤) (hl : ∀ᵐ x ∂volume.restrict D, C ≤ ρ x)
    (ho : IsOpen D) (hx : ∀ i, L i ∈ D) (hi : Function.Injective L)
    (hg : ContinuousOn γ (D \ range L)) (hη : Profile η) (g : ι → ℝ) :
    ∀ᵐ ω ∂P, ∀ (e : ℕ → ℝ) (cap : ℕ → ℝ≥0∞) (U : ℕ → E → ℝ),
      (∀ n, 0 < e n) → Tendsto e atTop (𝓝 0) → Band μ (fun i => Z i ω) e →
      (∀ n, cap n ≠ 0) → Tendsto (fun n => scaleRatio n (e n) (cap n)) atTop (𝓝 0) →
      (∀ᶠ n in atTop, Minimizes (fun i => Z i ω) L g n (finrank ℝ E)
        η (e n) (capped L γ (cap n)) (U n)) →
      Tendsto cap atTop (𝓝 ⊤) ∧
      (∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ᶠ n in atTop,
        graph (fun i => Z i ω) L n (finrank ℝ E) η (e n) (capped L γ (cap n)) (U n) ≤ M) ∧
      ∃ A : ℕ → E → E, (∀ᶠ n in atTop, Fits μ (fun i => Z i ω) n (e n) (A n)) ∧
        ∀ i, Tendsto (fun n => labelError volume (L i) (g i)
          (finrank ℝ E) (e n) (A n) (U n)) atTop (𝓝 0) := by
  obtain ⟨K,hK,hb'⟩ := density_growth hμ hp hb
  obtain ⟨c,hc₀,hc₁⟩ := transport_lower h hμ hp hb
  filter_upwards [hc₁] with ω hw
  intro e cap U hr he ha hz hv hu
  obtain ⟨A,hA⟩ := ha.select
  obtain ⟨M,hm,hm'⟩ := uniform ho hx hi hg hη (fun n => capped_le γ (cap n))
    hr he hu hA hK hb'
  refine ⟨cutoff ha hr he hd hc₀ hw hz hv,⟨M,hm,hm'⟩,A,hA,?_⟩
  intro i
  exact label_convergence i hr he hη.near hμ ho (hx i) hl hc hc' hz hv
    (fun n => capped_site γ (cap n) i) (hu.mono fun _ hn => hn.1 i) hm hm' hA

#print axioms graph_labels

end NonLocalLib.Application.G8.Voids
