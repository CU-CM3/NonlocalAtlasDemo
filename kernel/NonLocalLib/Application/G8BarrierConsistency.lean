module

public import NonLocalLib.Application.G8BarrierBandwidth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G8 · A single high probability event for (67) at all separated samples

Calder and Slepčev, arXiv:1810.04351v2 (2019), pp. 4–5 and 24–25.
SHA256 0093ab40a5a062d1c18644e883ed68ec6562d95800aa89e50d2e0fcb4ea27f10.

This step uses the power weight of Remark 1.2. At distance greater
than 2ε the labels do not contribute. The comparison is with the
sampled first and second Taylor terms, not the continuum operator.
The data along closed chords allow evaluation at a cutoff endpoint.
No cancellation near the outer boundary or second-order expansion of
a merely C¹,σ density is used.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Barrier
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open Voids Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {ρ : E → ℝ≥0∞}
    {D : Set E} {x : E} {b r : ℝ}

variable {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {P : Measure X} [IsProbabilityMeasure P] {Z : ℕ → X → E}
    {γ : E → ℝ} {L : ι → E} {η : ℝ → ℝ} {B R p α : ℝ}

theorem labels_outside {E : Type*} [NormedAddCommGroup E]
    {Γ : Set E} {x y : E} (hη : Profile η) (hr : 0 < r)
    (hx : 2*r < infDist x Γ) (hy : y ∈ Γ)
    (γ : E → ℝ) (n d : ℕ) : coeffAt n d η r γ x y = 0 := by
  apply cutoff hη hr
  rw [dist_comm y x]
  exact hx.trans_le (infDist_le_dist_of_mem hy)

def taylorControl (z : ℕ → E) (n d : ℕ) (η : ℝ → ℝ) (r K : ℝ) :=
  ∀ (Γ : Set E) (a α : ℝ), 0 < a → 0 ≤ α → ∀ i < n, 2*r < infDist (z i) Γ →
    ∀ (f p q : E → ℝ) (b : ℝ), Jet (z i) f p q r b →
    |op z n d η r (singular Γ a α) f (z i) -
      expansion z n d η r (singular Γ a α) p q (z i)| ≤
      K * b * r * envelope Γ a α r (z i)

-- claim: G8-t4-5@1
/-- The graph Taylor step in Theorem 4.5. One exceptional set works
simultaneously for the labels, points, powers and test functions. -/
theorem graph_taylor [Nontrivial E] (h : Sample P μ Z)
    (hm : μ = volume.withDensity ρ) (hB : 0 < B)
    (hu : ∀ᵐ y ∂volume, ρ y ≤ ENNReal.ofReal B) (hη : Profile η) :
    ∃ K ≥ 0, ∀ r : ℝ, 0 < r → ∀ n : ℕ, 1 ≤ n*r^finrank ℝ E →
      P.real {ω | ¬ taylorControl (fun j => Z j ω) n (finrank ℝ E) η r K} ≤
        n * exp (-(n*r^finrank ℝ E)) := by
  obtain ⟨A,hA,hg⟩ := density_growth hm hB hu
  refine ⟨8 * (1 + level A (finrank ℝ E)) * η 0,?_,?_⟩
  · have he := (profile_range hη (show (0:ℝ) ≤ 0 by exact le_rfl)).1
    unfold level
    positivity
  intro r hr n hn
  apply le_trans _ (sparse_exception h hg hA hr hn)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω hs
  apply hω
  intro Γ a α ha hα i hi hx f p q b hjet
  exact test_error hs hA hη hr ha hα hi hx hjet

#print axioms graph_taylor

end NonLocalLib.Application.G8.Barrier
