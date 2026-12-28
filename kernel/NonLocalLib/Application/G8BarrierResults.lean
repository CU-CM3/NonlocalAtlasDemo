module

public import NonLocalLib.Application.G8BarrierMass
public import NonLocalLib.Application.G8BarrierNeighborhood
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G8 · High probability local part of the label estimate (60)

Calder and Slepčev, arXiv:1810.04351v2 (2019), pp. 4–5, 23, 27–29.
SHA256 0093ab40a5a062d1c18644e883ed68ec6562d95800aa89e50d2e0fcb4ea27f10.

The weight formula is used in a neighborhood of a fixed label where
that label is nearest. The finite graph equation is (15) without the
common positive factor in (16). We control the two squared differences
at a common neighbor together. No connectedness, uniqueness, or
probabilistic graph bound is assumed. We only handle half a bandwidth,
not the macroscopic estimate, the entire barrier region, or the whole
graph conclusion of Theorem 4.1.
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

-- claim: G8-t4-1@1
/-- For small bandwidths, all finite cutoffs satisfying the printed
lower bound and all solutions satisfy the local error rate off an
exceptional set of exponentially small outer probability. -/
theorem local_labels [Nontrivial E] (h : Sample P μ Z)
    (hm : μ = volume.withDensity ρ)
    (hb : 0 < b) (hl : ∀ᵐ y ∂volume.restrict D, ENNReal.ofReal b ≤ ρ y)
    (hB : 0 < B) (hu : ∀ᵐ y ∂volume, ρ y ≤ ENNReal.ofReal B)
    (ho : IsOpen D) (hx : ∀ j, L j ∈ D) (hi : Function.Injective L)
    (hg : ContinuousOn γ (D \ range L)) (hη : Profile η)
    (g : ι → ℝ) (i : ι) (hR : 0 < R) (hp : 0 < p) (ha : 0 ≤ α)
    (hγ : ∀ y ∈ ball (L i) R \ range L, γ y = 1 + (p / dist y (L i))^α) :
    ∃ δ > 0, ∃ c > 0, ∃ K ≥ 0, ∀ r : ℝ, 0 < r → r ≤ δ →
      ∀ n : ℕ, 1 ≤ n*r^finrank ℝ E →
      P.real {ω | ¬ localControl (fun j => Z j ω) L g n η r γ i α K} ≤
        n * exp (-(n*r^finrank ℝ E)) + exp (-(c*n*r^finrank ℝ E)) := by
  obtain ⟨A,hA,hg'⟩ := density_growth hm hB hu
  obtain ⟨s,hs,hs'⟩ := Metric.isOpen_iff.mp ho (L i) (hx i)
  have hc := mass_pos (E := E) hb
  obtain ⟨a,hδ,K,hK,hctrl⟩ := controls ho hx hi hg hη g i hR hp ha hγ hc A (finrank ℝ E)
  refine ⟨min a s,lt_min hδ hs,mass E b,hc,K,hK,?_⟩
  intro r hr hr' n hn
  obtain ⟨hra,hrs⟩ := le_min_iff.mp hr'
  have hn' : 0 < n := by
    by_contra! h0
    obtain rfl := Nat.eq_zero_of_le_zero h0
    norm_num at hn
  have ht := mass_lower hm hb hl hr ((ball_subset_ball
    (show r/2 ≤ s by linarith only [hr,hrs])).trans hs')
  apply le_trans _ (exception h hg' hA hr hn ht)
  exact measureReal_mono (fun ω hω hreg => hω (hctrl r hr hra n hn' _ hreg))
    (measure_ne_top _ _)

#print axioms local_labels

end NonLocalLib.Application.G8.Barrier
