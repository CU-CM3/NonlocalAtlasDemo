module

public import NonLocalLib.Application.G8BarrierPointwise
public import NonLocalLib.Application.G8BarrierHarmonic
public import NonLocalLib.Application.G8BarrierEvent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# For all finite cutoffs and all solutions on a good graph
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Barrier
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open Voids
variable {E ι : Type*} [MetricSpace E] [Fintype ι]
    {z : ℕ → E} {L : ι → E} {g : ι → ℝ} {η : ℝ → ℝ}
    {u : E → ℝ} {d n : ℕ} {r : ℝ} {w : E → ℝ≥0∞}
    {M ζ : ℝ≥0∞} {x y : E}

variable {D : Set E} {v γ : E → ℝ} {C : ℝ≥0∞} {K a A : ℝ}

variable {α p R b m : ℝ}

variable {c : ℝ}

def localControl (z : ℕ → E) (L : ι → E) (g : ι → ℝ) (n : ℕ)
    (η : ℝ → ℝ) (r : ℝ) (γ : E → ℝ) (i : ι) (α K : ℝ) :=
  ∀ ζ : ℝ≥0∞, ζ ≠ ⊤ → ENNReal.ofReal (1 + r^(-α)) ≤ ζ →
    ∀ u : E → ℝ, solves z L g n η r (capped L γ ζ) u →
    ∀ j : Fin n ⊕ ι, dist (node z L n j) (L i) ≤ r/2 →
      |u (node z L n j) - u (L i)| ≤ K * Real.sqrt n * r^((1:ℝ)+α/2)

theorem controls [ProperSpace E] (ho : IsOpen D) (hl : ∀ i, L i ∈ D)
    (hi : Function.Injective L) (hg : ContinuousOn γ (D \ range L)) (hη : Profile η)
    (g : ι → ℝ) (i : ι) (hR : 0 < R) (hp : 0 < p) (ha : 0 ≤ α)
    (hγ : ∀ y ∈ ball (L i) R \ range L, γ y = 1 + (p / dist y (L i))^α)
    (hc : 0 < c) (A : ℝ) (d : ℕ) :
    ∃ δ > 0, ∃ K ≥ 0, ∀ r : ℝ, 0 < r → r ≤ δ → ∀ n : ℕ, 0 < n →
      ∀ z : ℕ → E, regular z n d (L i) r A c → localControl z L g n η r γ i α K := by
  obtain ⟨δ,hδ,m,hm,he⟩ := bounded ho hl hi hg hη g A d
  refine ⟨min δ R,lt_min hδ hR,constant m c (cutoffFloor p α),Real.sqrt_nonneg _,?_⟩
  intro r hr hδ' n hn z hs ζ hz hz' u hu j hj
  obtain ⟨hr',hR'⟩ := le_min_iff.mp hδ'
  have hmin := harmonic_min (d := d) hη hr (finite_cap γ hz) hu
  exact pointwise i hp ha hγ hη hr hR' hz' hn hc hs.2 hm
    (he r hr hr' ζ n hn z hs.1 u hmin) j hj

#print axioms controls

end NonLocalLib.Application.G8.Barrier
