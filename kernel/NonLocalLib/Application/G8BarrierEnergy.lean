module

public import NonLocalLib.Application.G8BarrierTrials
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A deterministic minimizer energy ceiling on the degree event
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

theorem bounded [ProperSpace E] (ho : IsOpen D)
    (hl : ∀ i, L i ∈ D) (hi : Function.Injective L)
    (hg : ContinuousOn γ (D \ range L)) (hη : Profile η)
    (g : ι → ℝ) (A : ℝ) (d : ℕ) :
    ∃ δ > 0, ∃ M : ℝ, 0 ≤ M ∧
      ∀ (r : ℝ), 0 < r → r ≤ δ → ∀ (ζ : ℝ≥0∞) (n : ℕ), 0 < n →
      ∀ (z : ℕ → E), sparse z n d r A → ∀ u : E → ℝ,
      Minimizes z L g n d η r (capped L γ ζ) u →
      graph z L n d η r (capped L γ ζ) u ≤ ENNReal.ofReal M := by
  obtain ⟨a,h⟩ := buffer ho hl hi
  obtain ⟨C,hc,ht⟩ := make_trial h g hg
  let J := edgeCost η C (lip g a) * ENNReal.ofReal (1 + level A d)
  have hj : J ≠ ⊤ := by
    unfold J edgeCost
    finiteness
  refine ⟨a/4,by linarith only [h.pos],J.toReal,ENNReal.toReal_nonneg,?_⟩
  intro r hr hr' ζ n hn z hs u hu
  rw [ENNReal.ofReal_toReal hj]
  have ht' := ht r (by linarith only [hr']) ζ
  exact (hu.2 _ (ht'.at_site hr)).trans (sparse_bound ht' hη hr hn hs)

#print axioms bounded

end NonLocalLib.Application.G8.Barrier
