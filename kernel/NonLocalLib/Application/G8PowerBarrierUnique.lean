module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierPropagation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · uniqueness on the sampled vertices under the cover event
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.PowerBarrier

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {o x y : Vec d} {r h β α p s : ℝ}

open Voids

variable {ι : Type*} {L : ι → Vec d} {i : ι} {g : ι → ℝ}
    {η : ℝ → ℝ} {γ f u : Vec d → ℝ} {R b B F D K δ : ℝ} {ζ : ℝ≥0∞}
    {n : ℕ} {z : ℕ → Vec d}

variable {Ω : Set (Vec d)} {M a : ℝ} {μ : Measure (Vec d)}

variable [Fintype ι] {w : Vec d → ℝ≥0∞}

theorem comparison_pair (hh : 0 < h) (hη : Radial η B) (hη' : Voids.Profile η)
    (hc : Connected (node z L n) h) (hw : ∀ j, 0 < (w (node z L n j)).toReal)
    (l : ι) {v : Vec d → ℝ} (hu : Barrier.solves z L g n η h w u)
    (hv : Barrier.solves z L g n η h w v) : ∀ k, u (node z L n k) ≤ v (node z L n k) := by
  let X := node z L n
  have ha (j k) : 0 ≤ edge η h w (X j) (X k) :=
    mul_nonneg (by positivity) (hη.bound _ (by positivity)).1
  have hp (j k) (hd : dist (X k) (X j) < h) : 0 < edge η h w (X j) (X k) :=
    mul_pos (add_pos (hw j) (hw k)) (zero_lt_one.trans_le (hη'.near _
      ⟨by positivity,(div_le_one hh).mpr hd.le⟩))
  have hl : u (X (.inr l))-v (X (.inr l)) = 0 := sub_eq_zero.mpr ((hu.1 l).trans (hv.1 l).symm)
  refine fun k => sub_nonpos.mp (propagate hc ha hp (.inr l) (fun y => u y-v y) hl ?_ k)
  intro j hj
  have hj' : X j ∉ range L := by
    rintro ⟨m,hm⟩
    change 0 < u (X j)-v (X j) at hj
    rw [← hm,hu.1,hv.1,sub_self] at hj
    exact (lt_irrefl _ hj)
  have he : row z L n η h w u (X j) = 0 := hu.2 j hj'
  have he' : row z L n η h w v (X j) = 0 := hv.2 j hj'
  rw [← sub_eq_zero.mpr (he.trans he'.symm),row,row,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro k _
  dsimp [X]
  ring

theorem fixed (ho : IsPreconnected Ω) (hl : ∀ i, L i ∈ Ω)
    (hg : ∀ x ∈ Ω \ range L, 0 < γ x) (hh : 0 < h)
    (hη : Radial η B) (hη' : Voids.Profile η) (l : ι)
    (hc : Covered Ω z n h) (hf : ζ ≠ ⊤) (hz : ENNReal.ofReal (1+h^(-α)) ≤ ζ)
    (hu : Barrier.solves z L g n η h (capped L γ ζ) u) :
    FixedOnNodes z L g n η h (capped L γ ζ) u := by
  have hj := hc.connected ho hh hl
  have hw (k) : 0 < (capped L γ ζ (node z L n k)).toReal := by
    apply ENNReal.toReal_pos _ (Barrier.finite_cap _ hf _)
    have hp : 0 < ζ := (ENNReal.ofReal_pos.mpr (by positivity : 0 < 1+h^(-α))).trans_le hz
    apply ne_of_gt
    rw [capped]
    split
    · exact hp
    · rename_i hn
      have he : node z L n k ∈ Ω := by
        cases k with
        | inl j => exact hc.1 j
        | inr j => exact hl j
      exact lt_min (ENNReal.ofReal_pos.mpr (hg _ ⟨he,hn⟩)) hp
  intro v hv k
  exact le_antisymm (comparison_pair hh hη hη' hj hw l hu hv k)
    (comparison_pair hh hη hη' hj hw l hv hu k)

end NonLocalLib.Application.G8.PowerBarrier
