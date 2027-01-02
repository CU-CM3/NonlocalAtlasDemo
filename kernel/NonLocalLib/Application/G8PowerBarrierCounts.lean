module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierCover
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · a simultaneous lower tail bound for the finite grid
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

variable {X : Type*} [MeasurableSpace X] {P : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure (Debias.law f)] {Z : ℕ → X → Vec d}

def count (d : ℕ) (b : ℝ) := Barrier.mass (Vec d) b / 4^d

theorem count_pos (d : ℕ) (hb : 0 < b) : 0 < count d b :=
  div_pos (Barrier.mass_pos hb) (by positivity)

theorem scarcity [NeZero d] (H : Local L i γ f R p α b F D)
    (S : Sample P (Debias.law f) Z) (hK : 1 ≤ K)
    {t : Finset (Vec d)} (ht : Grid d K t) (hh : 0 < h) (hr : 2*K*h ≤ R) (n : ℕ) :
    P.real {ω | ¬ Dense (fun l => Z l ω) n (L i) h K (count d b)} ≤
      t.card * Real.exp (-(count d b*n*h^d)) := by
  let bad := fun v => {ω | Barrier.hits (fun j => Z j ω) n (ball (center (L i) h v) (h/4/2))
    < count d b*n*h^d}
  have hs : ∀ v ∈ t, P.real (bad v) ≤ Real.exp (-(count d b*n*h^d)) := by
    intro v hv
    have hs : ball (center (L i) h v) (h/4/2) ⊆ ball (L i) R := by
      intro y hy
      rw [mem_ball] at hy ⊢
      have he := dist_triangle y (center (L i) h v) (L i)
      rw [shift _ hh] at he
      linarith only [he,hy,hr,hh,mul_le_mul_of_nonneg_left (ht.1 v hv) hh.le,
        mul_le_mul_of_nonneg_left hK hh.le]
    have hL : ∀ᵐ y ∂volume.restrict (ball (L i) R), ENNReal.ofReal b ≤ ENNReal.ofReal (f y) := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball] with y hy
      exact ENNReal.ofReal_le_ofReal (H.lower y hy).1
    have he := Barrier.mass_lower (μ := Debias.law f) rfl H.pos hL (by positivity) hs
    rw [finrank_euclideanSpace_fin] at he
    have ht' := Barrier.thin S n he
    have eq : count d b*n*h^d = Barrier.mass (Vec d) b*n*(h/4)^d := by
      rw [count,div_pow]
      ring
    unfold bad
    rw [eq]
    exact ht'
  apply le_trans _ ((measureReal_biUnion_finset_le (μ := P) t bad).trans _)
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    by_contra hw
    apply hω
    exact fill ht hh (fun v hv => le_of_not_gt fun h => hw (mem_iUnion₂.mpr ⟨v,hv,h⟩))
  simpa using Finset.sum_le_sum hs

end NonLocalLib.Application.G8.PowerBarrier
