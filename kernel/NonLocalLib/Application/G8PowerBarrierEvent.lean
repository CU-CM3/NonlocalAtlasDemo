module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierTail
public import NonLocalLib.Application.G8PowerBarrierRegion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · no independence between the three exceptional events is required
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

variable {A : ℝ}

theorem exceptional [NeZero d] (S : Sample P (Debias.law f) Z)
    (H : Local L i γ f R p α b F D) (hA : 0 < A) (hG : Growth (Debias.law f) d A)
    (hη : Radial η B) (j : Fin d) (hK : 1 ≤ K)
    {t : Finset (Vec d)} (ht : Grid d K t) (hh : 0 < h) (hh' : h ≤ 1) (hr : 2*K*h ≤ R)
    (hn : 0 < n) (hn' : 1 ≤ n*h^d)
    (hp : Debias.Patch f (ball (L i) (R/2)) b h)
    (accept : (ℕ → Vec d) → Prop)
    (valid : ∀ z, Barrier.sparse z n d h A → Dense z n (L i) h K (count d b) →
      Accurate z n hp hh hη j → accept z) :
    P.real {ω | ¬ accept (fun k => Z k ω)} ≤ cost n d t.card (count d b) h := by
  let U := {ω | ¬ Barrier.sparse (fun k => Z k ω) n d h A}
  let V := {ω | ¬ Dense (fun k => Z k ω) n (L i) h K (count d b)}
  let W := {ω | ¬ Accurate (fun k => Z k ω) n hp hh hη j}
  have hu : {ω | ¬ accept (fun k => Z k ω)} ⊆ U ∪ V ∪ W := by
    intro ω hw
    by_contra hx
    have ht' := not_or.mp (show ¬ ((ω ∈ U ∨ ω ∈ V) ∨ ω ∈ W) from hx)
    exact hw (valid _ (not_not.mp (not_or.mp ht'.1).1) (not_not.mp (not_or.mp ht'.1).2)
      (not_not.mp ht'.2))
  exact (measureReal_mono hu (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add
      (Barrier.sparse_exception S hG hA hh hn') (scarcity H S hK ht hh hr n)))
      (deviations S hp hh hh' hη j hn)))

end NonLocalLib.Application.G8.PowerBarrier
