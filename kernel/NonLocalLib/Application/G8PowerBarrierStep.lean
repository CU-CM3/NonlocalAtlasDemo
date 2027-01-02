module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierChain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · overlapping rows and inward motion without a connectivity assumption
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

variable {c t : ℝ}

theorem step (hn : 0 < n) (hc : 0 < c) (hh : 0 < h) (ht : 0 ≤ t)
    (hd : Dense z n (L i) h K c) (hk : dist x (L i) ≤ K*h)
    (hx : dist x (L i) ≤ t+h/4) :
    ∃ k : Fin n ⊕ ι, dist (node z L n k) (L i) ≤ t ∧
      ∃ S : Set (Vec d), S ⊆ closedBall x h ∧ S ⊆ closedBall (node z L n k) h ∧
        c*n*h^d ≤ Barrier.hits z n S := by
  by_cases he : dist x (L i) ≤ h/2
  · obtain ⟨S,hs,hcount⟩ := hd (L i) (by rw [dist_self]; exact dist_nonneg.trans hk)
    refine ⟨.inr i,?_,S,hs.trans (common he),hs.trans (common ?_),hcount⟩
    · simpa [node] using ht
    · simp only [node,Sum.elim_inr,dist_self]
      positivity
  obtain ⟨a,ha,ha'⟩ := toward hh (lt_of_not_ge he)
  obtain ⟨S,hs,hcount⟩ := hd a (by linarith)
  obtain ⟨k,hk'⟩ := hit ((by positivity : 0 < c*n*h^d).trans_le hcount)
  have hka := mem_ball.mp (hs hk')
  refine ⟨.inl k,?_,S,hs.trans (common ha'.le),hs.trans (common ?_),hcount⟩
  · change dist (z k) (L i) ≤ t
    linarith only [hka,ha,hx,dist_triangle (z k) a (L i)]
  · change dist (z k) a ≤ h/2
    linarith

end NonLocalLib.Application.G8.PowerBarrier
