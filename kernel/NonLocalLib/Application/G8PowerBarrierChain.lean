module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierAnnulus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# G8 · short chords directed toward a label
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

variable [Fintype ι]

variable {c : ℝ}

def Dense (z : ℕ → Vec d) (n : ℕ) (o : Vec d) (h K c : ℝ) :=
  ∀ a : Vec d, dist a o ≤ K*h → ∃ S : Set (Vec d), S ⊆ ball a (h/4) ∧
    c*n*h^d ≤ Barrier.hits z n S

theorem toward (hh : 0 < h) (hx : h/2 < dist x o) :
    ∃ a, dist a o = dist x o-h/2 ∧ dist x a = h/2 := by
  let r := dist x o
  have hr : 0 < r := (by positivity : 0 < h/2).trans hx
  let t := (h/2)/r
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 := (div_lt_one hr).mpr (by simpa [r] using hx)
  let a := o+(1-t) • (x-o)
  have h₁ : a-o = (1-t) • (x-o) := by unfold a; abel
  have h₂ : x-a = t • (x-o) := by unfold a; rw [sub_smul,one_smul]; abel
  have he : t*r = h/2 := div_mul_cancel₀ _ hr.ne'
  refine ⟨a,?_,?_⟩
  · rw [dist_eq_norm,h₁,norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ 1-t),
      ← dist_eq_norm]
    change (1-t)*r = r-h/2
    linarith
  · rw [dist_eq_norm,h₂,norm_smul,Real.norm_of_nonneg ht.le,← dist_eq_norm]
    exact he

theorem hit {S : Set (Vec d)} (hs : 0 < Barrier.hits z n S) :
    ∃ j : Fin n, z j ∈ S := by
  by_contra! he
  have hz : Barrier.hits z n S = 0 := Finset.sum_eq_zero fun j hj =>
    indicator_of_notMem (he ⟨j,Finset.mem_range.mp hj⟩) _
  linarith

theorem common {a x : Vec d} (hax : dist x a ≤ h/2) :
    ball a (h/4) ⊆ closedBall x h := by
  intro y hy
  rw [mem_ball] at hy
  rw [mem_closedBall]
  linarith only [hy,hax,dist_triangle y a x,dist_comm a x,dist_nonneg (x := x) (y := a)]

end NonLocalLib.Application.G8.PowerBarrier
