module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8BarrierResults
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · row comparison for the actual symmetric equation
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

variable {w : Vec d → ℝ≥0∞} [Fintype ι]

def edge (η : ℝ → ℝ) (h : ℝ) (w : Vec d → ℝ≥0∞) (x y : Vec d) :=
  ((w x).toReal + (w y).toReal)*η (dist y x / h)

def row (z : ℕ → Vec d) (L : ι → Vec d) (n : ℕ) (η : ℝ → ℝ)
    (h : ℝ) (w : Vec d → ℝ≥0∞) (u : Vec d → ℝ) (x : Vec d) :=
  ∑ j : Fin n ⊕ ι, edge η h w x (node z L n j) * (u (node z L n j)-u x)

theorem comparison (hη : Radial η B) (hh : 0 < h) (hu : Barrier.solves z L g n η h w u)
    (j : Fin n ⊕ ι) (hj : node z L n j ∉ range L)
    {v : Vec d → ℝ} (hv : row z L n η h w v (node z L n j) < 0)
    (m : ℝ) (hK : 0 < K) :
    ¬ ∀ k : Fin n ⊕ ι, m * u (node z L n k) - K*v (node z L n k) ≤
      m * u (node z L n j) - K*v (node z L n j) := by
  intro hmax
  let x := node z L n j
  have hz : row z L n η h w u x = 0 := hu.2 j hj
  have hle : m * row z L n η h w u x ≤ K * row z L n η h w v x := by
    rw [row,row,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    let y := node z L n k
    have he : 0 ≤ edge η h w x y := mul_nonneg (by positivity)
      (hη.bound _ (show 0 ≤ dist y x/h by positivity)).1
    have hd : m*(u y-u x) ≤ K*(v y-v x) := by
      dsimp only [x,y]
      linarith only [hmax k]
    rw [mul_left_comm m,mul_left_comm K]
    exact mul_le_mul_of_nonneg_left hd he
  rw [hz,mul_zero] at hle
  exact (mul_neg_of_pos_of_neg hK hv).not_ge hle

def radial (o : Vec d) (β : ℝ) (y : Vec d) := dist y o ^ β

end NonLocalLib.Application.G8.PowerBarrier
