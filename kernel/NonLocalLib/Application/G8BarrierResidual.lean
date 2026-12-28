module

public import NonLocalLib.Application.G8BarrierDistance
public import NonLocalLib.Application.G8BarrierDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative form of the graph Taylor remainder in (67)
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Barrier
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open Voids
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : ℕ → E} {η : ℝ → ℝ} {γ f : E → ℝ} {d n : ℕ} {x y : E}
    {r b A M : ℝ}

variable {p q : E → ℝ}

variable {Γ : Set E} {α a : ℝ}

theorem edge_error (hjet : Jet x f p q r b) (hη : Profile η)
    (hr : 0 < r) (hx : 2*r < infDist x Γ) (ha : 0 < a) (hα : 0 ≤ α) (y : E) :
    |coeffAt n d η r (singular Γ a α) x y *
      ((f y-f x) - correction p q x y)| ≤
      (closedBall x (2*r)).indicator (fun _ => 1 : E → ℝ) y *
        (envelope Γ a α r x*η 0/(n*r^(d+2)) * (b*(2*r)^3)) := by
  by_cases he : y ∈ closedBall x (2*r)
  · rw [indicator_of_mem he,one_mul,abs_mul]
    have hx' := weight_range ha hα hx (show dist x x ≤ 2*r by rw [dist_self]; positivity)
    have hy := weight_range ha hα hx (mem_closedBall.mp he)
    have hm := edge_range (n := n) (d := d) hη hr hx' hy
    exact mul_le_mul hm (increment hjet (mem_closedBall.mp he))
      (abs_nonneg _) ((abs_nonneg _).trans hm)
  rw [indicator_of_notMem he,cutoff hη hr (lt_of_not_ge (mt mem_closedBall.mpr he)),
    zero_mul,abs_zero,zero_mul]

theorem sum_error (hjet : Jet x f p q r b) (hη : Profile η)
    (hr : 0 < r) (hx : 2*r < infDist x Γ) (ha : 0 < a) (hα : 0 ≤ α) :
    |op z n d η r (singular Γ a α) f x - expansion z n d η r (singular Γ a α) p q x| ≤
      hits z n (closedBall x (2*r)) *
        (envelope Γ a α r x*η 0/(n*r^(d+2)) * (b*(2*r)^3)) := by
  rw [op,expansion,← Finset.sum_sub_distrib,hits,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub]
  exact edge_error hjet hη hr hx ha hα (z i)

end NonLocalLib.Application.G8.Barrier
