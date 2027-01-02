module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierCap
public import NonLocalLib.Application.G8PowerBarrierOperator
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · transferring the strict sign to a row including the labeled nodes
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

def draws (z : ℕ → Vec d) (n : ℕ) := fun j : Fin n => z j

theorem annulus (H : Local L i γ f R p α b F D) (W : Shell (L i) x r h p R)
    (hh : 0 < h) (hη : Radial η B) (hz : ENNReal.ofReal (1+h^(-α)) ≤ ζ)
    (hn : 0 < n)
    (he : Debias.graph (draws z n) η h (weighted (L i) p r α) (power (L i) r β) x < 0) :
    row z L n η h (capped L γ ζ) (radial (L i) β) x < 0 := by
  let w := capped L γ ζ
  have hr := W.lower
  have hp := H.scale
  let t := (r/p)^α / (2*n*h^(d+2)*r^β)
  have ht : 0 < t := by unfold t; positivity
  have hy (y : Vec d) : power (L i) r β y = radial (L i) β y/r^β :=
    Real.div_rpow dist_nonneg hr.le β
  have hoff (y : Vec d) (hc : ¬ dist y x < 2*h) : η (dist y x/h) = 0 :=
    hη.cutoff _ ((le_div_iff₀ hh).mpr (le_of_not_gt hc))
  have hold : ∑ j : ι, edge η h w x (L j) * (radial (L i) β (L j)-radial (L i) β x) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hl : ¬ dist (L j) x < 2*h := fun hs => (separated H W hs).1.2 ⟨j,rfl⟩
    rw [edge,hoff _ hl,mul_zero,zero_mul]
  have hq : Debias.graph (draws z n) η h (weighted (L i) p r α) (power (L i) r β) x =
      t * row z L n η h w (radial (L i) β) x := by
    rw [Debias.graph,row,Fintype.sum_sum_type]
    dsimp only [node,Sum.elim_inl,Sum.elim_inr,draws]
    rw [hold,add_zero,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Barrier.coeffAt,edge]
    by_cases hj : dist (z j) x < 2*h
    · rw [cap H W hh hz hj,cap H W hh hz (by rw [dist_self]; positivity),hy,hy]
      unfold t w
      ring
    · simp [hoff _ hj]
  rw [hq] at he
  exact neg_of_mul_neg_right he ht.le

end NonLocalLib.Application.G8.PowerBarrier
