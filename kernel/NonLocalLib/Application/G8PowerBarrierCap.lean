module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierSign
public import NonLocalLib.Application.G8BarrierResults
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · labels and the finite cap on the interaction neighborhood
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

structure Shell (o x : Vec d) (r h p R : ℝ) : Prop where
  center : dist x o = r
  lower : 0 < r
  upper : r ≤ R/4
  small : h/r ≤ 1/16
  free : 2*p*h ≤ r

variable (H : Local L i γ f R p α b F D) (W : Shell (L i) x r h p R)

include H W in
theorem separated (hy : dist y x < 2*h) :
    y ∈ ball (L i) R \ range L ∧ p*h ≤ dist y (L i) ∧ 0 < dist y (L i) := by
  have ht := (div_le_iff₀ W.lower).mp W.small
  have hy' : y ∈ ball (L i) R := mem_ball.mpr (by
    linarith only [dist_triangle y x (L i),W.center,W.lower,W.upper,hy,ht])
  have hb : r/2 ≤ dist y (L i) := by
    linarith only [dist_triangle x y (L i),dist_comm y x,W.center,hy,ht,W.lower]
  have hp : 0 < dist y (L i) := by linarith [W.lower]
  refine ⟨⟨hy',fun h => ?_⟩,by linarith [W.free],hp⟩
  rw [H.isolated _ ⟨hy',h⟩,dist_self] at hp
  exact (lt_irrefl _ hp)

include H W in
theorem cap [Fintype ι] (hh : 0 < h) (hz : ENNReal.ofReal (1+h^(-α)) ≤ ζ)
    (hy : dist y x < 2*h) :
    weighted (L i) p r α y = (r/p)^α * (capped L γ ζ y).toReal := by
  obtain ⟨hm,hb,hp⟩ := separated H W hy
  have hq := H.scale
  have hr := W.lower
  have ha : 1+(p/dist y (L i))^α ≤ 1+h^(-α) := by
    rw [Real.rpow_neg hh.le,← Real.inv_rpow hh.le,← one_div h]
    exact add_le_add_right (Real.rpow_le_rpow (by positivity)
      ((div_le_div_iff₀ hp hh).mpr (by linarith only [hb])) H.exponent) _
  rw [capped,ite_eq_right hm.2,H.weight _ hm,min_eq_left
    ((ENNReal.ofReal_le_ofReal ha).trans hz),ENNReal.toReal_ofReal (by positivity),
    weighted,power,mul_add,mul_one,← Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_neg (by positivity),← Real.inv_rpow (by positivity)]
  congr 2
  field_simp

end NonLocalLib.Application.G8.PowerBarrier
