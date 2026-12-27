module

public import NonLocalLib.Application.F5ScaleHistory
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From successive strips to cancellation at every outer radius
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.FlatScale
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q : Space n} {i j k m : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "π₂" => Measure.prod vol vol

variable {L B : ℝ}


def coeff (L δ α : ℝ) := 2*L*(4:ℝ)^(1+α)/δ

def allowance (L δ α r d : ℝ) := coeff L δ α * d / r^(1+α)

theorem coeff_pos (hL : 2 ≤ L) (hδ : 0 < δ) (α : ℝ) : 0 < coeff L δ α := by
  have : 0 < L := by linarith
  unfold coeff
  positivity

theorem size_eq (hδ : 0 < δ) (hr : 0 < r) (ht : 0 < t) (L α d : ℝ) :
    δ*(allowance L δ α r d * t^(1+α)) = 2 * size L α r d (4*t) := by
  rw [size,Real.div_rpow (by positivity) hr.le,Real.mul_rpow (by norm_num) ht.le]
  unfold allowance coeff
  field_simp

theorem from_history (sep : Separation n s δ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (ho : MeasurableSet Ω) (he : MeasurableSet E) (hm : Minimal s Ω E) (hc : Clean E)
    (hq : q ∈ edge E) (hr : 0 < r) (hd : 0 < d) (hL : 2 ≤ L)
    (hx : dist q x ≤ r/8) (past : History Ω E x α L r d) :
    Annuli E q (r/4) (allowance L δ α r d) α := by
  intro u hu
  have up : 0 < u := by linarith
  obtain ⟨f,hf,c,h₁,h₂⟩ := past (4*u) (by linarith)
  have hp := coeff_pos hL hδ α
  have hh : 0 < allowance L δ α r d := by unfold allowance; positivity
  refine ⟨f,hf,paired sep hδ hδ' ho he hm hc hq hf (by positivity) (by positivity) ?_⟩
  intro h₃
  have eq := size_eq hδ hr up L α d
  have hs : ball q (2*u) ⊆ ball x (4*u) := by
    intro y hy
    exact mem_ball.mpr (by linarith [dist_triangle y q x,mem_ball.mp hy])
  refine ⟨hs.trans (h₂.resolve_right ?_),?_⟩
  · have hh' := mul_le_of_le_one_left (by positivity :
        0 ≤ allowance L δ α r d * u^(1+α)) hδ'
    linarith
  intro y hy ht
  have hq' := abs_le.mp (h₁ _ hq (by linarith))
  have hy' := abs_le.mp (h₁ _ hy (hs ht))
  rw [eq,abs_le]
  constructor <;> linarith

#print axioms from_history

end NonLocalLib.Application.F5.FlatScale
