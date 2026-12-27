module

public import NonLocalLib.Application.H7SideTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A mesh-uniform inverse error for a one-sided form and its transpose

The two choices of the grid are opposite orientations of the same cell partition.
The constant has no dependence on h, the forcing or the mesh dimension. A realization
of the interval data and the fractional form is separate from this implication.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
    {B R W h β δ s α : ℝ} {m : X →ₗ[ℝ] X}
variable [CompleteSpace H] {t p q : ℝ}
variable {L : Direction i m} {Rgt : Direction i (LinearMap.id-m)} {c F : ℝ}
variable {n : X →ₗ[ℝ] X} {T : Direction i n} {P : Response a i V} {e k : H}
open Slide
open Direction Power
variable {r z : ℝ}

def spatialCost (s c F B : ℝ) := cost B (Grid.factor s c F B)

theorem spatialCost_nn (hs : s ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hf : 0 ≤ F) (hb : 0 ≤ B) :
    0 ≤ spatialCost s c F B :=
  cost_nonneg hb (Grid.factor_nn hs hc hf hb)

theorem elliptic {l : H} (O : Oriented a L Rgt s c F) (hc : 0 < c) (hf : 0 ≤ F)
    (J : Bounds a i B) (big : |c| * (s/(1-s)) * F ≤ B)
    (D : Ends L Rgt e) (Z : Power L e k (2*s-1)) (Z' : Power Rgt e l (2*s-1))
    (G : Grid L Rgt V h) (G' : Grid Rgt L V h)
    (P : Response a i V) (Q : Response a.flip i V) (hd : δ ≤ 1/2) :
    Estimate P (spatialCost s c F B * h^(2*s-1+δ)) := by
  have h₁ := G.accuracy O.weak hc D Z J hf P
  have h₂ := G'.accuracy O.weak.reverse hc D.reverse Z' J.flip hf Q
  apply rate (β:=2*s) (D:=Q) J _ _ (O.commutator hf big)
    (Grid.factor_nn O.order hc hf J.nonneg) G.size (by linarith [Z.order.1]) hd
  · rw [show 2*s/2 = s by ring]
    exact h₁
  rw [show 2*s/2 = s by ring]
  exact h₂

#print axioms elliptic

end NonLocalLib.Application.H7.OneSided
