module

public import NonLocalLib.Application.H7SideBoundary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The sharp inverse estimate on equal cells of the unit interval

Inputs are the two oriented derivative and translation representations, the zero-mean
lifting, the form norm/coercivity bounds, the weak equations and the ordinary P1 trial
spaces in each coordinate. No elliptic error, solution regularity or fractional mesh
estimates are supplied. The scalar bound depends on none of the mesh data.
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
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a₀ b₀ x y : ℝ}
namespace UnitGrid

def ceiling (s c F B : ℝ) := max B (|c| * (s/(1-s)) * F)

omit [CompleteSpace H] in
theorem enlarge (J : Bounds a i B) (s c F : ℝ) : Bounds a i (ceiling s c F B) where
  one := J.one.trans (le_max_left _ _)
  incl u := (J.incl u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  lower u := by
    have h : 0 ≤ a u u := nonneg_of_mul_nonneg_right
      ((sq_nonneg _).trans (J.lower u)) (zero_lt_one.trans_le J.one)
    exact (J.lower u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h)
  upper u v := (J.upper u v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) (norm_nonneg _))

def uniformCost (s c F B : ℝ) := spatialCost s c F (ceiling s c F B)

theorem inverse_error (hs : s ∈ Ioo (3/4:ℝ) 1)
    (O : Oriented a L Rgt s c F) (hc : 0 < c) (hf : 0 ≤ F) (J : Bounds a i B)
    (A : Reading L Rgt e) (A' : Reading Rgt L e)
    (sign : ∀ u, Rgt.d u = - L.d u)
    (lift : ∀ v, ⟪v,e⟫ = 0 → ∃ u, L.d u = v)
    (G G' : Uniform ι h) (trial : G.Trial A V) (dual : G'.Trial A' V)
    (P : Response a i V) (Q : Response a.flip i V) (hd : δ ≤ 1/2) :
    Estimate P (uniformCost s c F B * h^(2*s-1+δ)) := by
  have hp : 2*s-1 ∈ Ioo (1/2:ℝ) 1 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  obtain ⟨k,hk⟩ := A.edge hp
  obtain ⟨l,hl⟩ := A'.edge hp
  have ends := A.boundary O.paired sign lift
  exact elliptic O hc hf (enlarge J s c F) (le_max_right _ _) ends hk hl
    (G.grid A ends trial) (G'.grid A' ends.reverse dual) P Q hd

#print axioms inverse_error

end UnitGrid

end NonLocalLib.Application.H7.OneSided
