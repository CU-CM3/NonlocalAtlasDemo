module

public import NonLocalLib.Application.H7SideMidpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The primitive of the projected derivative is the conforming trial function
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
open NonLocalLib.Kernel.Optimality
open NonLocalLib.Application.I6.Graded.Cylinder

namespace Uniform
variable (G : Uniform ι h) (A : Reading L T e)

def Trial (V : Submodule ℝ X) := ∀ v, v ∈ V ↔ A.J (L.d v) ∈ G.flat

omit [CompleteSpace H] [Fintype ι] [DecidableEq ι] in
theorem one_mem : A.J e ∈ G.flat := by
  intro j
  exact ⟨1,ae_restrict_of_ae A.one⟩

omit [CompleteSpace H] in
theorem interpolate (D : Ends L T e) (hv : G.Trial A V) (u : X) :
    ∃ v ∈ V, L.d (u-v) = G.rest A (L.d u) := by
  let w := L.d u - G.rest A (L.d u)
  have he : A.J w = G.mean (A.J (L.d u)) := by
    rw [show w = L.d u - G.rest A (L.d u) from rfl,map_sub,G.read_rest,sub_sub_cancel]
  have hz : ⟪w,e⟫ = 0 := by
    rw [← A.J.inner_map_map,he]
    have h := Submodule.starProjection_inner_eq_zero (A.J (L.d u)) (A.J e) (G.one_mem A)
    rw [inner_sub_left,A.J.inner_map_map,D.zero,zero_sub,neg_eq_zero] at h
    exact h
  obtain ⟨v,hv'⟩ := D.lift w hz
  refine ⟨v,(hv v).mpr ?_,?_⟩
  · rw [hv',he]
    exact G.mean_mem _
  rw [map_sub,hv']
  exact sub_sub_cancel _ _

def grid (D : Ends L T e) (hv : G.Trial A V) : Grid L T V h where
  size := G.size
  rest := G.rest A
  stable := G.stable A
  symmetric := G.symmetric A
  localize := fun u _ => G.immediate A u
  backward := fun u _ => G.reflected A u
  interpolate := G.interpolate A D hv
  slope v h := G.slope A ((hv v).mp h)
  cell v h := G.cell A ((hv v).mp h)

#print axioms grid

end Uniform

end UnitGrid

end NonLocalLib.Application.H7.OneSided
