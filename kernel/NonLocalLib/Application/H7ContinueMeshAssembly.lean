module

public import NonLocalLib.Application.H7ContinueMeshMiranda
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Assembling the actual nodal P1 interpolant
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ} {κ h C t r : ℝ}

structure Triangulation (R : Polytope d) (κ h : ℝ) where
  size : ℕ
  elem : Fin size → Element d κ h
  cover : (⋃ i, (elem i).cell) = R.body
  disjoint : Pairwise (fun i j => AEDisjoint volume (elem i).cell (elem j).cell)
  nodes : Finset (Plane d)
  contains : ∀ i j, (elem i).vertex j ∈ nodes

variable {R : Polytope d}

theorem Triangulation.add_load (L : Triangulation R κ h) (f : DirichletTest R) :
    ∑ i, (L.elem i).load f.toJet = ∫ x in R.body, (f.laplace x)^2 := by
  rw [← f.miranda,← L.cover]
  have hi : IntegrableOn (fun x => hsSquare (f.second x)) (⋃ i, (L.elem i).cell) := by
    rw [L.cover]
    exact f.hs_cont.continuousOn.integrableOn_compact R.compact
  rw [integral_iUnion_ae (fun i => (L.elem i).compact.measurableSet.nullMeasurableSet)
    L.disjoint hi,tsum_fintype]
  rfl

theorem Triangulation.total (L : Triangulation R κ h) (f : DirichletTest R)
    (hd : d ≤ 3) (hh : 0 < h) :
    (∑ i, ∫ x in (L.elem i).cell, ‖(L.elem i).slope f.toJet - f.grad x‖^2) ≤
      (shapeCost d κ * h)^2 * ∫ x in R.body, (f.laplace x)^2 := by
  rw [← L.add_load,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (L.elem i).local_estimate f.toJet hd hh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped Classical

/-- Gradients of the nodal P1 functions on each simplex. A boundary
node has zero trial function, since all the data there vanish. -/
structure Nodal (L : Triangulation R κ h) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  hat : Plane d → E
  slope : Fin L.size → E →ₗ[ℝ] Plane d
  basis : ∀ i p, slope i (hat p) =
    ∑ j, if (L.elem i).vertex j = p ∧ p ∉ frontier R.body then (L.elem i).B j else 0

variable {L : Triangulation R κ h}

def Nodal.interpolate (b : Nodal L E) (f : DirichletTest R) :=
  ∑ p ∈ L.nodes, f.value p • b.hat p

theorem Nodal.on_cell (b : Nodal L E) (f : DirichletTest R) (i : Fin L.size) :
    b.slope i (b.interpolate f) = (L.elem i).slope f.toJet := by
  classical
  rw [interpolate,map_sum]
  simp_rw [map_smul,b.basis,Finset.smul_sum]
  rw [Finset.sum_comm,Element.slope]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single_of_mem _ (L.contains i j)]
  · by_cases h : (L.elem i).vertex j ∈ frontier R.body
    · simp [h,f.zero _ h]
    simp [h]
  intro p _ hp
  simp [Ne.symm hp]

#print axioms Nodal.on_cell
#print axioms Triangulation.total

end NonLocalLib.Application.H7Continue
