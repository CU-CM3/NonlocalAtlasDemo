module

public import NonLocalLib.Application.N4MeshLayer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shape-regular conforming grids and their nodal data
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N4.Conforming
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s p L A B h C R r t ε : ℝ} {u v f g : E → ℝ} {Ω K : Set E} {x y z a : E}


/-- Linear part of an affine scalar function on a cell. -/
def OnCell (K : Set E) (u : E → ℝ) : Prop :=
  ∃ T : E →ₗ[ℝ] ℝ, ∀ x ∈ K, ∀ y ∈ K, u x-u y = T (x-y)

/-- Standard geometric data of a regular triangulation. The cell scale w
lies between the diameter and h. The inball radius may vary freely, provided
w ≤ Rr with R fixed across the family. The global nodal coordinates on the
closed cells are the compatible barycentric coordinates of the triangulation.
The argument also applies to convex cells with such coordinates. -/
structure Grid (Ω : Set E) (R h : ℝ) where
  cells : Finset (Set E)
  center : Set E → E
  w : Set E → ℝ
  r : Set E → ℝ
  closed : ∀ K ∈ cells, IsClosed K
  convex : ∀ K ∈ cells, Convex ℝ K
  cover : ∀ x ∈ Ω, ∃ K ∈ cells, x ∈ K
  inside : ∀ K ∈ cells, interior K ⊆ Ω
  disjoint : (cells : Set (Set E)).PairwiseDisjoint interior
  radius : ∀ K ∈ cells, 0 < r K
  ball : ∀ K ∈ cells, closedBall (center K) (r K) ⊆ interior K
  diam : ∀ K ∈ cells, ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ w K
  regular : ∀ K ∈ cells, w K ≤ R*r K
  fine : ∀ K ∈ cells, w K ≤ h
  nodes : Finset E
  coord : E → E → ℝ
  affine : ∀ K ∈ cells, ∀ a ∈ nodes, OnCell K (coord a)
  local_nodes : ∀ K ∈ cells, ∀ x ∈ K, ∀ a ∈ nodes, coord a x ≠ 0 → a ∈ K
  nonneg : ∀ K ∈ cells, ∀ x ∈ K, ∀ a ∈ nodes, 0 ≤ coord a x
  unity : ∀ K ∈ cells, ∀ x ∈ K, ∑ a ∈ nodes, coord a x = 1

namespace Grid

variable (M : Grid Ω R h)

/-- Cells impose polynomial restrictions up to faces, a null set for volume. -/
def P0 (u : E → ℝ) : Prop :=
  (∀ x ∉ Ω, u x = 0) ∧ ∀ K ∈ M.cells, ∃ c, ∀ x ∈ interior K, u x = c

def P1 (u : E → ℝ) : Prop :=
  (∀ x ∉ Ω, u x = 0) ∧ Continuous u ∧ ∀ K ∈ M.cells, OnCell K u

theorem center_in (hK : K ∈ M.cells) : M.center K ∈ K :=
  interior_subset (M.ball K hK (mem_closedBall_self (M.radius K hK).le))

theorem width (hK : K ∈ M.cells) : 0 ≤ M.w K :=
  dist_nonneg.trans (M.diam K hK _ (M.center_in hK) _ (M.center_in hK))

theorem inside_all : (⋃ K ∈ M.cells, interior K) ⊆ Ω :=
  iUnion₂_subset M.inside

end Grid

end NonLocalLib.Application.N4.Conforming
