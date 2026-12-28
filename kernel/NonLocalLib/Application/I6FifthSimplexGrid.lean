module

public import NonLocalLib.Application.I6FifthLinearProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A simplicial mesh with common faces and Dirichlet boundary vertices
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
open scoped Classical

/-- The face-to-face conditions only refer to convex hulls of vertices,
not to values or regularity of any shape functions. -/
structure SimplexGrid (d : ℕ) (h C : ℝ) (N : ℕ) (ι σ : Type*) [Fintype ι] [DecidableEq ι] where
  positive : 0 < h
  bound : 0 ≤ C
  K : ι → Reference.Chart d h
  vertex : σ → Plane d
  boundary : σ → Prop
  S : ∀ i, LinearCell (K i) C vertex
  patch : ι → Finset ι
  self : ∀ i, i ∈ patch i
  overlap : ∀ j, ((Finset.univ.filter (fun i => j ∈ patch i)).card:ℝ) ≤ C
  root : σ → ι
  incident : ∀ j, j ∈ (S (root j)).nodes
  face : σ → Sheet d
  disk : ∀ j, (face j).Disk
  inward : ∀ j, (disk j).Inward (vertex j) (K (root j)) C
  exterior : ∀ j, boundary j → (face j).patch ⊆ frontier (⋃ i, (K i).R.cell)
  path : ∀ i, ∀ j ∈ (S i).nodes, ∃ n ≤ N, DiskPath K (patch i) C (vertex j) (root j) n i
  shared : ∀ i k, (K i).R.cell ∩ (K k).R.cell ⊆
    convexHull ℝ (vertex '' {j | j ∈ (S i).nodes ∧ j ∈ (S k).nodes})
  boundary_cells : ∀ i, (K i).R.cell ∩ frontier (⋃ k, (K k).R.cell) ⊆
    convexHull ℝ (vertex '' {j | j ∈ (S i).nodes ∧ boundary j})
  boundary_vertices : ∀ j, boundary j → vertex j ∈ frontier (⋃ i, (K i).R.cell)

namespace SimplexGrid
variable (R : SimplexGrid d h C N ι σ)

def patches : GridPatches d h C N ι σ where
  positive := R.positive
  bound := R.bound
  K := R.K
  vertex := R.vertex
  boundary := R.boundary
  S i := (R.S i).shape
  patch := R.patch
  self := R.self
  overlap := R.overlap
  root := R.root
  incident := R.incident
  face := R.face
  disk := R.disk
  inward := R.inward
  exterior := R.exterior
  path := R.path

def board : Board d h C N ι σ := R.patches.board

theorem shape (i : ι) : R.board.S i = (R.S i).shape := rfl

theorem vertex_mem (i : ι) {j : σ} (hj : j ∈ (R.S i).nodes) : R.vertex j ∈ piece R.board i := by
  change R.vertex j ∈ (R.K i).R.cell
  rw [(R.S i).hull]
  exact subset_convexHull ℝ _ (mem_image_of_mem _ hj)

#print axioms patches

end SimplexGrid

end NonLocalLib.Application.I6.Graded.Fifth
