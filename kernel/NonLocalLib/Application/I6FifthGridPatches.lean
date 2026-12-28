module

public import NonLocalLib.Application.I6FifthSlab
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A purely geometric patch description for the horizontal mesh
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

/-- A path through cells sharing a common graph patch. At a step
one uses opposite inward directions on the two cells. -/
inductive DiskPath (K : ι → Reference.Chart d h) (P : Finset ι) (C : ℝ)
    (p : Plane d) (root : ι) : ℕ → ι → Prop where
  | stop (h : root ∈ P) : DiskPath K P C p root 0 root
  | step {i j : ι} {n : ℕ} (hi : i ∈ P) (hj : j ∈ P)
      (U : Sheet d) (D : U.Disk) (a : D.Inward p (K i) C) (b : D.Outward p (K j) C)
      (tail : DiskPath K P C p root n j) : DiskPath K P C p root (n+1) i

omit [Fintype ι] [DecidableEq ι] in
theorem DiskPath.chain {K : ι → Reference.Chart d h} {P : Finset ι}
    {p : Plane d} {root i : ι} {n : ℕ} (path : DiskPath K P C p root n i) :
    FaceChain K P C p root n i := by
  induction path with
  | stop h => exact .stop h
  | step hi hj _ _ a b _ ih => exact Sheet.Disk.extend_path hi hj a b ih

/-- Geometric input for a conforming physical grid. Cell formulas,
patch overlap and a bound on the length of each face path are explicit.
No interpolation functionals or estimates on these functionals are inputs. -/
structure GridPatches (d : ℕ) (h C : ℝ) (N : ℕ) (ι σ : Type*) [Fintype ι] [DecidableEq ι] where
  positive : 0 < h
  bound : 0 ≤ C
  K : ι → Reference.Chart d h
  vertex : σ → Plane d
  boundary : σ → Prop
  S : ∀ i, Shape (K i) C vertex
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

namespace GridPatches
variable (R : GridPatches d h C N ι σ)

def skeleton : Skeleton d h C N ι σ where
  positive := R.positive
  bound := R.bound
  K := R.K
  vertex := R.vertex
  boundary := R.boundary
  S := R.S
  patch := R.patch
  self := R.self
  overlap := R.overlap
  root := R.root
  incident := R.incident
  face := R.face
  dual j := (R.disk j).dualAt (R.vertex j) (R.inward j).plane
  fits j := (R.inward j).fits
  exterior := R.exterior
  path i j hj := by
    obtain ⟨n,hn,hp⟩ := R.path i j hj
    exact ⟨n,hn,hp.chain⟩

def board : Board d h C N ι σ := R.skeleton.board

-- claim: I6-t5-3@1
/-- Grid patches inherit the boundary selectors constructed on their skeleton. -/
theorem boundary_picks : BoundaryPicks R.board := R.skeleton.boundary_picks

#print axioms board
#print axioms boundary_picks

end GridPatches

end NonLocalLib.Application.I6.Graded.Fifth
