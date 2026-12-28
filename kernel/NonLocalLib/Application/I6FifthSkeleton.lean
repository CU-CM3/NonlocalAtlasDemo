module

public import NonLocalLib.Application.I6FifthFaceMoment
public import NonLocalLib.Application.I6FifthBoundary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Replacing abstract patch routes by geometric chains of shared faces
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
inductive FaceChain (K : ι → Reference.Chart d h) (P : Finset ι) (C : ℝ)
    (p : Plane d) (root : ι) : ℕ → ι → Prop where
  | stop (h : root ∈ P) : FaceChain K P C p root 0 root
  | step {i j : ι} {n : ℕ} (hi : i ∈ P) (hj : j ∈ P)
      (U : Sheet d) (D : U.Dual p) (a : Sheet.Fits D (K i) C) (b : Sheet.Fits D.reverse (K j) C)
      (tail : FaceChain K P C p root n j) : FaceChain K P C p root (n+1) i

omit [Fintype ι] [DecidableEq ι] in
theorem FaceChain.route {K : ι → Reference.Chart d h} {P : Finset ι}
    {p : Plane d} {root i : ι} {n : ℕ} (path : FaceChain K P C p root n i)
    (U : Sheet d) (D : U.Dual p) (hs : Sheet.Fits D (K root) C) :
    Route K P C p (U.select D.ψ) n i := by
  induction path with
  | stop h => exact .start h hs.moment fun f => (hs.eval f).symm
  | step hi hj _ _ a b _ ih => exact .next hi hj a.moment b.moment (a.matching b) ih

/-- Geometric input for a conforming physical grid. Cell formulas,
patch overlap and a bound on the length of each face path are explicit.
No interpolation functionals or estimates on these functionals are inputs. -/
structure Skeleton (d : ℕ) (h C : ℝ) (N : ℕ) (ι σ : Type*) [Fintype ι] [DecidableEq ι] where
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
  dual : ∀ j, (face j).Dual (vertex j)
  fits : ∀ j, Sheet.Fits (dual j) (K (root j)) C
  exterior : ∀ j, boundary j → (face j).patch ⊆ frontier (⋃ i, (K i).R.cell)
  path : ∀ i, ∀ j ∈ (S i).nodes, ∃ n ≤ N, FaceChain K (patch i) C (vertex j) (root j) n i

namespace Skeleton
variable (R : Skeleton d h C N ι σ)

def board : Board d h C N ι σ where
  positive := R.positive
  bound := R.bound
  K := R.K
  vertex := R.vertex
  boundary := R.boundary
  S := R.S
  patch := R.patch
  self := R.self
  overlap := R.overlap
  pick j := (R.face j).select (R.dual j).ψ
  reach i j hj := by
    obtain ⟨n,hn,hp⟩ := R.path i j hj
    exact ⟨n,hn,hp.route _ _ (R.fits j)⟩

-- claim: I6-t5-3@1
/-- Boundary picks read only the actual exterior patches, so their
action on every compact interior test vanishes. -/
theorem boundary_picks : BoundaryPicks R.board :=
  fun j hj => ⟨⟨R.root j,R.incident j⟩,fun f hf =>
    (R.face j).boundary_select (R.exterior j hj) f hf⟩

#print axioms board
#print axioms boundary_picks

end Skeleton

end NonLocalLib.Application.I6.Graded.Fifth
