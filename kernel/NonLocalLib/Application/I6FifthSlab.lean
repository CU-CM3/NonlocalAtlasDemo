module

public import NonLocalLib.Application.I6FifthAspect
public import NonLocalLib.Application.I6FifthSkeleton
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One- and two-sided face patches with uniform aspect ratios
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d : ℕ}
namespace Sheet.Disk
variable {U : Sheet d} (D : Disk U)

variable {p : Plane d} {C h : ℝ} {K : Reference.Chart d h}

/-- An inward face patch and a compact slab in a physical cell. -/
structure Inward (D : Disk U) (p : Plane d) (K : Reference.Chart d h) (C : ℝ) : Prop where
  ratios : D.Aspect p K C
  plane : U.level p = 0
  tube : U.tube 1 ⊆ K.R.cell
  level : ∀ x ∈ K.R.cell, 0 ≤ U.level x

/-- The same patch seen from the adjacent cell. -/
structure Outward (D : Disk U) (p : Plane d) (K : Reference.Chart d h) (C : ℝ) : Prop where
  ratios : D.Aspect p K C
  tube : U.reverse.tube 1 ⊆ K.R.cell
  level : ∀ x ∈ K.R.cell, U.level x ≤ 0

variable {D}

theorem Inward.fits (a : D.Inward p K C) : Fits (D.dualAt p a.plane) K C :=
  ⟨a.ratios.loc,a.tube,a.level,a.ratios.small,D.scale a.plane a.ratios⟩

theorem Outward.fits (b : D.Outward p K C) (hp : U.level p = 0) :
    Fits (D.dualAt p hp).reverse K C where
  loc := b.ratios.loc
  tube := b.tube
  level x hx := neg_nonneg.mpr (b.level x hx)
  small := by simpa [Sheet.reverse] using b.ratios.small
  scale := D.scale hp b.ratios

-- claim: I6-t5-3@1
/-- Extend a chain in the patch across the face shared by two fitted half-slabs. -/
theorem extend_path {ι : Type*} {K : ι → Reference.Chart d h} {P : Finset ι}
    {root i j : ι} {n : ℕ} (hi : i ∈ P) (hj : j ∈ P)
    (a : D.Inward p (K i) C) (b : D.Outward p (K j) C)
    (tail : FaceChain K P C p root n j) : FaceChain K P C p root (n+1) i :=
  .step hi hj U _ a.fits (b.fits a.plane) tail

#print axioms extend_path

end Sheet.Disk

end NonLocalLib.Application.I6.Graded.Fifth
