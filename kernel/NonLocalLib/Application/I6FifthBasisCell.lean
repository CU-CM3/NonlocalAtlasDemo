module

public import NonLocalLib.Application.I6FifthAffineRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simplex interpolation data directly from an affine basis
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
open scoped Classical
variable {d : ℕ} {h C : ℝ} {K : Reference.Chart d h} {σ : Type*} {v : σ → Plane d}

namespace LinearCell

/-- The nodal interpolation matrix is built from an affine basis
of the vertices. The cell size condition is an inscribed ball. -/
def ofBasis (P : Finset σ) (B : AffineBasis (↥P) ℝ (Plane d))
    (hb : ∀ j : ↥P, B j = v j) (hs : (P.card:ℝ) ≤ C) (hc : 1 ≤ C) (hh : 0 < h)
    (hr : ∃ z : Plane d, closedBall z (h/C) ⊆ K.R.cell)
    (hf : K.R.cell = convexHull ℝ (v '' (P : Set σ)))
    (hl : EqOn K.loc id K.R.cell) : LinearCell K C v where
  nodes := P
  size := hs
  large := hc
  positive := hh
  radius := hr
  hull := hf
  loc := hl
  a i := coordinate B i 0
  g i := dualGradient (coordinate B i)
  values i hi j hj := (row (coordinate B i) (v j)).trans (evaluate B hb hi hj)

#print axioms ofBasis

end LinearCell

end NonLocalLib.Application.I6.Graded.Fifth
