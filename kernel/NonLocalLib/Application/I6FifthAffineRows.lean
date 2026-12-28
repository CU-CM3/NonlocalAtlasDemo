module

public import NonLocalLib.Application.I6FifthLinearCell
public import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructing affine interpolation rows from the actual vertices
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
open scoped Classical
variable {d : ℕ} {h C : ℝ} {K : Reference.Chart d h} {σ : Type*} {v : σ → Plane d}

open InnerProductSpace
namespace LinearCell

def dualGradient (f : Plane d →ᵃ[ℝ] ℝ) :=
  (toDual ℝ (Plane d)).symm f.linear.toContinuousLinearMap

theorem row (f : Plane d →ᵃ[ℝ] ℝ) (x : Plane d) :
    linearEval (f 0) (dualGradient f) x = f x := by
  have hg : innerSL ℝ (dualGradient f) = f.linear.toContinuousLinearMap :=
    (toDual ℝ (Plane d)).apply_symm_apply _
  have he : ⟪dualGradient f,x⟫ = f.linear x :=
    congrArg (fun l : Plane d →L[ℝ] ℝ => l x) hg
  rw [linearEval,he,add_comm]
  simpa only [vadd_eq_add,add_zero] using (f.map_vadd 0 x).symm

def coordinate {P : Finset σ} (B : AffineBasis (↥P) ℝ (Plane d)) (j : σ) :
    Plane d →ᵃ[ℝ] ℝ :=
  if h : j ∈ P then B.coord ⟨j,h⟩ else 0

theorem evaluate {P : Finset σ} (B : AffineBasis (↥P) ℝ (Plane d))
    (hb : ∀ j : ↥P, B j = v j) {i j : σ} (hi : i ∈ P) (hj : j ∈ P) :
    coordinate B i (v j) = if j = i then 1 else 0 := by
  rw [coordinate,dite_eq_left hi,← hb ⟨j,hj⟩,B.coord_apply]
  simp [eq_comm]

#print axioms row
#print axioms evaluate

end LinearCell

end NonLocalLib.Application.I6.Graded.Fifth
