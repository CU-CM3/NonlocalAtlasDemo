module

public import NonLocalLib.Application.I6FifthPhysicalTrial
public import NonLocalLib.Application.I6FifthBoxState
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The bottom trace of the full graded tensor space
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
open Mesh Coordinates Cylinder
variable {H E F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base H F} {s Y γ : ℝ} {M : ℕ}


theorem product_trace (D : Slab B E s Y) (hg : 0 < γ) (hM : 0 < M) (U : Submodule ℝ F) :
    (D.product γ M U).map D.J.toLinearMap = U.map B.inc.toLinearMap := by
  ext x
  constructor
  · rintro ⟨_,⟨v,rfl⟩,rfl⟩
    let w := Slab.pad U M v
    have hz : w M = 0 := by simp [w,Slab.pad]
    exact ⟨w 0,by simp [w,Slab.pad,hM],(D.bottom hg hM w hz).symm⟩
  rintro ⟨u,hu,rfl⟩
  let w : ℕ → F := fun i => if i = 0 then u else 0
  have hz : w M = 0 := by simp [w,hM.ne']
  refine ⟨D.lift γ M w,D.product_contains hg hM U w hz ?_,?_⟩
  · intro i
    unfold w
    split
    · exact hu
    exact U.zero_mem
  change D.J (D.lift γ M w) = B.inc u
  rw [D.bottom hg hM w hz]
  simp [w]

#print axioms product_trace

end NonLocalLib.Application.I6.Graded.Fifth
