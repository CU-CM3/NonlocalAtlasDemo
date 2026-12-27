module

public import NonLocalLib.Application.N4MeshControl
public import Mathlib.Analysis.Convex.Measure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An inball contraction for convex cells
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


def layer (K : Set E) (z : E) := K \ (fun x => z+x) ⁻¹' K

/-- The part of a convex cell that stays in it under translation contains
a copy contracted towards an inball centre. -/
theorem contract (hc : Convex ℝ K) (hr : 0 < r) (hin : closedBall a r ⊆ K)
    (hz : ‖z‖ ≤ r) :
    (AffineMap.homothety a (1-‖z‖/r)) '' K ⊆ K ∩ (fun x => z+x) ⁻¹' K := by
  rintro _ ⟨x,hx,rfl⟩
  have ha : a ∈ K := hin (mem_closedBall_self hr.le)
  have eq : AffineMap.homothety a (1-‖z‖/r) x =
      (1-‖z‖/r) • x + (‖z‖/r) • a := by
    rw [AffineMap.homothety_apply,vsub_eq_sub,vadd_eq_add,smul_sub,sub_smul,one_smul,
      sub_smul,one_smul]
    abel
  have ht := div_nonneg (norm_nonneg z) hr.le
  have ht' := sub_nonneg.mpr ((div_le_one hr).mpr hz)
  have h := hc hx ha ht' ht (sub_add_cancel _ _)
  rw [eq]
  refine ⟨h,?_⟩
  change z+_ ∈ K
  by_cases he : z = 0
  · simpa [he] using h
  let w := (r/‖z‖) • z
  have hz' := norm_pos_iff.mpr he
  have hw : w+a ∈ K := by
    apply hin
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_right]
    unfold w
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ r/‖z‖),div_mul_cancel₀ _ hz'.ne']
  have he' : (‖z‖/r) • w = z := by
    unfold w
    rw [smul_smul,div_mul_div_cancel₀ hr.ne',div_self hz'.ne',one_smul]
  have hi := hc hx hw ht' ht (sub_add_cancel _ _)
  rw [smul_add,he',add_left_comm] at hi
  exact hi

end NonLocalLib.Application.N4.Conforming
