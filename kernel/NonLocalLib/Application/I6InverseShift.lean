module
public import NonLocalLib.Application.I6ChamberMatrix
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · An inverse for the shifted change of right-hand side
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
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}

theorem relative_onto {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (f : H → H) {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (ht : b < 1)
    (gap : ∀ x y, ‖(x-y) - c • (f x - f y)‖ ≤ b * ‖x-y‖) : Function.Surjective f := by
  intro z
  let P := fun x => x - c • (f x - z)
  have hp : ContractingWith ⟨b,hb⟩ P := by
    refine ⟨ht,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [dist_eq_norm,dist_eq_norm]
    have he : P x - P y = (x-y) - c • (f x - f y) := by
      unfold P
      simp only [smul_sub]
      abel
    rw [he]
    exact gap x y
  let x := ContractingWith.fixedPoint P hp
  have h : x - c • (f x - z) = x := hp.fixedPoint_isFixedPt
  exact ⟨x,sub_eq_zero.mp ((smul_eq_zero.mp (sub_eq_self.mp h)).resolve_left hc.ne')⟩

open NonLocalLib.Kernel.Variational
namespace Form
variable [CompleteSpace F] {m : ℝ}

theorem raised_exists (B : Base (Lp ℝ 2 (baseVol T)) F) (hm : 0 ≤ m)
    (y : Lp ℝ 2 (baseVol T)) : ∃ v, B.inc.adjoint (y - m • B.inc v) = v := by
  let U : F →L[ℝ] F →L[ℝ] ℝ := (innerSL ℝ).bilinearComp B.inc B.inc
  let I : F →L[ℝ] F →L[ℝ] ℝ := innerSL ℝ
  let G := I + m • U
  have hg : IsCoercive G := by
    refine ⟨1,zero_lt_one,fun v => ?_⟩
    change 1 * ‖v‖ * ‖v‖ ≤ ⟪v,v⟫ + m * ⟪B.inc v,B.inc v⟫
    rw [one_mul,← sq,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    exact le_add_of_nonneg_right (mul_nonneg hm (sq_nonneg _))
  let L := (innerSL ℝ y).comp B.inc
  let v := solve _ hg L
  refine ⟨v,ext_inner_right ℝ fun w => ?_⟩
  rw [B.inc.adjoint_inner_left,inner_sub_left,real_inner_smul_left,sub_eq_iff_eq_add,eq_comm]
  exact solve_apply _ hg L w

#print axioms relative_onto
#print axioms raised_exists

end Form

end NonLocalLib.Application.I6.Graded.Fifth
