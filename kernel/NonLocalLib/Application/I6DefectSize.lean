module
public import NonLocalLib.Application.I6DefectRitz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · A computable comparison for a single exceptional load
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
namespace Form

variable (D : Form T B A) [CompleteSpace F] (U : Submodule ℝ F) [U.HasOrthogonalProjection]

theorem complete_zero (ht : D.completeTests) : D.defect U = 0 := by
  apply (D.zero_defect U).mpr
  rintro _ ⟨z,hz,rfl⟩
  have h := D.annihilator_criterion.mp ht z hz
  rw [h,map_zero]
  exact U.zero_mem

theorem zero_if_high (ha : 1 ≤ A) (hm : D.regularMatrix) {R : ℝ}
    (hr : ∀ i, R < B.e i → B.mode i ∈ D.strong) : D.defect U = 0 :=
  D.complete_zero U (D.high_tests ha hm hr)

theorem one_direction {z : Lp ℝ 2 (baseVol T)}
    (hz : z ∈ D.loadsᗮ) (hn : ‖z‖ = 1)
    (hspan : ∀ u ∈ D.loadsᗮ, ∃ c : ℝ, u = c • z) :
    D.defect U = ‖Base.residual U (B.inc.adjoint z)‖ := by
  apply le_antisymm
  · apply (D.defectOperator U).opNorm_le_bound (norm_nonneg _)
    intro u
    obtain ⟨c,hc⟩ := hspan u.val u.property
    change ‖Base.residual U (B.inc.adjoint u.val)‖ ≤ _ * ‖u.val‖
    rw [hc,map_smul,map_smul,norm_smul,norm_smul,hn,mul_one,mul_comm]
  simpa only [hn,mul_one] using D.defect_upper U hz

/-- Bound the projection error by the residual dual norm in the energy space. -/
theorem test_error {z : Lp ℝ 2 (baseVol T)} {w : F} (hw : w ∈ U) {r : ℝ} (hr : 0 ≤ r)
    (ht : ∀ v, |⟪z,B.inc v⟫ - ⟪w,v⟫| ≤ r * ‖v‖) :
    ‖Base.residual U (B.inc.adjoint z)‖ ≤ r := by
  apply (Base.residual_le _ hw).trans
  let v := B.inc.adjoint z - w
  have he := ht v
  rw [← B.inc.adjoint_inner_left,← inner_sub_left] at he
  change |⟪v,v⟫| ≤ _ at he
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),sq] at he
  rcases (norm_nonneg v).eq_or_lt with h|h
  · exact h.symm.le.trans hr
  exact le_of_mul_le_mul_right he h

#print axioms complete_zero
#print axioms zero_if_high
#print axioms one_direction
#print axioms test_error

end Form

end NonLocalLib.Application.I6.Graded.Fifth
