module

public import NonLocalLib.Application.I6FifthFaceVolume
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Opposite parametrizations represent the same face moment
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d : ℕ}
namespace Sheet
variable (U : Sheet d)

def reverse : Sheet d where
  v := -U.v
  level x := -U.level x
  lip := U.lip
  regular := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_neg_neg]
    exact U.regular.dist_le_mul x y
  vertical x t := by
    rw [smul_neg,← neg_smul,U.vertical]
    ring
  patch := U.patch
  compact := U.compact
  zero x hx := by rw [U.zero x hx,neg_zero]

theorem reverse_foot (x : Plane d) : U.reverse.foot x = U.foot x := by simp [reverse,foot]

theorem reverse_face : U.reverse.face = U.face := by
  ext s hs
  rw [face,face,Measure.map_apply U.reverse.foot_cont.measurable hs,
    Measure.map_apply U.foot_cont.measurable hs,
    Measure.restrict_apply (U.reverse.foot_cont.measurable hs),
    Measure.restrict_apply (U.foot_cont.measurable hs)]
  have he : U.reverse.foot ⁻¹' s ∩ U.reverse.tube 1 =
      (fun x => U.v + x) ⁻¹' (U.foot ⁻¹' s ∩ U.tube 1) := by
    ext x
    change (U.reverse.foot x ∈ s ∧ U.reverse.foot x ∈ U.patch ∧ -U.level x ∈ Icc 0 1) ↔
      U.foot (U.v + x) ∈ s ∧ U.foot (U.v+x) ∈ U.patch ∧ U.level (U.v+x) ∈ Icc 0 1
    rw [U.reverse_foot,show U.v+x = x+(1:ℝ) • U.v by rw [one_smul,add_comm],
      U.foot_shift,U.vertical]
    have h : -U.level x ∈ Icc (0:ℝ) 1 ↔ U.level x+1 ∈ Icc (0:ℝ) 1 := by
      rw [mem_Icc,mem_Icc]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    rw [h]
  rw [he,measure_preimage_add]

theorem reverse_select (ψ : Plane d → ℝ) (f : Field d) :
    U.reverse.select ψ f = U.select ψ f := by rw [select,select,U.reverse_face]

#print axioms reverse_select

end Sheet

end NonLocalLib.Application.I6.Graded.Fifth
