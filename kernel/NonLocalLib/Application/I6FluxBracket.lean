module
public import NonLocalLib.Application.I6SingleProjection
public import NonLocalLib.Application.I6StrongLoad
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Two-sided tests for the exceptional projection error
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

variable {D : Form T B A} [CompleteSpace F]
variable (U : Submodule ℝ F) [U.HasOrthogonalProjection]

/-- Values of energy-orthogonal probes test the unresolved part of the
data. This does not require knowing the continuum solution. -/
theorem probe_lower {z : Lp ℝ 2 (baseVol T)} (hz : z ∈ D.loadsᗮ)
    {v : F} (hv : v ∈ Uᗮ) :
    |⟪z,B.inc v⟫| ≤ D.defect U * ‖z‖ * ‖v‖ := by
  have hn : ⟪U.starProjection (B.inc.adjoint z),v⟫ = 0 :=
    hv _ (U.starProjection_apply_mem _)
  have ht : ⟪Base.residual U (B.inc.adjoint z),v⟫ = ⟪z,B.inc v⟫ := by
    change ⟪B.inc.adjoint z - U.starProjection (B.inc.adjoint z),v⟫ = _
    rw [inner_sub_left,hn,sub_zero,B.inc.adjoint_inner_left]
  rw [← ht]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (D.defect_upper U hz) (norm_nonneg _))

/-- The probes characterize the norm, including when the exceptional
space is infinite-dimensional. -/
theorem probe_iff {r : ℝ} (hr : 0 ≤ r) :
    D.defect U ≤ r ↔ ∀ z ∈ D.loadsᗮ, ∀ v ∈ Uᗮ,
      |⟪z,B.inc v⟫| ≤ r*‖z‖*‖v‖ := by
  refine ⟨fun h z hz v hv => (probe_lower U hz hv).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    (norm_nonneg _)), fun h => ?_⟩
  apply (D.defectOperator U).opNorm_le_bound hr
  intro z
  let v := Base.residual U (B.inc.adjoint z.val)
  change ‖v‖ ≤ r*‖z.val‖
  rcases (norm_nonneg v).eq_or_lt with hv|hv
  · rw [← hv]; positivity
  have hm : v ∈ Uᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have he : ⟪z.val,B.inc v⟫ = ‖v‖^2 := by
    rw [← B.inc.adjoint_inner_left,← real_inner_self_eq_norm_sq]
    conv_rhs =>
      lhs
      change B.inc.adjoint z.val - U.starProjection (B.inc.adjoint z.val)
    rw [inner_sub_left,hm _ (U.starProjection_apply_mem _),sub_zero]
  have ht := h _ z.property _ hm
  rw [he,abs_of_nonneg (sq_nonneg _),sq] at ht
  exact le_of_mul_le_mul_right ht hv

/-- A computable upper estimate with a trial vector and a flux with weak
divergence in L². Neither the trial vector nor the flux must be exact. -/
theorem flux_upper (hm : D.regularMatrix) {z g : Lp ℝ 2 (baseVol T)}
    {q : Lp (Plane d) 2 (baseVol T)} (hq : D.fluxLoad q g)
    {w : F} (hw : w ∈ U) :
    ‖Base.residual U (B.inc.adjoint z)‖ ≤
      ‖z - D.pot (B.inc w) - g‖ * ‖B.inc‖ + ‖q - D.act w‖ * ‖D.grad‖ := by
  obtain ⟨M⟩ := D.entries hm
  apply test_error U hw (by positivity)
  intro v
  have eq : ⟪z,B.inc v⟫ - ⟪w,v⟫ =
      ⟪z - D.pot (B.inc w) - g,B.inc v⟫ + ⟪q - D.act w,D.grad v⟫ := by
    rw [M.mixed_form w v,inner_sub_left,inner_sub_left,inner_sub_left,hq v]; ring
  rw [eq,add_mul,mul_assoc,mul_assoc]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (B.inc.le_opNorm v) (norm_nonneg _)))
    ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (D.grad.le_opNorm v) (norm_nonneg _))))

#print axioms probe_lower
#print axioms probe_iff
#print axioms flux_upper

end Form

end NonLocalLib.Application.I6.Graded.Fifth
