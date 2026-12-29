module
public import NonLocalLib.Kernel.TimePartial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spatial gradients and L² products of space-time test functions
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.TimeProbes
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {d : ℕ} {U : Set (Body d)} {T : ℝ}
variable {E : Type*} [NormedAddCommGroup E]
variable {F G : ℝ × Body d → E}
  {V W : ℝ → SliceField U E}

theorem section_regular [NormedSpace ℝ E] (hF : ContDiff ℝ 1 F) (t : ℝ) :
    ContDiff ℝ 1 (sectionAt F t) :=
  hF.comp (contDiff_const.prodMk contDiff_id)

theorem section_op [NormedSpace ℝ E] (hF : ContDiff ℝ 1 F) (hk : HasCompactSupport F) :
    ∃ M, ∀ t, ∀ x, ‖fderiv ℝ (sectionAt F t) x‖ ≤ M := by
  obtain ⟨M,hM⟩ := (hk.fderiv ℝ).exists_bound_of_continuous (hF.continuous_fderiv one_ne_zero)
  refine ⟨M,fun t x => ?_⟩
  have hs : HasFDerivAt (fun z => (t,z)) (ContinuousLinearMap.inr ℝ ℝ (Body d)) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hd : HasFDerivAt (sectionAt F t)
      ((fderiv ℝ F (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ (Body d))) x :=
    (hF.differentiable one_ne_zero (t,x)).hasFDerivAt.comp x hs
  rw [hd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hM (t,x))) ?_
  intro y
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply]
  refine ((fderiv ℝ F (t,x)).le_opNorm (0,y)).trans ?_
  rw [Prod.norm_def]
  simpa using mul_le_mul_of_nonneg_right (hM (t,x)) (norm_nonneg y)

theorem section_inside (hs : tsupport F ⊆ Ioo 0 T ×ˢ U) (t : ℝ) :
    tsupport (sectionAt F t) ⊆ U :=
  fun _ hx => (hs (section_support F t hx)).2

theorem section_inner_vector [InnerProductSpace ℝ E] (u : SliceField U E)
    (hc : Continuous F) (hk : HasCompactSupport F) (t : ℝ) :
    ⟪u,curve U hc hk t⟫ = ∫ x in U, ⟪u x,F (t,x)⟫ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [curve_rep U hc hk t] with x hx
  rw [hx]
  rfl

theorem section_inner {F : ℝ × Body d → ℝ} (u : SliceField U ℝ)
    (hc : Continuous F) (hk : HasCompactSupport F) (t : ℝ) :
    ⟪u,curve U hc hk t⟫ = ∫ x in U, u x * F (t,x) := by
  rw [section_inner_vector u hc hk t]
  simp only [Real.inner_apply,mul_comm]

theorem section_bound {F : ℝ × Body d → ℝ} (hF : ContDiff ℝ 1 F) (hk : HasCompactSupport F) :
    ∃ M, ∀ t, ∀ x, ‖gradient (sectionAt F t) x‖ ≤ M := by
  obtain ⟨M,hM⟩ := section_op hF hk
  refine ⟨M,fun t x => ?_⟩
  change ‖(InnerProductSpace.toDual ℝ (Body d)).symm (fderiv ℝ (sectionAt F t) x)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact hM t x

#print axioms section_op
#print axioms section_inner_vector
#print axioms section_regular
#print axioms section_bound
#print axioms section_inside
#print axioms section_inner

end NonLocalLib.Kernel.TimeProbes
