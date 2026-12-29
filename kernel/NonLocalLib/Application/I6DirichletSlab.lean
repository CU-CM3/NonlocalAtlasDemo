module
public import NonLocalLib.Application.I6LaplacianDomain
public import NonLocalLib.Application.I6FifthFaceDual
public import NonLocalLib.Application.I6FifthDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Dirichlet Poincaré inequality on a base in one slab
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

variable {R : ℝ}

theorem slab_identity (T : Board d h C N ι σ) (w : Field d)
    (hw : tsupport w.u ⊆ interior (body T)) (e : Plane d) (h₁ : ‖e‖ = 1) (t : ℝ) :
    ‖readField T w.cont‖^2 =
      -(2 * ⟪readField T ((Sheet.planeField t e).cont.mul w.cont),
        readField T (slope_cont w e)⟫) := by
  let p := Sheet.planeField t e
  have hp (x : Plane d) : slope p e x = 1 := by
    change ⟪e,e⟫ = _
    rw [real_inner_self_eq_norm_sq,h₁,one_pow]
  have h₀ := compact_parts p (product w w) ((product_support w w).trans hw) e
  rw [← real_inner_self_eq_norm_sq,inner_read,inner_read,← integral_const_mul]
  refine Eq.trans ?_ (h₀.trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    rw [hp,Real.inner_apply,one_mul]
    rfl
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [slope_product,Real.inner_apply,Pi.mul_apply]
  unfold p
  ring

theorem strip_smooth (T : Board d h C N ι σ) (w : Field d)
    (hw : tsupport w.u ⊆ interior (body T)) (e : Plane d) (h₁ : ‖e‖ = 1) (t : ℝ)
    (hr : 0 ≤ R) (hs : ∀ x ∈ body T, |t+⟪e,x⟫| ≤ R) :
    ‖readField T w.cont‖ ≤ 2 * R * ‖readField T w.cgrad‖ := by
  have hq : ‖readField T (slope_cont w e)‖ ≤ ‖readField T w.cgrad‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sq_int,norm_sq_int]
    apply integral_mono_ae (l2_sq _) (l2_sq _)
    filter_upwards [read_ae T (slope_cont w e),read_ae T w.cgrad] with x hx hy
    rw [hx,hy,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
      (by rw [h₁,mul_one])) _
  let p := Sheet.planeField t e
  have hp : ‖readField T (p.cont.mul w.cont)‖ ≤ R * ‖readField T w.cont‖ := by
    apply read_bound _ _ hr
    filter_upwards [ae_restrict_mem (compact_body T).measurableSet] with x hx
    rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (p.u x)]
    exact mul_le_mul_of_nonneg_right (hs x hx) (norm_nonneg _)
  by_cases h₀ : ‖readField T w.cont‖ = 0
  · rw [h₀]; positivity
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne' (norm_nonneg _) h₀)
  rw [← sq,slab_identity T w hw e h₁ t,← mul_neg]
  refine (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul hp hq (norm_nonneg _) (by positivity))))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

#print axioms slab_identity
#print axioms strip_smooth

end NonLocalLib.Application.I6.Graded.Fifth
