module

public import NonLocalLib.Application.I6GradedAtoms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous insertion of one horizontal mode at a fixed height
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open H7Continue Reference
variable {d N M k : ℕ} {h C A ρ s Y γ a b r t : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {H F E Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup Z]
    {B : Base H F} {U : Submodule ℝ F} {W : Submodule ℝ H}
    {y : ℝ} {u v : F}
open NonLocalLib.Kernel.Extension
namespace Cylinder

def insert (B : Base H F) (S : Scale s Y) (r : ℝ) : F →ₗ[ℝ] Space F H Y where
  toFun v := atom B S r v
  map_add' u v := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (atom B S r u) (atom B S r v),
      atom_rep B S r u,atom_rep B S r v,atom_rep B S r (u+v)] with y h hu hv hw
    rw [h,Pi.add_apply,hu,hv,hw,ramp,ramp,ramp]
    split
    · rw [← smul_add]
      congr 1
      apply WithLp.ofLp_injective 2
      ext <;> simp [piece,smul_add]
    rw [add_zero]
  map_smul' a u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul a (atom B S r u),atom_rep B S r u,
      atom_rep B S r (a • u)] with y h hu hv
    rw [RingHom.id_apply,h,Pi.smul_apply,hu,hv,ramp,ramp]
    split
    · rw [smul_comm a]
      congr 1
      apply WithLp.ofLp_injective 2
      ext <;> simp [piece,smul_comm a]
    rw [smul_zero]

theorem norm_bound (B : Base H F) (S : Scale s Y) (r : ℝ) (v : F) :
    ‖insert B S r v‖^2 ≤ (∫ y, factor s y ^ 2 ∂measure Y)*(r^2+‖B.inc‖^2)*‖v‖^2 := by
  change ‖atom B S r v‖^2 ≤ _
  rw [square,mul_assoc,← integral_mul_const]
  have h := Lp.memLp (atom B S r v)
  apply integral_mono_ae ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h)
    ((factor_int S).mul_const _)
  filter_upwards [atom_rep B S r v,ae_restrict_mem measurableSet_Ioc] with y he hy
  change ‖atom B S r v y‖^2 ≤ _
  rw [he,add_mul]
  refine (ramp_bound B v le_rfl hy.1.le).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact add_le_add le_rfl ((pow_le_pow_left₀ (norm_nonneg _) (B.inc.le_opNorm v) 2).trans_eq
    (mul_pow _ _ _))

def insertL (B : Base H F) (S : Scale s Y) (r : ℝ) : F →L[ℝ] Space F H Y :=
  (insert B S r).mkContinuous (√((∫ y, factor s y ^ 2 ∂measure Y)*(r^2+‖B.inc‖^2))) fun v => by
    rw [← Real.sqrt_sq (norm_nonneg (insert B S r v))]
    refine (Real.sqrt_le_sqrt (norm_bound B S r v)).trans_eq ?_
    rw [Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]

end Cylinder

end NonLocalLib.Application.I6.Graded
