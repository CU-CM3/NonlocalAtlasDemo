module

public import NonLocalLib.Application.I6GradedWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertical ramps with values in the horizontal form domain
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

def piece (B : Base H F) (r : ℝ) (v : F) (y : ℝ) : Pair F H :=
  WithLp.toLp 2 ((y-r) • v,B.inc v)

def ramp (B : Base H F) (s r : ℝ) (v : F) (y : ℝ) : Pair F H :=
  if y ≤ r then factor s y • piece B r v y else 0

theorem piece_cont (B : Base H F) (v : F) :
    Continuous (fun p : ℝ × ℝ => piece B p.1 v p.2) := by
  unfold piece
  fun_prop

theorem ramp_meas (B : Base H F) (s r : ℝ) (v : F) : StronglyMeasurable (ramp B s r v) := by
  have h : Continuous (piece B r v) :=
    (piece_cont B v).comp (continuous_const.prodMk continuous_id)
  exact ((factor_meas s).stronglyMeasurable.smul h.stronglyMeasurable).indicator
    (measurableSet_Iic (a:=r))

theorem ramp_bound (B : Base H F) (v : F) (h : r ≤ Y) (hy : 0 ≤ y) :
    ‖ramp B s r v y‖^2 ≤ factor s y ^ 2 * (Y^2 * ‖v‖^2 + ‖B.inc v‖^2) := by
  unfold ramp
  split
  next hr =>
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,WithLp.prod_norm_sq_eq_of_L2]
    change _ * (‖(y-r) • v‖^2 + ‖B.inc v‖^2) ≤ _
    rw [norm_smul,mul_pow,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hr)]
    gcongr
    all_goals linarith
  rw [norm_zero,zero_pow (by decide)]
  positivity

theorem ramp_mem (B : Base H F) (S : Scale s Y) (r : ℝ) (v : F) :
    MemLp (ramp B s r v) 2 (measure Y) := by
  have hm := (ramp_meas B s r v).aestronglyMeasurable (μ:=measure Y)
  rw [memLp_two_iff_integrable_sq_norm hm]
  apply ((factor_int S).mul_const (r^2 * ‖v‖^2 + ‖B.inc v‖^2)).mono' (hm.norm.pow 2)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _)]
  exact ramp_bound B v le_rfl hy.1.le

def atom (B : Base H F) (S : Scale s Y) (r : ℝ) (v : F) : Space F H Y :=
  (ramp_mem B S r v).toLp _

theorem atom_rep (B : Base H F) (S : Scale s Y) (r : ℝ) (v : F) :
    ⇑(atom B S r v) =ᵐ[measure Y] ramp B s r v := (ramp_mem B S r v).coeFn_toLp

end Cylinder

end NonLocalLib.Application.I6.Graded
