module

public import NonLocalLib.Application.I6GradedDimension
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A realization of the extension energy using two reciprocal weights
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

abbrev measure (Y : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 Y)

abbrev Pair (F H : Type*) := WithLp 2 (F × H)

abbrev Space (F H : Type*) [NormedAddCommGroup F] [NormedAddCommGroup H] (Y : ℝ) :=
  Lp (Pair F H) 2 (measure Y)

structure Scale (s Y : ℝ) : Prop where
  order : s ∈ Ioo (0:ℝ) 1
  height : 0 < Y

def factor (s y : ℝ) := √(y^(1-2*s) / constant s)

def reciprocal (s y : ℝ) := √(y^(-(1-2*s)) * constant s)

theorem factor_meas (s : ℝ) : Measurable (factor s) := by unfold factor; fun_prop

theorem reciprocal_meas (s : ℝ) : Measurable (reciprocal s) := by unfold reciprocal; fun_prop

theorem factor_sq (hs : s ∈ Ioo (0:ℝ) 1) (hy : 0 ≤ y) :
    factor s y ^ 2 = y^(1-2*s)/constant s :=
  Real.sq_sqrt (div_nonneg (Real.rpow_nonneg hy _) (constant_pos hs).le)

theorem cancellation (hs : s ∈ Ioo (0:ℝ) 1) (hy : 0 < y) :
    reciprocal s y * factor s y = 1 := by
  have hc := constant_pos hs
  unfold factor reciprocal
  rw [← Real.sqrt_mul (by positivity),Real.rpow_neg hy.le]
  have he : (y^(1-2*s))⁻¹ * constant s * (y^(1-2*s)/constant s) = 1 := by field_simp
  rw [he,Real.sqrt_one]

theorem factor_int (S : Scale s Y) : Integrable (fun y => factor s y ^ 2) (measure Y) := by
  have hi : IntervalIntegrable (fun y : ℝ => y^(1-2*s)) volume 0 Y :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith [S.order.2])
  apply (hi.1.div_const (constant s)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  exact (factor_sq S.order hy.1.le).symm

theorem reciprocal_int (S : Scale s Y) :
    Integrable (fun y => reciprocal s y ^ 2) (measure Y) := by
  have hc := constant_pos S.order
  have hi : IntervalIntegrable (fun y : ℝ => y^(-(1-2*s))) volume 0 Y :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith [S.order.1])
  apply (hi.1.mul_const (constant s)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  have := hy.1
  symm
  exact Real.sq_sqrt (by positivity)

theorem square (u : Space F H Y) :
    ‖u‖^2 = ∫ y, ‖u y‖^2 ∂measure Y := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

end Cylinder

end NonLocalLib.Application.I6.Graded
