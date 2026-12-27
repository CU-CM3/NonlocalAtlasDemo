module

public import NonLocalLib.Application.I6GradedProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A weighted affine cell with vanishing energy vanishes at its nodes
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
    {T : Board d h C N ι σ} {D : Slab B E s Y}

namespace Base
variable {u v : F}

theorem cell_nneg (B : Base H F) (s : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (u v : F) :
    0 ≤ ∫ y in a..b, B.cell s a b u v y := by
  apply intervalIntegral.integral_nonneg hab
  intro y hy
  have := ha.trans hy.1
  unfold cell
  positivity

theorem cell_zero (B : Base H F) (hs : s ∈ Ioo (0:ℝ) 1)
    (ha : 0 ≤ a) (hab : a < b)
    (he : (∫ y in a..b, B.cell s a b u v y) = 0) : u = 0 := by
  rw [intervalIntegral.integral_of_le hab.le] at he
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)] B.cell s a b u v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    change 0 ≤ B.cell s a b u v y
    have := ha.trans hy.1.le
    unfold cell
    positivity
  have hz : B.cell s a b u v =ᵐ[volume.restrict (Ioc a b)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn (B.cell_integrable hs a b u v).1).mp he
  have hg : (fun y => point a b y u v) =ᵐ[volume.restrict (Icc a b)] 0 := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    filter_upwards [hz,ae_restrict_mem measurableSet_Ioc] with y hy gy
    have h := ha.trans_lt gy.1
    change y^(1-2*s) * (‖point a b y u v‖^2 + ‖B.inc (velocity a b u v)‖^2) = 0 at hy
    have he' := (mul_eq_zero.mp hy).resolve_left (by positivity)
    have he'' : ‖point a b y u v‖^2 = 0 := by
      linarith only [he',sq_nonneg ‖point a b y u v‖,sq_nonneg ‖B.inc (velocity a b u v)‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp he'')
  have hc : Continuous (fun y => point a b y u v) :=
    continuous_const.add (((continuous_id.sub continuous_const).div_const _).smul continuous_const)
  have hx := Measure.eqOn_Icc_of_ae_eq volume hab.ne hg hc.continuousOn continuous_zero.continuousOn
  simpa [point] using hx (left_mem_Icc.mpr hab.le)

end Base

end NonLocalLib.Application.I6.Graded
