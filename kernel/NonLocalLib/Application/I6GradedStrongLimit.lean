module

public import NonLocalLib.Application.I6GradedMovingRamp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuity of the moving breakpoint in the weighted energy norm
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

variable {L : ℕ → ℝ} {w : ℕ → F} {n i j : ℕ}


theorem atom_tendsto (B : Base H F) (S : Scale s Y) (v : F) {R : ℕ → ℝ}
    (hr : r ≤ Y) (hR : ∀ n, R n ≤ Y) (h : Tendsto R atTop (𝓝 r)) :
    Tendsto (fun n => atom B S (R n) v) atTop (𝓝 (atom B S r v)) := by
  let f (n : ℕ) := variation B s (R n) r v
  let C := 4 * (Y^2 * ‖v‖^2 + ‖B.inc v‖^2)
  have hm (n : ℕ) : AEStronglyMeasurable (f n) (measure Y) :=
    (((ramp_meas B s (R n) v).sub (ramp_meas B s r v)).norm.pow 2).aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ y ∂measure Y, ‖f n y‖ ≤ factor s y^2 * C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact variation_bound B v (hR n) hr hy.1.le
  have hx : ∀ᵐ y ∂measure Y, y ≠ r := by
    rw [ae_iff]
    simp only [not_not]
    exact measure_singleton r
  have hl : ∀ᵐ y ∂measure Y, Tendsto (fun n => f n y) atTop (𝓝 0) := by
    filter_upwards [hx] with y hy
    have ht := (tendsto_iff_norm_sub_tendsto_zero.mp (ramp_tendsto B v s h hy)).pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at ht
    exact ht
  have hi := tendsto_integral_of_dominated_convergence (f:=fun _ => (0:ℝ))
    _ hm ((factor_int S).mul_const C) hb hl
  rw [integral_zero] at hi
  have hi' : Tendsto (fun n => ‖atom B S (R n) v - atom B S r v‖^2) atTop (𝓝 0) := by
    simp_rw [variation_integral]
    exact hi
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using hi'.sqrt

#print axioms atom_tendsto

end Cylinder

end NonLocalLib.Application.I6.Graded
