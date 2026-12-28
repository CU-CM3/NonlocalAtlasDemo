module

public import NonLocalLib.Application.P2SolidMoments
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P2 · The homogeneous small-strain limit of a single bond

Throughout this section t is a scalar amplitude. The bounds are uniform
in the bond direction and amplitude, even when the deformed bond collapses.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Solid
open MeasureTheory Filter Topology Set NonLocalLib.Kernel.EdgeKernel
open NonLocalLib.Application.P2Isotropy
open scoped RealInnerProductSpace

variable {δ k α μ : ℝ} {w : ℝ → ℝ} {Y : Vec3 → Vec3}

open NonLocalLib.Application.N2.Elastic
open NonLocalLib.Kernel.RadialDerivative
open Module

local notation "β₃" => stdOrthonormalBasis ℝ Vec3
local notation "p₃" => BallProfile.normalized Vec3 (δ := 1) zero_lt_one le_rfl
local notation "ν₃" => momentLaw Vec3 (BallProfile.profile Vec3 1)


def motion (L : Vec3 →L[ℝ] Vec3) (t : ℝ) (z : Vec3) := z + t • L z

def rate (L : Vec3 →L[ℝ] Vec3) (t : ℝ) (z : Vec3) : ℝ :=
  (‖motion L t z‖ - ‖z‖) / t / ‖z‖

variable (L : Vec3 →L[ℝ] Vec3) (t : ℝ)

theorem rate_meas : Measurable (rate L t) := by
  unfold rate motion
  fun_prop

theorem rate_scale (r : ℝ) (hr : 0 < r) (z : Vec3) :
    rate L t (r • z) = rate L t z := by
  have h : motion L t (r • z) = r • motion L t z := by
    rw [motion, motion, map_smul, smul_comm t r, smul_add]
  rw [rate, rate, h, norm_smul,norm_smul, Real.norm_of_nonneg hr.le,
    ← mul_sub, mul_div_assoc, mul_div_mul_left _ _ hr.ne']

theorem rate_bound (z : Vec3) : |rate L t z| ≤ ‖L‖ := by
  by_cases ht : t = 0
  · simp [rate, ht]
  by_cases hz : z = 0
  · simp [rate, hz]
  rw [rate,abs_div,abs_div,abs_of_nonneg (norm_nonneg z),
    div_le_iff₀ (norm_pos_iff.mpr hz),div_le_iff₀ (abs_pos.mpr ht)]
  apply le_trans (abs_norm_sub_norm_le _ _)
  rw [motion, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_comm |t|]
  exact mul_le_mul_of_nonneg_right (L.le_opNorm z) (abs_nonneg t)

theorem rate_limit (z : Vec3) :
    Tendsto (fun t => rate L t z) (𝓝[≠] 0) (𝓝 (stretch (coeff L) z)) := by
  rw [← linear_stretch]
  by_cases hz : z = 0
  · simp [rate,hz]
  have hd : HasDerivAt (fun t : ℝ => motion L t z) (L z) 0 := by
    simpa [motion] using (((hasDerivAt_id' (0:ℝ)).smul_const (L z)).const_add z)
  have hne : ‖motion L 0 z‖ ^ 2 ≠ 0 := by simp [motion,hz]
  have ht := (hd.norm_sq.sqrt hne).tendsto_slope_zero.div_const ‖z‖
  simp only [Real.sqrt_sq (norm_nonneg _), zero_add, smul_eq_mul, ← div_eq_inv_mul,
    show motion L 0 z = z by simp [motion]] at ht
  rw [real_inner_comm (L z) z, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0),
    div_div ⟪L z,z⟫, ← sq] at ht
  exact ht

#print axioms rate_limit

end NonLocalLib.Application.P2.Solid
