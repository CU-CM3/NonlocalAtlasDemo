module

public import NonLocalLib.Application.F5ScaleDilation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrating the quadratic error at the contact scale
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.FlatScale
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q : Space n} {i j k m : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "π₂" => Measure.prod vol vol


def defect (s t R a : ℝ) (u : X) :=
  ((fun z => a • z) ⁻¹' bent u).indicator (shell s t R)

theorem defect_int [NeZero n] (hs : 0 < s) (ht : 0 < t) (hR : 0 < R)
    (a : ℝ) (u : X) : Integrable (defect s t R a u) vol :=
  (int_shell hs ht hR).indicator ((bent_meas _).preimage (by fun_prop))

theorem defect_set (ha : 0 < a) (e z : X) :
    z ∈ (fun y => a • y) ⁻¹' bent e ↔ |⟪e,z⟫| ≤ a * ‖z‖^2 := by
  change |⟪e,a • z⟫| ≤ ‖a • z‖^2 ↔ _
  rw [real_inner_smul_right,abs_mul,abs_of_pos ha,norm_smul,
    Real.norm_of_nonneg ha.le,mul_pow,pow_two a,mul_assoc,mul_le_mul_iff_right₀ ha]

theorem scale_defect (ha : 0 < a) (s t R : ℝ) (u z : X) :
    loss s (a*t) (a*R) u (a • z) = a^power n s * defect s t R a u z := by
  unfold loss defect
  by_cases h : a • z ∈ bent u
  · rw [indicator_of_mem h,indicator_of_mem (show z ∈ (fun y => a • y) ⁻¹' bent u from h),
      shell,shell,cut_scale ha,cut_scale ha,mul_sub]
  rw [indicator_of_notMem h,indicator_of_notMem
    (show z ∉ (fun y => a • y) ⁻¹' bent u from h),mul_zero]

theorem defect_cost (ha : 0 < a) (hR : 0 < R) (n : ℕ) (s : ℝ) :
    (a^n)⁻¹ * (error n s * (a*R)^(1-s)) =
      a^power n s * (error n s * a * R^(1-s)) := by
  have hx : a^power n s * a = (a^n)⁻¹ * a^(1-s) := by
    rw [← Real.rpow_natCast a n,← Real.rpow_neg ha.le,← Real.rpow_add ha,
      ← Real.rpow_add_one ha.ne',power,show -(n:ℝ)-s+1 = -(n:ℝ)+(1-s) by ring]
  rw [Real.mul_rpow ha.le hR.le]
  linarith only [congrArg (fun z : ℝ => z * (error n s * R^(1-s))) hx]

theorem total_defect [NeZero n] (hs : 0 < s) (hs' : s < 1) (ht : 0 < t)
    (hR : 0 < R) (ha : 0 < a) (h : a*R ≤ 1/8) (hu : ‖e‖=1) :
    (∫ z, defect s t R a e z) ≤ error n s * a * R^(1-s) := by
  have hv := sum_loss hs hs' hu (mul_pos ha ht) (mul_pos ha hR) h
  have he := (vol).integral_comp_smul_of_nonneg (loss s (a*t) (a*R) e) a (hR:=ha.le)
  simp only [scale_defect ha,integral_const_mul,Space,finrank_euclideanSpace_fin,smul_eq_mul] at he
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < a^power n s)).mp
  rw [he,← defect_cost ha hR]
  exact mul_le_mul_of_nonneg_left hv (by positivity)

end NonLocalLib.Application.F5.FlatScale
