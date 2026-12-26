module

public import NonLocalLib.Application.F5ContinueGrowth
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, Proposition 6.7, the scaling argument

This module takes the uniform interior derivative estimate on the
rescaled functions as input. The missing analytic step is to obtain
this estimate from the fractional viscosity equation and growth.
The value at zero is specified separately to exclude an affine offset.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.Blowup
open Set Filter Topology Metric
open scoped RealInnerProductSpace
variable {n : ℕ} {α R C : ℝ} {x : Space n} {u : Space n → ℝ}
local notation "X" => Space n

def zoom (α R : ℝ) (u : X → ℝ) (x : X) := u (R • x) / R^(1+α)

def InteriorEstimate (α : ℝ) (u : X → ℝ) :=
  ∃ C > (0:ℝ), ∀ R ≥ (1:ℝ), ∀ y, ‖y‖ < 1/2 →
    DifferentiableAt ℝ (zoom α R u) y ∧
    ‖fderiv ℝ (zoom α R u) y - fderiv ℝ (zoom α R u) 0‖ ≤ C * ‖y‖

theorem undo_derivative (hr : 0 < R)
    (h : DifferentiableAt ℝ (zoom α R u) (R⁻¹ • x)) :
    HasFDerivAt u (R^α • fderiv ℝ (zoom α R u) (R⁻¹ • x)) x := by
  have hd : HasFDerivAt (fun z : X => R⁻¹ • z)
      (R⁻¹ • ContinuousLinearMap.id ℝ X) x := (hasFDerivAt_id x).fun_const_smul _
  have hd' := (h.hasFDerivAt.comp x hd).fun_const_smul (R^(1+α))
  have he : (fun z : X => R^(1+α) • (zoom α R u ∘ (fun w => R⁻¹ • w)) z) = u := by
    funext z
    simp only [Function.comp_apply,zoom,smul_inv_smul₀ hr.ne',smul_eq_mul]
    field_simp
  rw [he] at hd'
  have hmap (L : X →L[ℝ] ℝ) :
      R^(1+α) • (L.comp (R⁻¹ • ContinuousLinearMap.id ℝ X)) = R^α • L := by
    ext y
    change R^(1+α) * L (R⁻¹ • y) = R^α * L y
    rw [map_smul,smul_eq_mul,Real.rpow_add hr,Real.rpow_one]
    field_simp
  rwa [hmap] at hd'

theorem undo_bound (hr : 0 < R)
    (hy : DifferentiableAt ℝ (zoom α R u) (R⁻¹ • x))
    (hz : DifferentiableAt ℝ (zoom α R u) 0)
    (hb : ‖fderiv ℝ (zoom α R u) (R⁻¹ • x) - fderiv ℝ (zoom α R u) 0‖ ≤ C * ‖R⁻¹ • x‖) :
    ‖fderiv ℝ u x - fderiv ℝ u 0‖ ≤ (C * ‖x‖) * R^(-(1-α)) := by
  have hd := undo_derivative hr hy
  have hd₀ := undo_derivative (x:=(0:X)) hr (α:=α) (u:=u) (by simpa)
  rw [hd.fderiv,hd₀.fderiv,smul_zero,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ R^α)).trans_eq ?_
  rw [norm_smul,Real.norm_of_nonneg (by positivity),neg_sub,Real.rpow_sub hr,Real.rpow_one]
  field_simp

theorem estimate_derivative (h : InteriorEstimate α u) (ha : α < 1) (x : X) :
    DifferentiableAt ℝ u x ∧ fderiv ℝ u x = fderiv ℝ u 0 := by
  obtain ⟨C,_,hC⟩ := h
  have hall : ∀ᶠ R : ℝ in atTop, DifferentiableAt ℝ u x ∧
      ‖fderiv ℝ u x - fderiv ℝ u 0‖ ≤ (C * ‖x‖) * R^(-(1-α)) := by
    filter_upwards [eventually_ge_atTop (1:ℝ),eventually_gt_atTop (2 * ‖x‖)] with R hR hx
    have hr : 0 < R := by linarith
    have hsmall : ‖R⁻¹ • x‖ < 1/2 := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_lt_iff₀ hr]
      linarith
    obtain ⟨h₁,h₂⟩ := hC R hR _ hsmall
    exact ⟨(undo_derivative hr h₁).differentiableAt,
      undo_bound hr h₁ (hC R hR 0 (by simp)).1 h₂⟩
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).const_mul (C * ‖x‖)
  rw [mul_zero] at ht
  obtain ⟨_,hd,_⟩ := hall.exists
  exact ⟨hd,sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto ht (hall.mono fun _ hj => hj.2)))⟩

theorem liouville (h : InteriorEstimate α u) (ha : α < 1) (h₀ : u 0 = 0) :
    ∃ w : X, ∀ x, u x = ⟪w,x⟫ := by
  have hd : Differentiable ℝ u := fun x => (estimate_derivative h ha x).1
  let L := fderiv ℝ u 0
  have he : u = ⇑L := by
    apply eq_of_fderiv_eq hd L.differentiable _ 0 (by simp [h₀])
    intro x
    rw [L.fderiv]
    exact (estimate_derivative h ha x).2
  refine ⟨(InnerProductSpace.toDual ℝ X).symm L, fun x => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact congrFun he x

#print axioms liouville

end NonLocalLib.Application.F5.Blowup
