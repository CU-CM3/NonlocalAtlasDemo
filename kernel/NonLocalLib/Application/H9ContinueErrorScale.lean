module

public import NonLocalLib.Application.H9ContinueErrorNormals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Uniform symbol bounds in the original variables

The constants are chosen before the time step and the contour
radius. The power comparison does not use a chord estimate across
the branch cut, which could be invalid near the negative real axis.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r x C : ℝ} {z d : ℂ} {cfl : Prop}


theorem symbol_on_ray (k : ℕ) (ht : 0 < τ) (R φ : ℝ) :
    symbol k τ (diskPoint τ (point R φ)) = (R:ℂ)*normal k (τ*R) φ := by
  have hτ := ofReal_ne_zero.mpr ht.ne'
  apply mul_left_cancel₀ hτ
  rw [symbol,mul_inv_cancel_left₀ hτ,← mul_assoc,← ofReal_mul,normal_eq,discrete,
    diskPoint,neg_mul,point_scale]

theorem power_diff (α : ℝ) : DifferentiableOn ℂ (fun z : ℂ => z^(α:ℂ)) slitPlane :=
  differentiableOn_id.cpow_const (fun _ h => h)

theorem reciprocal_diff (m : ℕ) : DifferentiableOn ℂ (fun z : ℂ => (z⁻¹)^m) slitPlane :=
  (differentiableOn_id.inv fun _ h => slitPlane_ne_zero h).pow m

theorem order_powers (a : Stable k α cfl β θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ R φ : ℝ, 0 < τ → 0 < R → (τ*R,φ) ∈ region θ →
      ‖fractional k τ α (diskPoint τ (point R φ)) - (point R φ)^(α:ℂ)‖ ≤
        C * τ^k * R^((k:ℝ)+α) := by
  obtain ⟨C,hC,h⟩ := order_transfer a (power_diff α)
  refine ⟨C,hC,fun τ R φ ht hr hp => ?_⟩
  rw [fractional,symbol_on_ray k ht,point,ofReal_mul_cpow hr.le,ofReal_mul_cpow hr.le,
    ← mul_sub,Complex.norm_mul,norm_cpow_real,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  refine (mul_le_mul_of_nonneg_left (h _ _ hp) (Real.rpow_pos_of_pos hr α).le).trans_eq ?_
  rw [Real.rpow_add hr,Real.rpow_natCast,mul_pow]
  ring

theorem order_symbol (a : Stable k α cfl β θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ R φ : ℝ, 0 < τ → 0 < R → (τ*R,φ) ∈ region θ →
      ‖symbol k τ (diskPoint τ (point R φ)) - point R φ‖ ≤ C * τ^k * R^(k+1) := by
  refine ⟨(Real.exp (cutoffRadius 1 θ))^k,by positivity,fun τ R φ ht hr hp => ?_⟩
  rw [symbol_on_ray k ht,point,← mul_sub,Complex.norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hr]
  refine (mul_le_mul_of_nonneg_left
    (normal_error a.order (a.bounds hp).1 (a.bounds hp).2.1 φ) hr.le).trans_eq ?_
  rw [pow_succ,mul_pow]
  ring

theorem size_symbol (a : Stable k α cfl β θ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ τ R φ : ℝ, 0 < τ → 0 < R → (τ*R,φ) ∈ region θ →
      c*R ≤ ‖symbol k τ (diskPoint τ (point R φ))‖ ∧
        ‖symbol k τ (diskPoint τ (point R φ))‖ ≤ C*R := by
  obtain ⟨C,hC,h⟩ := values_bounds a (continuousOn_id (s := slitPlane))
  have hd : ContinuousOn (fun z : ℂ => z⁻¹) slitPlane :=
    continuousOn_id.inv₀ fun _ h => slitPlane_ne_zero h
  obtain ⟨c,hc,h'⟩ := values_bounds a hd
  refine ⟨c⁻¹,C,inv_pos.mpr hc,hC,fun τ R φ ht hr hp => ?_⟩
  have hm : normal k (τ*R) φ ∈ values k θ := .inl ⟨(τ*R,φ),hp,rfl⟩
  have hlo := h' _ hm
  rw [norm_inv] at hlo
  have hpos := norm_pos_iff.mpr (slitPlane_ne_zero (a.normal_slit hp))
  rw [symbol_on_ray k ht,Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,mul_comm R]
  exact ⟨mul_le_mul_of_nonneg_right ((inv_le_comm₀ hc hpos).mpr hlo) hr.le,
    mul_le_mul_of_nonneg_right (h _ hm) hr.le⟩

#print axioms order_powers

end NonLocalLib.Application.H9Continue
