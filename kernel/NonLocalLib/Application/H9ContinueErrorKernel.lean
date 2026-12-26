module

public import NonLocalLib.Application.H9ContinueErrorScalar
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Comparing the continuous and discrete resolvent kernels
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r x C : ℝ} {z d : ℂ} {cfl : Prop}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Submodule ℂ (E × E)} {A : E →L[ℂ] E} {a : ℝ}

variable {F : ℂ → ℂ}

theorem weighted_compare (hz : controlled M α R C z) (hd : controlled M α R C d)
    (hr : 0 < R) {u v : ℂ} (hv : ‖v‖ = 1) :
    ‖u • responseAt M α R z - v • responseAt M α R d‖ * R^α ≤
      ‖u-v‖*C + ‖z^(α:ℂ)-d^(α:ℂ)‖ * (C*C) := by
  have he : u • responseAt M α R z - v • responseAt M α R d =
      (u-v) • responseAt M α R z + v • (responseAt M α R z - responseAt M α R d) := by
    rw [sub_smul,smul_sub]
    abel
  rw [he]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.rpow_pos_of_pos hr α).le).trans ?_
  rw [add_mul,norm_smul,norm_smul,hv,one_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hz.2 (norm_nonneg _)) (hz.compare hd hr)

def discreteMode (M : Submodule ℂ (E × E)) (k m : ℕ) (α τ : ℝ)
    (F : ℂ → ℂ) (z : ℂ) : E →L[ℂ] E :=
  ((τ:ℂ)^m * F (diskPoint τ z)) • response k τ α (inverseAt M) (diskPoint τ z)

def continuousMode (M : Submodule ℂ (E × E)) (m : ℕ) (α : ℝ) (z : ℂ) : E →L[ℂ] E :=
  (z⁻¹)^m • inverseAt M (z^(α:ℂ))

theorem mode_scale (M : Submodule ℂ (E × E)) (k m : ℕ) (α : ℝ) (ht : 0 < τ) (hr : 0 < R)
    (φ : ℝ) (F : ℂ → ℂ) :
    (R:ℂ)^m • (discreteMode M k m α τ F (point R φ) - continuousMode M m α (point R φ)) =
      (((τ*R:ℝ):ℂ)^m * F (exp (-point (τ*R) φ))) • responseAt M α R (normal k (τ*R) φ) -
      ((direction φ)⁻¹)^m • responseAt M α R (direction φ) := by
  have hn := ofReal_ne_zero.mpr hr.ne'
  rw [discreteMode,continuousMode,smul_sub,smul_smul,smul_smul,response,fractional,
    symbol_on_ray k ht,diskPoint,neg_mul,point_scale,← mul_assoc,mul_comm ((R:ℂ)^m),
    ← mul_pow,← ofReal_mul,← mul_pow,show point R φ = (R:ℂ)*direction φ from rfl,
    mul_inv_rev,mul_left_comm (R:ℂ) ((direction φ)⁻¹),mul_inv_cancel₀ hn,mul_one]
  rfl

theorem scale_down {X : E →L[ℂ] E} (hr : 0 < R)
    (h : ‖(R:ℂ)^m • X‖ * R^α ≤ C * (τ*R)^k) :
    ‖X‖ ≤ C * τ^k * R^((k:ℝ)-m-α) := by
  rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,mul_pow] at h
  rw [Real.rpow_sub hr,Real.rpow_sub hr,Real.rpow_natCast,Real.rpow_natCast]
  have hx := Real.rpow_pos_of_pos hr α
  rw [← mul_div_assoc,le_div_iff₀ hx,← mul_div_assoc,le_div_iff₀ (pow_pos hr m)]
  linarith only [h]

variable [CompleteSpace E]

/-- A single estimate for a corrected mode with pole of order m.
The constant is independent of the grid and the contour radius. -/
theorem mode_order (h : Stable k α cfl β θ) (hm : sectorial M) (ha : 0 ≤ a) (hb : a < β)
    (hd : ContinuousOn F {(1:ℂ)}ᶜ) (hf : atOne k (defect k m F)) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ R φ : ℝ, 0 < τ → 0 < R → (τ*R,φ) ∈ region θ →
      smallStep M α cfl a τ →
      ‖discreteMode M k m α τ F (point R φ) - continuousMode M m α (point R φ)‖ ≤
        C * τ^k * R^((k:ℝ)-m-α) := by
  obtain ⟨C,hC,h₁⟩ := controlled_pair h hm ha hb
  obtain ⟨L,hL,h₂⟩ := scalar_order h hd hf
  obtain ⟨B,hB,h₃⟩ := order_transfer h (power_diff α)
  refine ⟨L*C+B*(C*C),by positivity,fun τ R φ ht hr hp hs => ?_⟩
  obtain ⟨hz,hd⟩ := h₁ _ _ _ ht hr hp hs
  apply scale_down (m := m) hr
  rw [mode_scale M k m α ht hr]
  have hv : ‖((direction φ)⁻¹)^m‖ = 1 := by rw [norm_pow,norm_inv,direction_unit,inv_one,one_pow]
  refine (weighted_compare hz hd hr hv).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_right (h₂ _ _ (mul_pos ht hr) hp) hC.le)
    (mul_le_mul_of_nonneg_right (h₃ _ _ hp) (mul_pos hC hC).le)).trans_eq ?_
  ring

#print axioms mode_order

end NonLocalLib.Application.H9Continue
