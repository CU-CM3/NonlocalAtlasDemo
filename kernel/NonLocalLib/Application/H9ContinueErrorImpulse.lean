module

public import NonLocalLib.Application.H9ContinueErrorShifted
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Operator estimates for the shifted compatible remainder

The shift ξ is measured backwards from the next grid point. The
reference kernel retains exp(τξz), which is essential for a bound
uniform in the source time. The diffusion-wave integral has one
additional BDF multiplier.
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

variable {ξ : ℝ}

def shiftedExact (M : Submodule ℂ (E × E)) (k : ℕ) (α τ ξ : ℝ) (z : ℂ) :=
  exp (((τ*ξ:ℝ):ℂ)*z) • continuousMode M k α z

def shiftedDiscrete (M : Submodule ℂ (E × E)) (k : ℕ) (α τ ξ : ℝ) (z : ℂ) :=
  discreteMode M k k α τ (shiftedMoment k ξ) z

theorem shift_scale (M : Submodule ℂ (E × E)) (k : ℕ) (α ξ : ℝ) (ht : 0 < τ) (hr : 0 < R)
    (φ : ℝ) :
    (R:ℂ)^k • (shiftedDiscrete M k α τ ξ (point R φ) - shiftedExact M k α τ ξ (point R φ)) =
      (((τ*R:ℝ):ℂ)^k * shiftedMoment k ξ (exp (-point (τ*R) φ))) •
        responseAt M α R (normal k (τ*R) φ) -
      (((direction φ)⁻¹)^k * exp ((ξ:ℂ)*point (τ*R) φ)) • responseAt M α R (direction φ) := by
  have hn := ofReal_ne_zero.mpr hr.ne'
  have he : ((τ*ξ:ℝ):ℂ)*point R φ = (ξ:ℂ)*point (τ*R) φ := by
    rw [ofReal_mul,mul_comm (τ:ℂ),mul_assoc,point_scale]
  rw [shiftedDiscrete,shiftedExact,smul_sub,smul_comm ((R:ℂ)^k) (exp _),he,
    discreteMode,continuousMode,smul_smul ((R:ℂ)^k),smul_smul ((R:ℂ)^k),response,fractional,
    symbol_on_ray k ht,diskPoint,neg_mul,point_scale,← mul_assoc,mul_comm ((R:ℂ)^k),
    ← mul_pow,← ofReal_mul,← mul_pow,show point R φ = (R:ℂ)*direction φ from rfl,
    mul_inv_rev,mul_left_comm (R:ℂ) ((direction φ)⁻¹),mul_inv_cancel₀ hn,mul_one,
    smul_comm (exp _),smul_smul]
  rfl

theorem shifted_exponential (a : Stable k α cfl β θ) (hp : (r,φ) ∈ region θ)
    (hξ : ξ ∈ Icc (0:ℝ) 1) : ‖exp ((ξ:ℂ)*point r φ)‖ ≤ Real.exp (cutoffRadius 1 θ) := by
  obtain ⟨hr,hr',_⟩ := a.bounds hp
  refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
  rw [Complex.norm_mul,Complex.norm_of_nonneg hξ.1,point_norm hr]
  exact (mul_le_of_le_one_left hr hξ.2).trans hr'

theorem weighted_compare' (hz : controlled M α R C z) (hd : controlled M α R C d)
    (hr : 0 < R) (u v : ℂ) :
    ‖u • responseAt M α R z - v • responseAt M α R d‖ * R^α ≤
      ‖u-v‖*C + ‖v‖ * (‖z^(α:ℂ)-d^(α:ℂ)‖ * (C*C)) := by
  have he : u • responseAt M α R z - v • responseAt M α R d =
      (u-v) • responseAt M α R z + v • (responseAt M α R z - responseAt M α R d) := by
    rw [sub_smul,smul_sub]
    abel
  rw [he]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.rpow_pos_of_pos hr α).le).trans ?_
  rw [add_mul,norm_smul,norm_smul,mul_assoc,mul_assoc ‖v‖]
  exact add_le_add (mul_le_mul_of_nonneg_left hz.2 (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hz.compare hd hr) (norm_nonneg _))

variable [CompleteSpace E]

theorem shifted_operator (h : Stable k α cfl β θ) (hm : sectorial M) (ha : 0 ≤ a) (hb : a < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ R φ ξ : ℝ, 0 < τ → 0 < R → (τ*R,φ) ∈ region θ →
      smallStep M α cfl a τ → ξ ∈ Icc (0:ℝ) 1 →
      ‖shiftedDiscrete M k α τ ξ (point R φ) - shiftedExact M k α τ ξ (point R φ)‖ ≤
        C * τ^k * R^(-α) := by
  obtain ⟨C,hC,h₁⟩ := controlled_pair h hm ha hb
  obtain ⟨L,hL,h₂⟩ := shifted_order h
  obtain ⟨B,hB,h₃⟩ := order_transfer h (power_diff α)
  let G := Real.exp (cutoffRadius 1 θ)
  have hG : 0 < G := Real.exp_pos _
  refine ⟨L*C+G*(B*(C*C)),by positivity,fun τ R φ ξ ht hr hp hs hξ => ?_⟩
  obtain ⟨hz,hd⟩ := h₁ _ _ _ ht hr hp hs
  rw [show -α = (k:ℝ)-k-α by ring]
  apply scale_down (m := k) hr
  rw [shift_scale M k α ξ ht hr]
  have hv : ‖((direction φ)⁻¹)^k * exp ((ξ:ℂ)*point (τ*R) φ)‖ ≤ G := by
    rw [Complex.norm_mul,norm_pow,norm_inv,direction_unit,inv_one,one_pow,one_mul]
    exact shifted_exponential h hp hξ
  refine (weighted_compare' hz hd hr _ _).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_right (h₂ _ _ _ (mul_pos ht hr) hp hξ) hC.le)
    (mul_le_mul hv (mul_le_mul_of_nonneg_right (h₃ _ _ hp) (mul_pos hC hC).le)
      (by positivity) hG.le)).trans_eq ?_
  ring

#print axioms shifted_operator

end NonLocalLib.Application.H9Continue
