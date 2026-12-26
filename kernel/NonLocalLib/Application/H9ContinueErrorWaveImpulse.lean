module

public import NonLocalLib.Application.H9ContinueErrorImpulse
public import NonLocalLib.Application.H9ContinueErrorPointwise
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · The extra differentiated primitive in the diffusion-wave remainder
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

theorem continuous_mode_bound (h : Stable k α cfl β θ) (hm : sectorial M) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∀ R φ : ℝ, 0 < R → |φ| ≤ θ →
      ‖continuousMode M m α (point R φ)‖ ≤ C * R^(-(m:ℝ)-α) := by
  obtain ⟨C,hC,h₁⟩ := inner_bound h hm
  refine ⟨C,hC,fun m R φ hr hφ => ?_⟩
  have hz : direction φ ∈ innerValues k α cfl β θ := .inr ⟨φ,abs_le.mp hφ,rfl⟩
  have ht : ‖inverseAt M (point R φ ^ (α:ℂ))‖ * ‖point R φ ^ (α:ℂ)‖ ≤ C :=
    (h₁ _ hz R hr).2
  rw [norm_cpow_real,point_norm hr.le] at ht
  rw [continuousMode,norm_smul,norm_pow,norm_inv,point_norm hr.le,inv_pow,
    Real.rpow_sub hr,Real.rpow_neg hr.le,Real.rpow_natCast,← mul_div_assoc,
    le_div_iff₀ (Real.rpow_pos_of_pos hr _),mul_assoc,mul_comm C]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

def waveImpulse (M : Submodule ℂ (E × E)) (k : ℕ) (α τ ξ : ℝ) (z : ℂ) :=
  symbol k τ (diskPoint τ z) • shiftedDiscrete M k α τ ξ z

def waveExact (M : Submodule ℂ (E × E)) (k : ℕ) (α τ ξ : ℝ) (z : ℂ) :=
  z • shiftedExact M k α τ ξ z

theorem multiplier_error (x y : ℂ) (P Q : E →L[ℂ] E) :
    ‖x • P - y • Q‖ ≤ ‖x‖ * ‖P-Q‖ + ‖x-y‖ * ‖Q‖ := by
  have he : x • P - y • Q = x • (P-Q)+(x-y) • Q := by
    rw [smul_sub,sub_smul]
    abel
  rw [he,← norm_smul,← norm_smul]
  exact norm_add_le _ _

theorem shifted_wave_operator [CompleteSpace E] (h : Stable k α cfl β θ) (hm : sectorial M)
    (ha : 0 ≤ a) (hb : a < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ R φ ξ : ℝ, 0 < τ → 0 < R → (τ*R,φ) ∈ region θ →
      smallStep M α cfl a τ → ξ ∈ Icc (0:ℝ) 1 →
      ‖waveImpulse M k α τ ξ (point R φ) - waveExact M k α τ ξ (point R φ)‖ ≤
        C * τ^k * R^(1-α) := by
  obtain ⟨C,hC,h₁⟩ := shifted_operator h hm ha hb
  obtain ⟨L,hL,h₂⟩ := continuous_mode_bound h hm
  obtain ⟨_,B,_,hB,h₃⟩ := size_symbol h
  obtain ⟨D,hD,h₄⟩ := order_symbol h
  let G := Real.exp (cutoffRadius 1 θ)
  have hG : 0 < G := Real.exp_pos _
  refine ⟨B*C+D*(G*L),by positivity,fun τ R φ ξ ht hr hp hs hξ => ?_⟩
  have he : ((τ*ξ:ℝ):ℂ)*point R φ = (ξ:ℂ)*point (τ*R) φ := by
    rw [ofReal_mul,mul_comm (τ:ℂ),mul_assoc,point_scale]
  have hq : ‖shiftedExact M k α τ ξ (point R φ)‖ ≤ G * (L * R^(-(k:ℝ)-α)) := by
    rw [shiftedExact,norm_smul,he]
    exact mul_le_mul (shifted_exponential h hp hξ) (h₂ k R φ hr (h.bounds hp).2.2)
      (norm_nonneg _) hG.le
  refine (multiplier_error _ _ _ _).trans ?_
  refine (add_le_add
    (mul_le_mul (h₃ _ _ _ ht hr hp).2 (h₁ _ _ _ _ ht hr hp hs hξ)
      (norm_nonneg _) (mul_pos hB hr).le)
    (mul_le_mul (h₄ _ _ _ ht hr hp) hq (norm_nonneg _) (by positivity))).trans_eq ?_
  rw [Real.rpow_neg hr.le,Real.rpow_sub hr,Real.rpow_neg hr.le,Real.rpow_natCast,
    Real.rpow_sub hr,Real.rpow_one,pow_succ]
  have hR := Real.rpow_pos_of_pos hr α
  field_simp

#print axioms shifted_wave_operator

end NonLocalLib.Application.H9Continue
