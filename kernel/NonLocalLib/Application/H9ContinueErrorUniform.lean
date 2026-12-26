module

public import NonLocalLib.Application.H9ContinueErrorInner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Uniform inverse bounds, including (42)

A single constant works for all step sizes under the same CFL
margin. The normalized symbol stays in a compact subset of the
slit plane. Its power can cross the negative axis only in the
exterior case treated in ErrorInner.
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

def responseAt (M : Submodule ℂ (E × E)) (α R : ℝ) (z : ℂ) :=
  inverseAt M (((R:ℂ)*z)^(α:ℂ))

def controlled (M : Submodule ℂ (E × E)) (α R C : ℝ) (z : ℂ) : Prop :=
  hasInverse M (((R:ℂ)*z)^(α:ℂ)) ∧ ‖responseAt M α R z‖ * R^α ≤ C

theorem weight_reduction (hz : z ∈ slitPlane) (hr : 0 < R)
    {L : ℝ} (hC : 0 < C) (hL : ‖(z^(α:ℂ))⁻¹‖ ≤ L)
    (hq : hasInverse M (((R:ℂ)*z)^(α:ℂ)) ∧
      ‖inverseAt M (((R:ℂ)*z)^(α:ℂ))‖ * ‖((R:ℂ)*z)^(α:ℂ)‖ ≤ C) :
    controlled M α R (C*L) z := by
  obtain ⟨hh,h⟩ := hq
  refine ⟨hh,?_⟩
  have hp := norm_pos_iff.mpr (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hz)) :
    z^(α:ℂ) ≠ 0)
  change ‖responseAt M α R z‖ * ‖((R:ℂ)*z)^(α:ℂ)‖ ≤ C at h
  rw [ofReal_mul_cpow hr.le,Complex.norm_mul,norm_cpow_real,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hr,← mul_assoc] at h
  rw [norm_inv] at hL
  exact (le_div_iff₀ hp |>.mpr h).trans (by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hL hC.le)

theorem controlled_pair [CompleteSpace E] (h : Stable k α cfl β θ) (hm : sectorial M)
    (ha : 0 ≤ a) (hb : a < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ R φ : ℝ, 0 < τ → 0 < R → (τ*R,φ) ∈ region θ →
      smallStep M α cfl a τ →
      controlled M α R C (normal k (τ*R) φ) ∧ controlled M α R C (direction φ) := by
  obtain ⟨D,hD,h₁⟩ := inner_bound h hm
  have hd : ContinuousOn (fun z : ℂ => (z^(α:ℂ))⁻¹) slitPlane :=
    (power_diff α).continuousOn.inv₀ fun _ hz =>
      cpow_ne_zero_iff.mpr (.inl (slitPlane_ne_zero hz))
  obtain ⟨L,hL,h₂⟩ := values_bounds h hd
  let C := max D (1-a/β)⁻¹
  have hC : 0 < C := hD.trans_le (le_max_left _ _)
  refine ⟨C*L,mul_pos hC hL,fun τ R φ ht hr hp hs => ?_⟩
  have hi (z : ℂ) (hz : z ∈ innerValues k α cfl β θ) : controlled M α R (C*L) z := by
    have hv := inner_values_subset k α cfl β θ hz
    apply weight_reduction (h.values_slit hv) hr hC (h₂ _ hv)
    exact ⟨(h₁ z hz R hr).1,(h₁ z hz R hr).2.trans (le_max_left _ _)⟩
  refine ⟨?_,hi _ (.inr ⟨φ,abs_le.mp (h.bounds hp).2.2,rfl⟩)⟩
  by_cases hh : cfl → ‖discrete k (point (τ*R) φ)‖^α ≤ β
  · exact hi _ (.inl ⟨(τ*R,φ),⟨hp,hh⟩,rfl⟩)
  push Not at hh
  have hx := exterior_bound ha hb ht hs hh.1 hh.2
  have hv : normal k (τ*R) φ ∈ values k θ := .inl ⟨(τ*R,φ),hp,rfl⟩
  exact weight_reduction (h.normal_slit hp) hr hC (h₂ _ hv)
    ⟨hx.1,hx.2.trans (le_max_right _ _)⟩

theorem controlled.compare (hz : controlled M α R C z) (hd : controlled M α R C d)
    (hr : 0 < R) :
    ‖responseAt M α R z - responseAt M α R d‖ * R^α ≤
      ‖z^(α:ℂ)-d^(α:ℂ)‖ * (C*C) := by
  have he := difference_bound hz.1 hd.1
  change ‖responseAt M α R z - responseAt M α R d‖ ≤
    ‖((R:ℂ)*z)^(α:ℂ)-((R:ℂ)*d)^(α:ℂ)‖ * (‖responseAt M α R z‖ * ‖responseAt M α R d‖) at he
  rw [ofReal_mul_cpow hr.le,ofReal_mul_cpow hr.le,← mul_sub,Complex.norm_mul,norm_cpow_real,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at he
  have hp := (Real.rpow_pos_of_pos hr α).le
  refine (mul_le_mul_of_nonneg_right he hp).trans ?_
  calc
    _ = ‖z^(α:ℂ)-d^(α:ℂ)‖ *
        ((‖responseAt M α R z‖ * R^α) * (‖responseAt M α R d‖ * R^α)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hz.2 hd.2
      (mul_nonneg (norm_nonneg _) hp) ((mul_nonneg (norm_nonneg _) hp).trans hz.2))
      (norm_nonneg _)

#print axioms controlled_pair

end NonLocalLib.Application.H9Continue
