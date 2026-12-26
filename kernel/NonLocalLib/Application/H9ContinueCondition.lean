module

public import NonLocalLib.Application.H9ContinueInterior
public import NonLocalLib.Application.H9ContinueRadial
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · The two stability tests in Condition 3.1

In the angle test, σ is an A(σ)-stability angle in the usual
boundary-locus formulation. The CFL test uses the lower bound
for every nonzero contact with the negative axis. No explicit
value of the nearest contact is needed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k : ℕ} {α β ρ τ δ R θ s : ℝ} {z u : ℂ} {cfl : Prop}

/-- The stability-angle branch, with α below π/(π−σ). -/
def angleTest (k : ℕ) (α : ℝ) : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ σ ≤ Real.pi/2 ∧ α < Real.pi/(Real.pi-σ) ∧
    ∀ z : ℂ, ‖z‖ = 1 → z ≠ 1 → |arg (bdf k z)| ≤ Real.pi-σ

/-- The CFL branch with margin γ and scaled radius β = τ^α r(A). -/
def stepTest (k : ℕ) (α β : ℝ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ z : ℂ, ‖z‖ = 1 → z ≠ 1 →
    (bdf k z)^(α:ℂ) ∉ slitPlane → β + γ ≤ ‖bdf k z‖^α

theorem angleTest.boundary (h : angleTest k α) (hk : 1 ≤ k) (hk' : k ≤ 6)
    (ha : 0 < α) (z : ℂ) (hz : ‖z‖ = 1) (hn : z ≠ 1) : safe k α False β z := by
  obtain ⟨σ,_,hs,hα,h⟩ := h
  left
  apply power_angle (slitPlane_ne_zero (bdf_closed hk hk' hz.le hn)) ha
  have hσ : 0 < Real.pi - σ := by linarith only [hs,Real.pi_pos]
  exact (mul_le_mul_of_nonneg_right (h z hz hn) ha.le).trans_lt (by
    rw [mul_comm]
    exact (lt_div_iff₀ hσ).mp hα)

theorem stepTest.boundary (h : stepTest k α β) (z : ℂ) (hz : ‖z‖ = 1) (hn : z ≠ 1) :
    safe k α True β z := by
  obtain ⟨γ,hγ,h⟩ := h
  by_cases hs : (bdf k z)^(α:ℂ) ∈ slitPlane
  · exact .inl hs
  exact .inr ⟨trivial,(lt_add_of_pos_right _ hγ).trans_le (h z hz hn hs)⟩

theorem tilt_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ θ in 𝓝 (Real.pi/2), Real.exp (2*tilt θ*Real.pi) ≤ 17/16 ∧
      Real.exp (tilt θ*Real.pi) ≤ 1+ε ∧ tilt θ*(Real.pi/2) ≤ ε := by
  have hc : ContinuousAt tilt (Real.pi/2) :=
    Real.continuous_cos.continuousAt.neg.div Real.continuous_sin.continuousAt (by simp)
  have hz : tilt (Real.pi/2) = 0 := by simp [tilt]
  have h₁ : ContinuousAt (fun θ => Real.exp (2*tilt θ*Real.pi)) (Real.pi/2) :=
    ((continuousAt_const.mul hc).mul continuousAt_const).rexp
  have h₂ : ContinuousAt (fun θ => Real.exp (tilt θ*Real.pi)) (Real.pi/2) :=
    (hc.mul continuousAt_const).rexp
  have h₃ : ContinuousAt (fun θ => tilt θ*(Real.pi/2)) (Real.pi/2) :=
    hc.mul continuousAt_const
  filter_upwards [h₁.tendsto.eventually_lt_const ( (show Real.exp (2*tilt (Real.pi/2)*Real.pi) < 17/16 by
    rw [hz]; norm_num)),h₂.tendsto.eventually_lt_const ( (show Real.exp (tilt (Real.pi/2)*Real.pi) < 1+ε by
    simpa [hz] using he)),h₃.tendsto.eventually_lt_const ( (show tilt (Real.pi/2)*(Real.pi/2) < ε by
    simpa [hz] using he))] with θ h₁ h₂ h₃
  exact ⟨le_of_lt h₁,le_of_lt h₂,le_of_lt h₃⟩

theorem stable_sheet (hk : 1 ≤ k) (hk' : k ≤ 6) (ha : 0 < α) (ha' : α < 2)
    (ht : ∀ z : ℂ, ‖z‖ = 1 → z ≠ 1 → safe k α cfl β z) :
    ∀ᶠ θ in 𝓝 (Real.pi/2), ∀ τ δ R : ℝ, Sector τ δ R θ →
      Real.exp (-(2*τ*R*Real.cos θ)) ≤ 17/16 ∧
      ∀ z ∈ sheet τ δ R θ, safe k α cfl β z := by
  obtain ⟨ε,he,h⟩ := safe_extended hk hk' ha ha' (safe_disc hk hk' ha ha' ht)
  filter_upwards [tilt_small he] with θ hθ
  intro τ δ R g
  have hthin : Real.exp (-(2*τ*R*Real.cos θ)) ≤ 17/16 := by rw [g.exponent]; exact hθ.1
  refine ⟨hthin,fun z hz => ?_⟩
  obtain ⟨h₁,h₂⟩ := g.sheet_bounds hz
  have hn : z ≠ 1 := g.no_pole hz
  have hs : bdf k z ∈ slitPlane := by
    have h' := g.symbol_slit hthin hk hk' z hz
    rwa [symbol,← ofReal_inv,positive_slit (inv_pos.mpr g.step)] at h'
  exact h _ (h₁.trans hθ.2.1) ((neg_le_neg hθ.2.2).trans h₂) hn hs

#print axioms stable_sheet

end NonLocalLib.Application.H9Continue
