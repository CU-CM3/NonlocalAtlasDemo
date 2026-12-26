module

public import NonLocalLib.Application.H9ContinueErrorKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Analytic remainder of the generating moments

This treats the top Taylor term in the remainder (9), which has
no row of starting corrections. On the scaled contour, uniformly
at the origin, γⱼ(exp(−x)) = j! / x^(j+1) + Hⱼ(x).
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r x C : ℝ} {z d : ℂ} {cfl : Prop}

def regularMoment : ℕ → ℂ → ℂ
  | 0 => dslope (ratio 1)⁻¹ 0
  | j+1 => -deriv (regularMoment j)

theorem discrete_one (z : ℂ) : discrete 1 z = 1-exp (-z) := by
  simp [discrete,bdf]

theorem ratio_regular (h : z = 0 ∨ exp (-z) ≠ 1) : ratio 1 z ≠ 0 := by
  rcases h with rfl|h
  · rw [ratio_one le_rfl]
    exact one_ne_zero
  · exact right_ne_zero_of_mul (show z * ratio 1 z ≠ 0 by
      rw [ratio_eq,discrete_one]
      exact sub_ne_zero.mpr h.symm)

theorem moment_analytic (j : ℕ) (h : z = 0 ∨ exp (-z) ≠ 1) :
    AnalyticAt ℂ (regularMoment j) z := by
  induction j with
  | zero =>
    have hd : Differentiable ℂ (discrete 1) := fun y => (discrete_deriv 1 y).differentiableAt
    have ha : AnalyticAt ℂ (ratio 1) z := (hd.analyticAt z).dslope 0
    exact (ha.inv (ratio_regular h)).dslope 0
  | succ j ih => exact ih.deriv.neg

theorem principal_deriv (j : ℕ) (hz : z ≠ 0) :
    HasDerivAt (fun y : ℂ => (j.factorial:ℂ)*(y⁻¹)^(j+1))
      (-((j+1).factorial:ℂ)*(z⁻¹)^(j+2)) z := by
  have h : HasDerivAt (fun y : ℂ => y⁻¹) (-(1:ℂ)/z^2) z := (hasDerivAt_id' z).inv hz
  convert (h.fun_pow (j+1)).const_mul (j.factorial:ℂ) using 1
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  rw [pow_add]
  field_simp

theorem weighted_moment_deriv (j : ℕ) (h : exp (-z) ≠ 1) :
    HasDerivAt (fun y => moment j (exp (-y))) (-moment (j+1) (exp (-z))) z := by
  have hd := (moment_differentiable j).differentiableAt
    (isClosed_singleton.isOpen_compl.mem_nhds (show exp (-z) ∈ {(1:ℂ)}ᶜ from h))
  have hc : HasDerivAt (fun y => moment j (exp (-y)))
      (deriv (moment j) (exp (-z)) * (exp (-z)*(-1))) z :=
    hd.hasDerivAt.comp z (hasDerivAt_id' z).neg.cexp
  rw [show -moment (j+1) (exp (-z)) = deriv (moment j) (exp (-z)) * (exp (-z)*(-1)) by
    simp only [moment]
    ring]
  exact hc

theorem moment_expansion (j : ℕ) (hz : z ≠ 0) (h : exp (-z) ≠ 1) :
    moment j (exp (-z)) = (j.factorial:ℂ)*(z⁻¹)^(j+1) + regularMoment j z := by
  induction j generalizing z with
  | zero =>
    have h₁ := sub_smul_dslope (ratio 1)⁻¹ 0 z
    rw [sub_zero,smul_eq_mul,Pi.inv_apply,Pi.inv_apply,ratio_one le_rfl,inv_one] at h₁
    simp only [moment,regularMoment,Nat.factorial_zero,Nat.cast_one,one_mul,zero_add,pow_one,one_div]
    rw [← discrete_one,← ratio_eq,mul_inv_rev]
    apply mul_left_cancel₀ hz
    rw [mul_left_comm,mul_inv_cancel₀ hz,mul_one,mul_add,mul_inv_cancel₀ hz,h₁]
    ring
  | succ j ih =>
    have he : (fun y => moment j (exp (-y))) =ᶠ[𝓝 z]
        fun y => (j.factorial:ℂ)*(y⁻¹)^(j+1) + regularMoment j y := by
      have hc : ContinuousAt (fun y : ℂ => exp (-y)) z := by fun_prop
      filter_upwards [continuousAt_id.eventually_ne hz,hc.eventually_ne h] with y hy hy'
      exact ih hy hy'
    have hd := (principal_deriv j hz).add
      (moment_analytic j (.inr h)).differentiableAt.hasDerivAt
    have heq := (weighted_moment_deriv j h).unique (hd.congr_of_eventuallyEq he)
    rw [regularMoment,Pi.neg_apply,← neg_inj,heq]
    ring

theorem regularMoment_bound (a : Stable k α cfl β θ) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r φ : ℝ, (r,φ) ∈ region θ → ‖regularMoment j (point r φ)‖ ≤ C := by
  let D := (fun p : ℝ × ℝ => point p.1 p.2) '' region θ
  have hc : IsCompact D := (region_compact θ).image (by unfold point direction; fun_prop)
  have hd : ContinuousOn (regularMoment j) D := by
    rintro _ ⟨⟨r,φ⟩,hp,rfl⟩
    apply ContinuousAt.continuousWithinAt
    apply AnalyticAt.continuousAt (𝕜 := ℂ)
    apply moment_analytic
    rcases (a.bounds (r := r) (φ := φ) hp).1.eq_or_lt with h|h
    · left
      simp [point,h.symm]
    · exact .inr (a.image_ne hp h)
  obtain ⟨C,h⟩ := hc.exists_bound_of_continuousOn hd
  exact ⟨max 1 C,lt_max_of_lt_left zero_lt_one,
    fun r φ hp => (h _ ⟨(r,φ),hp,rfl⟩).trans (le_max_right _ _)⟩

#print axioms moment_expansion

end NonLocalLib.Application.H9Continue
