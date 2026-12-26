module

public import NonLocalLib.Application.H7ContinueTime
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Homogeneous semidiscrete and fully discrete equations

The space E carries the L² inner product on X_h. No bound on
the discrete Laplacian, mesh size, or number of modes is imposed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Set MeasureTheory Real Finset NonLocalLib.Kernel.CaputoCell
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {α τ T μ : ℝ} {N n : ℕ} {A : E →ₗ[ℝ] E} {u du : ℝ → E} {v : ℕ → E}

/-- The two equations (2.5) and (2.8), with the classical solution
at positive times and its actual Caputo integral. No derivative at
zero or uniform-in-time regularity estimates are hypotheses. -/
structure Evolution (α τ T : ℝ) (N : ℕ) (A : E →ₗ[ℝ] E)
    (u du : ℝ → E) (v : ℕ → E) : Prop where
  order : 0 < α
  subunit : α < 1
  step : 0 < τ
  last : τ * (N:ℝ) ≤ T
  cont : ContinuousOn u (Icc 0 T)
  deriv : ∀ t ∈ Ioc 0 T, HasDerivAt u (du t) t
  finite : ∀ t ∈ Ioc 0 T, IntervalIntegrable (fun s => kernel α t s • du s) volume 0 t
  semidiscrete : ∀ t ∈ Ioc 0 T,
    (Gamma (1-α))⁻¹ • (∫ s in (0:ℝ)..t, kernel α t s • du s) + A (u t) = 0
  initial : v 0 = u 0
  l1 : ∀ j < N, b α 0 • v (j+1) + τ^α • A (v (j+1)) =
    b α j • v 0 + ∑ i ∈ range j, (b α (j-(i+1))-b α (j-i)) • v (i+1)

/-- Test both equations against a normalized or unnormalized
eigenvector. All scalar continuity and integrability follow by
projection, including interchange with the Caputo integral. -/
theorem Evolution.project [FiniteDimensional ℝ E]
    (h : Evolution α τ T N A u du v) (hA : A.IsSymmetric)
    (e : E) (hev : A e = μ • e) (hμ : 0 ≤ μ) (hn : 0 < n) (hn' : n ≤ N) :
    |⟪e, u (τ*n)-v n⟫| ≤ K α * (τ * (τ*n)^(-1:ℝ)) * |⟪e, u 0⟫| ∧
    |⟪e, u (τ*n)-v n⟫| ≤ K α * Gamma (1-α) * (τ * (τ*n)^(α-1)) * |⟪e, A (u 0)⟫| := by
  let _ := FiniteDimensional.completeSpace ℝ E
  have hAe (x : E) : ⟪e,A x⟫ = μ * ⟪e,x⟫ := by
    rw [← hA,hev,real_inner_smul_left]
  have hd (t : ℝ) (ht : t ∈ Ioc 0 T) :
      HasDerivAt (fun s => ⟪e,u s⟫) ⟪e,du t⟫ t := by
    simpa only [inner_zero_left,add_zero] using
      (hasDerivAt_const t e).inner ℝ (h.deriv t ht)
  have hi (t : ℝ) (ht : t ∈ Ioc 0 T) :
      IntervalIntegrable (fun s => kernel α t s * ⟪e,du s⟫) volume 0 t := by
    rw [intervalIntegrable_iff]
    have hh := (innerSL ℝ e).integrable_comp (intervalIntegrable_iff.mp (h.finite t ht))
    simpa only [IntegrableOn,innerSL_apply_apply,real_inner_smul_right] using hh
  have he (t : ℝ) (ht : t ∈ Ioc 0 T) :
      caputo α t (fun s => ⟪e,du s⟫) + μ * ⟪e,u t⟫ = 0 := by
    have he := congrArg (fun w => ⟪e,w⟫) (h.semidiscrete t ht)
    rw [inner_add_right,real_inner_smul_right,hAe,inner_zero_right] at he
    have hh := (innerSL ℝ e).intervalIntegral_comp_comm (h.finite t ht)
    simp only [innerSL_apply_apply,real_inner_smul_right] at hh
    rw [caputo,hh,div_eq_inv_mul]
    exact he
  have hs (j : ℕ) (hj : j < N) :
      b α 0 * ⟪e,v (j+1)⟫ + τ^α * (μ * ⟪e,v (j+1)⟫) =
        b α j * ⟪e,v 0⟫ + ∑ i ∈ range j, (b α (j-(i+1))-b α (j-i)) * ⟪e,v (i+1)⟫ := by
    simpa only [inner_add_right,real_inner_smul_right,inner_sum,hAe] using
      congrArg (fun w => ⟪e,w⟫) (h.l1 j hj)
  rw [inner_sub_right,hAe]
  exact scalar_time (v := fun j => ⟪e,v j⟫) (u := fun s => ⟪e,u s⟫)
    (du := fun s => ⟪e,du s⟫) h.order h.subunit hμ h.step h.last
    (continuousOn_const.inner h.cont) hd hi he (by rw [h.initial]) hs hn hn'

#print axioms Evolution.project

end NonLocalLib.Application.H7Continue
