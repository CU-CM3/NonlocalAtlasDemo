module

public import NonLocalLib.Kernel.CaputoCell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H8 · Centered second differences up to the boundary

Stynes, O'Riordan and Gracia (2017), (3.3a), PDF pp. 7–8.
Use a third-degree Taylor polynomial on a single stencil and
apply the mean value estimate four times to the residuals.
A stencil endpoint may be on the boundary.
-/

public section
namespace NonLocalLib.Application.H8Complete
open NonLocalLib.Kernel.CaputoCell Set

variable {x h C : ℝ} {u v w y z : ℝ → ℝ}

/-- Lower the order of a Taylor remainder by one derivative.
Here P is the polynomial for u, Q its derivative. -/
theorem integrate_remainder (hh : 0 < h) (hc : 0 ≤ C)
    (hu : ContinuousOn u (Icc (x-h) (x+h)))
    (hd : ∀ s ∈ Ioo (x-h) (x+h), HasDerivAt u (v s) s) (P Q : ℝ → ℝ)
    (hp : ∀ t, HasDerivAt P (Q t) t)
    (base : P x = u x)
    (bound : ∀ s ∈ Ioo (x-h) (x+h), |v s-Q s| ≤ C) :
    ∀ s ∈ Icc (x-h) (x+h), |u s-P s| ≤ C*h := by
  have hp' : Continuous P := continuous_iff_continuousAt.mpr fun t => (hp t).continuousAt
  intro s hs
  have hx : x ∈ Icc (x-h) (x+h) := ⟨by linarith, by linarith⟩
  have h₀ := change_of_deriv (hu.sub hp'.continuousOn)
    (v := fun t => v t-Q t) (fun t ht => (hd t ht).sub (hp t)) bound hs hx
  rw [Pi.sub_apply, Pi.sub_apply, base, sub_self, sub_zero] at h₀
  exact h₀.trans (mul_le_mul_of_nonneg_left
    (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩) hc)

/-- Cubic Taylor estimate with continuous derivative data on
the closed stencil and no endpoint differentiability assumptions. -/
theorem cubic_remainder (hh : 0 < h) (hc : 0 ≤ C)
    (h₀ : Slice u v (x-h) (x+h)) (h₁ : Slice v w (x-h) (x+h))
    (h₂ : Slice w y (x-h) (x+h)) (h₃ : ∀ s ∈ Ioo (x-h) (x+h), HasDerivAt y (z s) s)
    (bound : ∀ s ∈ Ioo (x-h) (x+h), |z s| ≤ C) :
    ∀ s ∈ Icc (x-h) (x+h),
      |u s - (u x + v x*(s-x) + w x*(s-x)^2/2 + y x*(s-x)^3/6)| ≤ C*h^4 := by
  let P₀ := fun s => u x + v x*(s-x) + w x*(s-x)^2/2 + y x*(s-x)^3/6
  let P₁ := fun s => v x + w x*(s-x) + y x*(s-x)^2/2
  let P₂ := fun s => w x + y x*(s-x)
  let P₃ := fun _ : ℝ => y x
  have d (s : ℝ) := (hasDerivAt_id' s).sub_const x
  have d₂ (s : ℝ) : HasDerivAt P₂ (P₃ s) s := by
    simpa only [P₂, P₃, mul_one] using ((d s).const_mul (y x)).const_add (w x)
  have d₁ (s : ℝ) : HasDerivAt P₁ (P₂ s) s := by
    have h' := (((d s).const_mul (w x)).const_add (v x)).add
      ((((d s).pow 2).const_mul (y x)).div_const 2)
    convert h' using 1
    unfold P₂
    ring
  have d₀ (s : ℝ) : HasDerivAt P₀ (P₁ s) s := by
    have h' := ((((d s).const_mul (v x)).const_add (u x)).add
      ((((d s).pow 2).const_mul (w x)).div_const 2)).add
      ((((d s).pow 3).const_mul (y x)).div_const 6)
    convert h' using 1
    unfold P₁
    ring
  have e₃ := integrate_remainder hh hc h₂.slope h₃ P₃ (fun _ => 0)
    (fun s => hasDerivAt_const s (y x)) rfl
    (by simpa only [sub_zero] using bound)
  have e₂ := integrate_remainder hh (by positivity) h₂.value h₂.deriv P₂ P₃ d₂
    (by simp [P₂]) (fun s hs => e₃ s ⟨hs.1.le, hs.2.le⟩)
  have e₁ := integrate_remainder hh (by positivity) h₁.value h₁.deriv P₁ P₂ d₁
    (by simp [P₁]) (fun s hs => e₂ s ⟨hs.1.le, hs.2.le⟩)
  have e₀ := integrate_remainder hh (by positivity) h₀.value h₀.deriv P₀ P₁ d₀
    (by simp [P₀]) (fun s hs => e₁ s ⟨hs.1.le, hs.2.le⟩)
  intro s hs
  exact (e₀ s hs).trans_eq (by ring)

/-- Uniform form of (3.3a). Symmetry cancels both odd terms. -/
theorem centered (hh : 0 < h) (hc : 0 ≤ C)
    (h₀ : Slice u v (x-h) (x+h)) (h₁ : Slice v w (x-h) (x+h))
    (h₂ : Slice w y (x-h) (x+h)) (h₃ : ∀ s ∈ Ioo (x-h) (x+h), HasDerivAt y (z s) s)
    (bound : ∀ s ∈ Ioo (x-h) (x+h), |z s| ≤ C) :
    |(u (x-h) - 2*u x + u (x+h))/h^2 - w x| ≤ 2*C*h^2 := by
  have hspan : x-h ≤ x+h := by linarith
  have hr := cubic_remainder hh hc h₀ h₁ h₂ h₃ bound
  have left := abs_le.mp (hr _ (left_mem_Icc.mpr hspan))
  have right := abs_le.mp (hr _ (right_mem_Icc.mpr hspan))
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    linarith [left.1, right.1]
  · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    linarith [left.2, right.2]

#print axioms centered

end NonLocalLib.Application.H8Complete
