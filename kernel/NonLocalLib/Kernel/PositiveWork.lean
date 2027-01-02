module

public import NonLocalLib.Kernel.Variational
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive work forms with a null space

A diagonal bound controls the entire form, even if some nonzero fields
have zero energy. For an affine constraint the energy estimate keeps
the size of the load separate from that of the prescribed data.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.PositiveWork

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cauchy–Schwarz obtained from nonnegativity of the quadratic on
a line. This includes the case of a null direction. -/
theorem schwarz (b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (symm : ∀ x y, b x y = b y x)
    (pos : ∀ x, 0 ≤ b x x) (x y : E) :
    |b x y| ≤ Real.sqrt (b x x) * Real.sqrt (b y y) := by
  have h (t : ℝ) : 0 ≤ b x x * (t * t) + 2 * b x y * t + b y y := by
    have h₀ := pos (t • x + y)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, symm y x] at h₀
    linarith only [h₀]
  have d := discrim_le_zero h
  unfold discrim at d
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (pos x)]
  apply Real.sqrt_le_sqrt
  linarith only [d]

/-- On a Hilbert space a symmetric nonnegative form bounded on the
diagonal has a continuous realization agreeing everywhere with it. -/
theorem continuous_realization (b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (symm : ∀ x y, b x y = b y x) (pos : ∀ x, 0 ≤ b x x)
    (C : ℝ) (upper : ∀ x, Real.sqrt (b x x) ≤ C * ‖x‖) :
    ∃ B : E →L[ℝ] E →L[ℝ] ℝ, ∀ x y, B x y = b x y := by
  have est (x y : E) : ‖b x y‖ ≤ C ^ 2 * ‖x‖ * ‖y‖ := by
    rw [Real.norm_eq_abs]
    apply (schwarz b symm pos x y).trans
    refine (mul_le_mul (upper x) (upper y) (Real.sqrt_nonneg _)
      ((Real.sqrt_nonneg _).trans (upper x))).trans_eq ?_
    ring
  exact ⟨b.mkContinuous₂ _ est, fun _ _ => rfl⟩

/-- Orthogonality to a zero-energy field follows from the form, with
no separate assumption on its pointwise representation. -/
theorem null_pair (b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (symm : ∀ x y, b x y = b y x)
    (pos : ∀ x, 0 ≤ b x x) {z : E} (hz : b z z = 0) (x : E) : b x z = 0 := by
  have h := schwarz b symm pos x z
  rw [hz, Real.sqrt_zero, mul_zero, abs_nonpos_iff] at h
  exact h

/-- If the equation holds on the difference between a solution and
a lift, the squared energy is at most the sum of the squares of the
dual load bound and the lift energy. No minimizing lift is required. -/
theorem lift_estimate (B : E →L[ℝ] E →L[ℝ] ℝ) (symm : ∀ x y, B x y = B y x)
    (pos : ∀ x, 0 ≤ B x x) (u g : E) (m : ℝ)
    (test : B u (u - g) ≤ m * Real.sqrt (B (u - g) (u - g))) :
    B u u ≤ m ^ 2 + B g g := by
  have h := sq_nonneg (m - Real.sqrt (B (u - g) (u - g)))
  rw [sub_sq, Real.sq_sqrt (pos _)] at h
  have h' : 2 * B u (u - g) ≤ m ^ 2 + B (u - g) (u - g) := by
    linarith only [test, h]
  simp only [map_sub] at h'
  change 2 * (B u u - B u g) ≤ m ^ 2 + ((B u u - B g u) - (B u g - B g g)) at h'
  rw [symm g u] at h'
  linarith only [h']

#print axioms schwarz
#print axioms continuous_realization
#print axioms null_pair
#print axioms lift_estimate

end NonLocalLib.Kernel.PositiveWork
