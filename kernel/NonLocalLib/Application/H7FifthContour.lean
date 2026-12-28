module

public import NonLocalLib.Application.H7FifthSpectral

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Explicit contours with no free load functions or spectral measure
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open NonLocalLib.Application.H7.OneSided
open Real Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {K d θ α τ t R r φ : ℝ}
open NonLocalLib.Application.H9Continue
variable {L M J : ℂ → E} {μ : Measure ℝ}

open NonLocalLib.Kernel.SectorIntegral

/-- The contour expression used in the transfer argument. Its equality to the
trajectory error is a further mathematical assertion and is not part of this definition. -/
def contourError (smooth : Bool) (α τ t R θ : ℝ)
    (T U : E →ₗ[ℂ] E) (f g : E) : E :=
  (2*(π:ℂ)*Complex.I)⁻¹ •
    ((differencePart t R θ 0 (spatial smooth α T U f (resolve T f) (resolve U f))).value θ +
    (differencePart t R θ (discreteTime smooth τ (spectrum α τ) U (resolve U g))
      (exactTime smooth α U (resolve U g))).value θ)

-- claim: H7-t4-1@1
/-- All the analytic obligations of the contour interface for the explicit
expression, with orthogonality of the projected load. This does not identify a
solution of the time-dependent initial-value problem with the contour expression. -/
theorem explicit_contour [CompleteSpace E] (A : Narrow K d θ) (s : Sector τ t⁻¹ R θ)
    (ha : 0 < α) (ha' : α < 1) (S : Sectorial T K) (Q : Sectorial U K)
    (hg : inner ℂ g (f-g) = 0) (smooth : Bool) :
    Inversion T U f g (resolve T f) (resolve U f) (resolve U g) (spectrum α τ)
      smooth K τ t R θ α (contourError smooth α τ t R θ T U f g) := by
  have ht := inv_pos.mp s.radius
  have hK := zero_lt_one.trans_le A.size
  have p := canonical_spectral A s ha ha'
  have l := resolves S hK f
  have m := resolves Q hK f
  have j := resolves Q hK g
  exact ⟨hg,l,m,j,p,whole_space A ht ha.le ha'.le S Q l m smooth,
    finite_time A s p Q j smooth,whole_time A ht ha.le ha'.le Q j smooth,rfl⟩

def contourConstant (K θ D M : ℝ) :=
  contourCost θ * max ((1+gain K^2)*M) (timeCost K (budget D))

theorem contour_nonneg {D : ℝ} (A : Narrow K d θ) (hD : 1 ≤ D) (M : ℝ) :
    0 ≤ contourConstant K θ D M :=
  mul_nonneg A.contour ((A.cost hD).trans (le_max_right _ _))

theorem contour_estimate [CompleteSpace E] (A : Narrow K d θ) {D M : ℝ}
    (hD : 1 ≤ D) (clk : ClockBound D) (hm : 0 ≤ M)
    (ha : 0 < α) (ha' : α < 1) (ht : 0 < τ) (hτ : τ ≤ t) (hr : 0 ≤ r)
    (S : Sectorial T K) (Q : Sectorial U K) (e : ∀ x, ‖T x-U x‖ ≤ M*r*‖x‖)
    (hg : inner ℂ g (f-g) = 0) (smooth : Bool) :
    ‖contourError smooth α τ t (cutoffRadius τ θ) θ T U f g‖ ≤
      contourConstant K θ D M * (τ*t^(sigma smooth α-1) + r*t^(sigma smooth α-α))*‖f‖ := by
  have hp := ht.trans_le hτ
  have hl : τ*t⁻¹ ≤ π := by
    rw [← div_eq_mul_inv]
    exact ((div_le_one hp).mpr hτ).trans (by linarith [pi_gt_three])
  have sc := cutoff_sector ht (inv_pos.mpr hp) hl A.angle A.limit
  have b := explicit_contour A sc ha ha' S Q hg smooth
  apply (b.integrate A sc ha.le ha'.le hD clk S Q (mul_nonneg hm hr) e).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  let W := max ((1+gain K^2)*M) (timeCost K (budget D))
  rw [contourConstant,mul_assoc (contourCost θ) W]
  apply mul_le_mul_of_nonneg_left _ A.contour
  have x : (1+gain K^2)*M ≤ W := le_max_left _ _
  have y : timeCost K (budget D) ≤ W := le_max_right _ _
  linarith [mul_le_mul_of_nonneg_right x (show 0 ≤ r*t^(sigma smooth α-α) by positivity),
    mul_le_mul_of_nonneg_right y (show 0 ≤ τ*t^(sigma smooth α-1) by positivity)]

#print axioms explicit_contour
#print axioms contour_estimate

end NonLocalLib.Application.H7.Fifth
