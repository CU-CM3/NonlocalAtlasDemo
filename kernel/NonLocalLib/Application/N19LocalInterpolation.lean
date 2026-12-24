module

public import NonLocalLib.Application.N19LocalA2
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real
open scoped RealInnerProductSpace
namespace NonLocalLib.Application.N19.Local
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*} [Fintype ι]
    {u v A c p B D hx hy X Y : ℝ}

variable {b : ι → H} {l : ι → V}

def affineAverage (r : ℝ) (e : H) := r • e

lemma constant (R : H →ₗ[ℝ] V) (e : H)
    (avg : ∀ i, ⟪e,b i⟫ = 1) (partition : ∑ i, l i = R e) (r : ℝ) :
    action b l (affineAverage r e) = R (affineAverage r e) := by
  unfold action affineAverage
  rw [map_smul,← partition,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_left,avg,mul_one]

-- claim: N19-t4-6@2
/-- Weighted L² stability and both terms of the anisotropic error.
Here hₓ and hᵧ may be very different. The Poincaré input applies only
to approximation by a scalar on the whole patch. -/
theorem interior (h : Scaled b l A c)
    (R : H →ₗ[ℝ] V) (e w : H) (restrict : ∀ f, ‖R f‖ ≤ ‖f‖)
    (avg : ∀ i, ⟪e,b i⟫ = 1) (partition : ∑ i, l i = R e) :
    ‖action b l w‖ ≤ cost ι A c * ‖w‖ ∧
    ∀ (p hx hy X Y : ℝ), (∃ r : ℝ, ‖w-r • e‖ ≤ p * (hx*X + hy*Y)) →
    ‖R w-action b l w‖ ≤ (1+cost ι A c)*p * (hx*X + hy*Y) := by
  refine ⟨stable h.bounds w,?_⟩
  rintro p hx hy X Y ⟨r,hr⟩
  rw [mul_assoc]
  exact residual h.bounds R w _ restrict (constant R e avg partition r) hr

#print axioms interior

-- claim: N19-t4-9@2
/-- On cells touching the lateral or top boundary omit the shapes of
constrained vertices. Use a patch trace inequality instead of exactness
on constants. No shape partition or normalization is required. -/
theorem boundary (h : Scaled b l A c)
    (R : H →ₗ[ℝ] V) (w : H) (restrict : ∀ f, ‖R f‖ ≤ ‖f‖)
    (trace : ‖w‖ ≤ p * (hx*X + hy*Y)) :
    ‖R w-action b l w‖ ≤ (1+cost ι A c)*p * (hx*X + hy*Y) := by
  rw [mul_assoc]
  exact residual h.bounds R w 0 restrict (by simp [action]) (by simpa using trace)

#print axioms boundary
end NonLocalLib.Application.N19.Local
