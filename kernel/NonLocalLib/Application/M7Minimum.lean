module

public import NonLocalLib.Kernel.WeakMinimum
import Mathlib.Tactic.Ring

/-!
# M7 · Direct minimization on a single time slab

The positive part can include the nonnegative multiplication term and the
inverse-Laplacian penalty. Symmetric convolution enters with a negative sign.
-/

public section
namespace NonLocalLib.Application.M7
open NonLocalLib.Kernel.WeakMinimum

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

-- claim: M7-result-2@1
/-- Proposition 3.1 and Theorem 3.4, pp. 12–14. Construct a minimizer and
the mass-constrained variational inequality in a real Hilbert space, allowing
an indefinite total form. The admissible box with fixed mass must be closed,
convex, bounded and contain the previous state. Weak continuity of the
convolution quadratic on this set is an input. No small time step is needed. -/
theorem stepExists {K : Set Z} {old : Z} (admissible : old ∈ K)
    (closed : IsClosed K) (cv : Convex ℝ K) {R : ℝ} (bound : ∀ z ∈ K, ‖z‖ ≤ R)
    (B J : Z →L[ℝ] Z →L[ℝ] ℝ) (f : StrongDual ℝ Z)
    (bs : ∀ u v, B u v = B v u) (js : ∀ u v, J u v = J v u)
    (pos : ∀ z, 0 ≤ B z z)
    (weak : ContinuousOn (fun w => J (point w) (point w)) (point ⁻¹' K)) :
    ∃ u ∈ K, IsMinOn (fun z => (B - J) z z / 2 - f z) K u ∧
      ∀ v ∈ K, f (v - u) ≤ (B - J) u (v - u) := by
  let F := fun z => (B - J) z z / 2 - f z
  have lower : LowerSemicontinuousOn (fun w => F (point w)) (point ⁻¹' K) := by
    have j : ContinuousOn (fun w => -(J (point w) (point w) / 2)) (point ⁻¹' K) :=
      (weak.div_const 2).neg
    have eq : (fun w => F (point w)) =
        (fun w => B (point w) (point w) / 2 - f (point w) + -(J (point w) (point w) / 2)) := by
      funext w
      change (B (point w) (point w) - J (point w) (point w)) / 2 - f (point w) = _
      ring
    rw [eq]
    exact ((quadratic B bs pos f).lowerSemicontinuousOn _).add j.lowerSemicontinuousOn
  obtain ⟨u, hu, opt⟩ := minimum closed cv F admissible (fun z hz _ => bound z hz) lower
  refine ⟨u, hu, opt, firstVariation (B - J) f ?_ cv hu opt⟩
  intro x y
  change B x y - J x y = B y x - J y x
  rw [bs x y, js x y]

#print axioms stepExists

end NonLocalLib.Application.M7
