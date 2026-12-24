module

public import NonLocalLib.Application.N10Truncation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Global extension estimate on a weighted cylinder

Use Slices with μ = y^α dy on the positive half-line, k = √λ₁,
G = ℍˢ(Ω) and d = dₛ. B is a fixed trace bound on the untruncated
space. The subspace M encodes the top condition by zero extension.
The proof includes the logarithmic choice of the height.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory
open scoped RealInnerProductSpace
namespace NonLocalLib.Application.N19.Extension
open NonLocalLib.Application.N10.Cylinder

variable {E X H G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {μ : Measure ℝ} {Y k B d ε : ℝ}

def prefactor (k B d : ℝ) := 1 + √(2 * (2 + 8 / k^2)) * d * B

def height (k B d ε : ℝ) := 4 * log (prefactor k B d / ε) / k

lemma prefactor_pos (hk : 0 < k) (hd : 0 < d) (hb : 0 < B) :
    0 < prefactor k B d := by
  unfold prefactor
  positivity

lemma chosen (hk : 0 < k) (hd : 0 < d) (hb : 0 < B) (he : 0 < ε)
    (cut : height k B d ε ≤ Y) : prefactor k B d * exp (-k*Y/4) ≤ ε := by
  rw [height,div_le_iff₀ hk] at cut
  have a := prefactor_pos hk hd hb
  have h : -k*Y/4 ≤ log (ε / prefactor k B d) := by
    rw [log_div he.ne' a.ne']
    rw [log_div a.ne' he.ne'] at cut
    linarith
  have j := exp_le_exp.mpr h
  rw [exp_log (div_pos he a)] at j
  rw [mul_comm]
  exact (le_div_iff₀ a).mp j

-- claim: N19-t3-5@1
/-- Theorem 3.5, (3.11)–(3.12). The slice calculus, the horizontal
Poincaré inequality and the trace bound do not depend on the load.
No estimate for a tail, exponential moment or truncation is an input. -/
theorem globalError (hk : 0 < k) (hd : 0 < d) (hb : 0 < B)
    (hy : 1 ≤ Y) (S : Slices E X H G μ Y k) (trace : ‖S.tr‖ ≤ B)
    (f : G →L[ℝ] ℝ) (u v : E) (member : v ∈ S.M)
    (full : ∀ w, ⟪u,w⟫ = d * f (S.tr w))
    (truncated : ∀ w ∈ S.M, ⟪v,w⟫ = d * f (S.tr w)) :
    ‖u-v‖ ≤ prefactor k B d * exp (-k*Y/4) * ‖f‖ ∧
    ∀ ε > 0, height k B d ε ≤ Y → ‖u-v‖ ≤ ε * ‖f‖ := by
  have h := S.truncation hk hy (d • f) u v member full truncated
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd] at h
  have bound : ‖u-v‖ ≤ prefactor k B d * exp (-k*Y/4) * ‖f‖ := by
    apply h.trans
    let c := √(2 * (2 + 8 / k^2))
    calc
      _ = c * d * ‖S.tr‖ * exp (-k*Y/4) * ‖f‖ := by dsimp only [c]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg f)
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        exact (mul_le_mul_of_nonneg_left trace (by unfold c; positivity)).trans
          (le_add_of_nonneg_left zero_le_one)
  exact ⟨bound, fun _ hε cut => bound.trans
    (mul_le_mul_of_nonneg_right (chosen hk hd hb hε cut) (norm_nonneg f))⟩

#print axioms globalError
end NonLocalLib.Application.N19.Extension
