module

public import NonLocalLib.Application.H7ContinueReference
public import NonLocalLib.Application.H7ContinueSpaceGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Two complete error inequalities from the elliptic input

Jin, Lazarov and Zhou, UCL manuscript (2014), Theorem 3.4,
p. 16. The proof compares (1.1) with an auxiliary L1 grid in
the full Hilbert space, then compares the two grids by duality.
In particular, Theorem 2.1 is not a hypothesis of this proof.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real
open scoped RealInnerProductSpace

variable {H E G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {S : H →L[ℝ] H} {ι : E →ₗᵢ[ℝ] H} {grad : H → G} {A : E →ₗ[ℝ] E}
  {P J : H →ₗ[ℝ] E} {C h α τ T β : ℝ} {n N : ℕ} {x Ax : H}
  {u dw : ℝ → H} {uh du : ℝ → E} {X Z : ℕ → H} {v : ℕ → E} {d : ℕ → ℝ}


omit [InnerProductSpace ℝ H] in
theorem triangle {x y z : H} {a b : ℝ} (h₁ : ‖x-y‖ ≤ a) (h₂ : ‖y-z‖ ≤ b) :
    ‖x-z‖ ≤ a+b := by
  have ht := norm_add_le (x-y) (y-z)
  rw [sub_add_sub_cancel] at ht
  exact ht.trans (add_le_add h₁ h₂)

omit [InnerProductSpace ℝ H] in
theorem combine_coefficients {a b t s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (x : H) :
    a * t * ‖x‖ + b * s * ‖x‖ ≤ (a+b) * (t+s) * ‖x‖ := by
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  linarith only [mul_nonneg ha hs,mul_nonneg hb ht]

variable [FiniteDimensional ℝ E] [CompleteSpace H]

theorem Conforming.grid_to_solution (g : Conforming S ι grad A P J C h)
    (r : Reference α T S u dw) (ha : 0 < α) (ha' : α < 1)
    (s : Scheme α (factor α τ) n A v) (hτ : 0 < τ) (hn : 0 < n) (ht : τ * n ≤ T) :
    (∀ Ax, S Ax = u 0 → v 0 = J Ax →
      ‖u (τ*n)-ι (v n)‖ ≤ K α * Gamma (1-α) * (τ * (τ*n)^(α-1)) * ‖Ax‖ +
        43 * C^2 * h^2 * ‖Ax‖) ∧
    (v 0 = P (u 0) →
      ‖u (τ*n)-ι (v n)‖ ≤ K α * (τ * (τ*n)^(-1:ℝ)) * ‖u 0‖ +
        spaceK α C * (h^2 * (τ*n)^(-α)) * ‖u 0‖) := by
  obtain ⟨X,Z,a⟩ := g.positive.grid ha ha' (factor_pos ha' hτ) (u 0)
  constructor
  · intro Ax hx hv
    exact triangle (r.regular a hx hτ hn ht) (g.smooth_grid a s hx hv hn)
  · intro hv
    exact triangle (r.rough a hτ hn ht) (g.rough_grid a s hv hn hτ)

-- claim: H7-t3-4@1
/-- Theorem 3.4, both initializations. Here S Ax = u 0 means that
the datum belongs to D(A), with continuous Laplacian Ax. The map
J gives precisely the Ritz datum by Conforming.ritz. For rough
data P is the orthogonal projection. The stationary approximation
constant C is independent of the grid. -/
theorem combined (g : Conforming S ι grad A P J C h)
    (r : Reference α T S u dw) (ha : 0 < α) (ha' : α < 1)
    (s : Scheme α (factor α τ) n A v) (hτ : 0 < τ) (hn : 0 < n) (ht : τ * n ≤ T) :
    (∀ Ax, S Ax = u 0 → v 0 = J Ax →
      ‖u (τ*n)-ι (v n)‖ ≤ (K α * Gamma (1-α) + 43 * C^2) *
        (τ * (τ*n)^(α-1) + h^2) * ‖Ax‖) ∧
    (v 0 = P (u 0) →
      ‖u (τ*n)-ι (v n)‖ ≤ (K α + spaceK α C) *
        (τ * (τ*n)^(-1:ℝ) + h^2 * (τ*n)^(-α)) * ‖u 0‖) := by
  obtain ⟨h₁,h₂⟩ := g.grid_to_solution r ha ha' s hτ hn ht
  have hk := K_pos ha ha'
  have hg := Gamma_pos_of_pos (sub_pos.mpr ha')
  constructor
  · intro Ax hx hv
    exact (h₁ Ax hx hv).trans (combine_coefficients (by positivity)
      (by positivity) (by positivity) (by positivity) Ax)
  · intro hv
    exact (h₂ hv).trans (combine_coefficients hk.le (spaceK_nonneg ha ha' C)
      (by positivity) (by positivity) (u 0))

#print axioms combined

end NonLocalLib.Application.H7Continue
