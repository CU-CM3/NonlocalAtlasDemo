module

public import NonLocalLib.Application.S10
public import Mathlib.Analysis.Normed.Group.Lemmas
import Mathlib.Analysis.Normed.Field.Basic

/-!
# S10 · Simultaneous refinement for independently designed stencils

The index sets may change at every level. This model addresses the
question in the publisher's abstract. The symmetric rule and the explicit
remainder bounds below are our hypotheses, not an attribution to a
specific theorem in the journal or in the accepted manuscript.
-/

public section
namespace NonLocalLib.Application.S10Limit

open NonLocalLib.Kernel.SymmetricMoments NonLocalLib.Kernel.Quadrature
open NonLocalLib.Application.S10 Filter Topology

-- claim: S10-result-2@1
/-- Independent model related to the abstract. Construct the unique
positive GMLS optimizer at every level and prove convergence to the
quadratic trace when both scales vanish. Requires the displayed
reconstruction and fourth-order remainder bounds on every offset.
No ratio between mesh and horizon is prescribed. The journal version
has not been matched to the accepted manuscript at theorem level. -/
theorem simultaneous {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
    (W ρ : ∀ n, I n → ℝ) (z : ∀ n, I n → κ → ℝ)
    (h : ∀ n, Design (W n) (ρ n) (z n))
    (M : κ → κ → ℝ) (x : κ → ℝ) (u : (κ → ℝ) → ℝ) (U : ℕ → (κ → ℝ) → ℝ)
    {K B : ℝ} {a δ : ℕ → ℝ} (hK : 0 ≤ K) (ha : Tendsto a atTop (𝓝 0))
    (hd : Tendsto δ atTop (𝓝 0)) (hz : ∀ n i, lengthSq (z n i) ≤ (δ n)^2)
    (hr : ∀ n i, |(U n (x + z n i) + U n (x - z n i) - 2 * U n x) -
      (u (x + z n i) + u (x - z n i) - 2 * u x)| ≤ B * (a n)^2 * lengthSq (z n i))
    (ht : ∀ n i, |(u (x + z n i) + u (x - z n i) - 2 * u x) -
      (quadratic M (x + z n i) + quadratic M (x - z n i) - 2 * quadratic M x)| ≤
        K * lengthSq (z n i)^2) :
    let q := fun n => rule (W n) (ρ n) (z n)
    (∀ n, (∀ i, 0 < q n i) ∧ Feasible (ρ n) (z n) (q n) ∧
      ∀ ω, Feasible (ρ n) (z n) ω →
        (cost (W n) (q n) ≤ cost (W n) ω ∧
          (cost (W n) ω = cost (W n) (q n) → ω = q n))) ∧
      Tendsto (fun n => quasi (effective (ρ n) (q n)) (z n) (U n) x)
        atTop (𝓝 (∑ k, 2 * M k k)) := by
  refine ⟨fun n => positiveOptimizer (h n), ?_⟩
  have lim : Tendsto (fun n =>
      (Fintype.card κ : ℝ) * (B * a n ^ 2 + K * δ n ^ 2)) atTop (𝓝 0) := by
    simpa using (((ha.pow 2).const_mul B).add ((hd.pow 2).const_mul K)).const_mul
      (Fintype.card κ : ℝ)
  rw [tendsto_iff_dist_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => dist_nonneg) fun n => by
      rw [Real.dist_eq]
      exact twoScales (h n) M x u (U n) hK (hz n) (hr n) (ht n)

#print axioms simultaneous

end NonLocalLib.Application.S10Limit
