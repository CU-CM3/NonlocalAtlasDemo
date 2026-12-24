module

public import NonLocalLib.Application.S15Stability
import Mathlib.Tactic.Ring

/-!
# S15 · Comparison on the quadrature grid

The quadrature rule comes from §3.1 of the 2019 paper. We build
our own supersolution using its trace.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S15Order
open MeasureTheory NonLocalLib.Kernel NonLocalLib.Kernel.PairedStencil NonLocalLib.Kernel.DiscreteComparison
open NonLocalLib.Application.S15Stability

variable {X I D : Type*} [Fintype I] [Fintype D] [DecidableEq D] [Nonempty D] [DecidableEq X]

-- claim: S15-result-1@2
/-- One mathematical instance behind the abstract. A nonpositive
interior load and exterior data bounded above by M force the same
upper bound on every node. This uses the positive quadrature and
full paired grid, without assuming a discrete maximum principle.
It does not address convergence of the local limit. -/
theorem maximum {G : Grid X I D} {μ : Measure (D → ℝ)} {φ : I → (D → ℝ) → ℝ}
    {R M : ℝ} (h : Data G μ φ R) (u : X → ℝ)
    (hL : ∀ x ∈ G.inside, G.apply u x ≤ 0) (hE : ∀ y ∉ G.inside, u y ≤ M) :
    ∀ y, u y ≤ M := by
  let v (y : X) := M - u y
  have hs (f : I × Bool → ℝ) : Summable f :=
    (hasSum_sum_of_ne_finset_zero (f := f) (s := Finset.univ)
      (fun i hi => (hi (Finset.mem_univ i)).elim)).summable
  have he (y : X) (hy : y ∉ G.inside) : 0 ≤ v y := sub_nonneg.mpr (hE y hy)
  have h0 : (fun _ => 0) ≤ v := by
    refine DiscreteComparison.compare (w := G.row) (next := G.neighbor) (q := fun _ => 0)
      (s := G.inside) (fun _ _ => hs _) (fun _ _ i => h.grid.positive i.1)
      (fun x _ => h.grid.pos x)
      (fun x hx => zero_lt_one.trans_le (h.grid.restricted_bound x hx)) _ _ ?_ he
    intro x hx
    have hr : G.apply v x = -G.apply u x := by
      rw [apply_eq, apply_eq, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      unfold v
      ring
    have hl : 0 ≤ G.apply v x := by rw [hr]; exact neg_nonneg.mpr (hL x hx)
    have hz : restricted G.inside G.row G.neighbor (fun _ => 0) (fun _ => 0) x = 0 := by
      simp [restricted, op, jump, DiscreteComparison.extend]
    rw [hz]
    exact hl.trans (op_le_extend hx (hs _) (fun j => h.grid.positive j.1) (hs _) he)
  exact fun y => sub_nonneg.mp (h0 y)

#print axioms maximum

end NonLocalLib.Application.S15Order
