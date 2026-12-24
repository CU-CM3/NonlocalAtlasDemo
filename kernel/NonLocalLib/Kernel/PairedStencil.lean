module

public import NonLocalLib.Kernel.DirichletSolve
public import NonLocalLib.Kernel.SymmetricMoments
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A quadratic barrier for paired stencils

Both offsets of each pair have the same weight. The coordinates of a
boundary node need only be prescribed when it occurs in an interior row.
Positivity and a lower bound on the trace of the discrete second moment
give an inverse bound without assumptions on the number of offsets.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.PairedStencil

open DiscreteComparison SymmetricMoments

variable {X I D : Type*} [Fintype I] [Fintype D]

structure Grid (X I D : Type*) where
  inside : Finset X
  point : X → D → ℝ
  offset : I → D → ℝ
  neighbor : X → I × Bool → X
  weight : I → ℝ

variable {G : Grid X I D} {R : ℝ}

def Grid.row (g : Grid X I D) (_ : X) (i : I × Bool) := g.weight i.1

def Grid.apply (g : Grid X I D) := op g.row g.neighbor (fun _ => 0)

/-- R is a common upper bound for the squared distance to the origin. -/
structure Grid.Control (g : Grid X I D) (R : ℝ) : Prop where
  positive : ∀ i, 0 ≤ g.weight i
  radius : ∀ x, lengthSq (g.point x) ≤ R
  plus : ∀ x ∈ g.inside, ∀ i, g.point (g.neighbor x (i,true)) = g.point x + g.offset i
  minus : ∀ x ∈ g.inside, ∀ i, g.point (g.neighbor x (i,false)) = g.point x - g.offset i
  trace : 1 ≤ 2 * ∑ i, g.weight i * lengthSq (g.offset i)

def Grid.barrier (g : Grid X I D) (R : ℝ) (x : X) := R + 1 - lengthSq (g.point x)

lemma pair (x z : D → ℝ) :
    lengthSq (x + z) + lengthSq (x - z) - 2 * lengthSq x = 2 * lengthSq z := by
  unfold lengthSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

omit [Fintype D] in
theorem apply_eq (g : Grid X I D) (u : X → ℝ) (x : X) :
    g.apply u x = ∑ i, g.weight i * (2 * u x - u (g.neighbor x (i,true)) -
      u (g.neighbor x (i,false))) := by
  unfold Grid.apply op
  rw [zero_mul, zero_add, tsum_fintype, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fintype.sum_bool, jump, Grid.row]
  ring

theorem Grid.Control.action (h : G.Control R) (x : X) (hx : x ∈ G.inside) :
    G.apply (G.barrier R) x = 2 * ∑ i, G.weight i * lengthSq (G.offset i) := by
  rw [apply_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [Grid.barrier, h.plus x hx i, h.minus x hx i]
  rw [show 2 * (R + 1 - lengthSq (G.point x)) - (R + 1 - lengthSq (G.point x + G.offset i)) -
       (R + 1 - lengthSq (G.point x - G.offset i)) = 2 * lengthSq (G.offset i) by
        linarith [pair (G.point x) (G.offset i)]]
  ring

lemma Grid.Control.pos (h : G.Control R) (x : X) : 0 < G.barrier R x := by
  unfold Grid.barrier
  linarith [h.radius x]

private lemma finiteRow {A : Type*} [Fintype A] (f : A → ℝ) : Summable f :=
  (hasSum_sum_of_ne_finset_zero (f := f) (s := Finset.univ)
    (fun i hi => (hi (Finset.mem_univ i)).elim)).summable

variable [DecidableEq X]

theorem Grid.Control.restricted_bound (h : G.Control R) (x : X) (hx : x ∈ G.inside) :
    1 ≤ restricted G.inside G.row G.neighbor (fun _ => 0) (G.barrier R) x := by
  refine (h.trace.trans_eq (h.action x hx).symm).trans ?_
  apply op_le_extend hx (finiteRow _) (fun j => h.positive j.1) (finiteRow _)
  exact fun y _ => (h.pos y).le

/-- Exterior values are fixed on every node outside the finite set of
unknowns. Existence follows from invertibility of the interior map. -/
theorem Grid.Control.solve (h : G.Control R) (f g : X → ℝ) :
    ∃! u, Solves G.inside G.row G.neighbor (fun _ => 0) f g u :=
  dirichlet (fun _ _ => finiteRow _) (fun _ _ i => h.positive i.1)
    (fun x _ => h.pos x) (fun x hx => zero_lt_one.trans_le (h.restricted_bound x hx))
    f g (fun _ _ => finiteRow _)

/-- Transfer a row residual bound to a nodal error bound. -/
theorem Grid.Control.error (h : G.Control R) (u v : X → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (he : ∀ x ∉ G.inside, u x = v x)
    (hres : ∀ x ∈ G.inside, |G.apply u x - G.apply v x| ≤ B) :
    ∀ x ∈ G.inside, |u x - v x| ≤ (R + 1) * B := by
  apply errorBound (u := fun x => u x - v x) (fun _ _ => finiteRow _)
    (fun _ _ i => h.positive i.1) hB (fun x _ => h.pos x) _ h.restricted_bound
  · intro x hx
    exact sub_eq_zero.mpr (he x hx)
  · intro x hx
    rw [op_sub (finiteRow _) (finiteRow _)]
    exact hres x hx
  · intro x _
    exact sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end NonLocalLib.Kernel.PairedStencil
