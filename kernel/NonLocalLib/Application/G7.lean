module

public import NonLocalLib.Kernel.GraphDirichlet

/-!
# G7 · Game-theoretic p-Laplacian on a finite graph

Calder, arXiv:1711.10144v4, (13)–(16), (19), Theorems 3 and 4,
PDF pp. 6–7, 10–11. Vertices include the labels. A label function may be
extended arbitrarily off O. The values of the extension are never imposed
on an interior vertex. The argument allows directed edges.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G7
open NonLocalLib.Kernel.GraphGame

variable {V : Type*} [Fintype V] [Nonempty V]
    (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) (hd : ∀ x, 0 < ∑ y, w x y)
    {p c : ℝ} (hp : 2 ≤ p) (hc : 0 ≤ c)

def game : Rule V where
  w := w
  a x := (∑ y, w x y)⁻¹
  b _ := c * (p - 2)
  nonneg := hw
  pos x := inv_pos.mpr (hd x)
  coefficient _ := mul_nonneg hc (sub_nonneg.mpr hp)

variable {O : Set V} (paths : ∀ x, ∃ y ∈ O,
    Relation.ReflTransGen (fun i j => 0 < w i j) x y)

include paths in
-- claim: G7-t3@1
/-- Theorem 3. With positive degrees, nonnegative weights and
nonnegative normalization c, every outward path to the labels allows
the graph maximum of u − v to be attained at a label. The inequality
is required only off the labels. Order on the labels therefore suffices. -/
theorem maximum (u v : V → ℝ)
    (h : ∀ x ∉ O, (game w hw hd hp hc).op v x ≤ (game w hw hd hp hc).op u x) :
    (∃ y ∈ O, ∀ x, u x - v x ≤ u y - v y) ∧
      ((∀ x ∈ O, u x ≤ v x) → ∀ x, u x ≤ v x) :=
  ⟨(game w hw hd hp hc).comparison paths h, (game w hw hd hp hc).compare paths h⟩

#print axioms maximum

include paths in
-- claim: G7-t4@1
/-- Theorem 4. Construct a solution of (19) between the attained
smallest and largest labels, and prove uniqueness among all solutions.
The proof uses an order-preserving relaxation and a lattice fixed point.
It does not assert convergence of a numerical iteration. -/
theorem labeling (g : V → ℝ) :
    ∃ u, (game w hw hd hp hc).Solves O g u ∧
      (∀ v, (game w hw hd hp hc).Solves O g v → v = u) ∧
      ∃ i ∈ O, ∃ j ∈ O, ∀ x, g i ≤ u x ∧ u x ≤ g j := by
  classical
  obtain ⟨y, hy, _⟩ := paths (Classical.arbitrary V)
  let _ : Nonempty O := ⟨⟨y, hy⟩⟩
  let f := fun z : O => g z.val
  let r := game w hw hd hp hc
  have h : lo f ≤ hi f := (lo_le f ⟨y, hy⟩).trans (le_hi f _)
  have hg : ∀ x ∈ O, g x ∈ Set.Icc (lo f) (hi f) :=
    fun x hx => ⟨lo_le f ⟨x,hx⟩, le_hi f ⟨x,hx⟩⟩
  obtain ⟨u, hu, hr⟩ := r.exists_in_range h hg
  obtain ⟨i, hl⟩ := min_hit f
  obtain ⟨j, hh⟩ := max_hit f
  refine ⟨u, hu, fun v hv => r.unique paths hv hu, i, i.property, j, j.property, ?_⟩
  intro x
  have hx := hr x
  rw [hl, hh] at hx
  exact hx

#print axioms labeling

end NonLocalLib.Application.G7
