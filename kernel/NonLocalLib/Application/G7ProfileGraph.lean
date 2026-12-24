module

public import NonLocalLib.Application.G7ProfileNormalization

/-!
# G7 · Maximum principle and solvability on the labeled graph

Calder, arXiv:1711.10144v4 (2018), Theorems 3 and 4, PDF p. 10,
equations (13)–(17), (19), (27)–(29), pp. 6–7 and 10.
https://arxiv.org/pdf/1711.10144v4

These are deterministic statements for each nonempty finite sample.
Distances can come from any pseudometric, hence also from the flat torus.
The free equations are imposed off the label set. Input labels are defined
only on that set. No probabilistic sampling or limiting assertion is used.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G7.Calder
open NonLocalLib.Kernel.GraphGame
open scoped Classical

variable {V : Type*} [PseudoMetricSpace V] {Φ : ℝ → ℝ} {s h p : ℝ} {O : Set V}

def weight (Φ : ℝ → ℝ) (h : ℝ) (x y : V) : ℝ := Φ (dist x y / h)

def Connected (Φ : ℝ → ℝ) (h : ℝ) (O : Set V) : Prop :=
  ∀ x ∉ O, ∃ y ∈ O, Relation.ReflTransGen (fun i j => 0 < weight Φ h i j) x y

lemma Connected.paths (con : Connected Φ h O) (x : V) :
    ∃ y ∈ O, Relation.ReflTransGen (fun i j => 0 < weight Φ h i j) x y := by
  by_cases hx : x ∈ O
  · exact ⟨x, hx, .refl⟩
  · exact con x hx

lemma Connected.labels [Nonempty V] (con : Connected Φ h O) : Nonempty O := by
  obtain ⟨y,hy,_⟩ := con.paths (Classical.arbitrary V)
  exact ⟨y,hy⟩

lemma Profile.weight_nonneg (H : Profile Φ s) (hh : 0 < h) (x y : V) :
    0 ≤ weight Φ h x y := H.nonnegative _ (div_nonneg dist_nonneg hh.le)

variable [Fintype V]

/-- The self-loop contributes at least one to each degree. -/
lemma Profile.degree_pos (H : Profile Φ s) (hh : 0 < h) (x : V) :
    0 < ∑ y, weight Φ h x y := by
  have self : 0 < weight Φ h x x := by
    simpa [weight] using zero_lt_one.trans_le H.zero
  exact self.trans_le (Finset.single_le_sum (f := weight Φ h x)
    (fun y _ => H.weight_nonneg hh x y) (Finset.mem_univ x))

variable [Nonempty V]

/-- Equations (13)–(17), with the radial moments in dimension d + 1. -/
def laplacian (d : ℕ) (Φ : ℝ → ℝ) (s h p : ℝ) (u : V → ℝ) (x : V) :=
  let inc := fun y => weight Φ h x y * (u y - u x)
  (∑ y, inc y) / (∑ y, weight Φ h x y) +
    normalization d Φ s * (p - 2) * (hi inc + lo inc)

/-- Equation (19). -/
def Solves (d : ℕ) (Φ : ℝ → ℝ) (s h p : ℝ) (g : O → ℝ) (u : V → ℝ) : Prop :=
  (∀ x : O, u x = g x) ∧ ∀ x ∉ O, laplacian d Φ s h p u x = 0

lemma operator_eq (d : ℕ) (H : Profile Φ s) (hh : 0 < h) (hp : 2 ≤ p)
    (u : V → ℝ) (x : V) :
    laplacian d Φ s h p u x = (game (weight Φ h) (H.weight_nonneg hh)
      (H.degree_pos hh) hp (normalization_pos H d).le).op u x := by
  unfold laplacian
  dsimp only
  rw [div_eq_inv_mul]
  rfl

-- claim: G7-t3@1
/-- Theorem 3. The maximum of the difference is the maximum on the labels.
A comparison on the free vertices therefore extends the boundary order. -/
theorem maximumPrinciple (d : ℕ) (H : Profile Φ s) (hh : 0 < h) (hp : 2 ≤ p)
    (con : Connected Φ h O) (u v : V → ℝ)
    (order : ∀ x ∉ O, laplacian d Φ s h p v x ≤ laplacian d Φ s h p u x) :
    letI : Nonempty O := con.labels
    hi (fun x => u x - v x) = hi (fun x : O => u x - v x) ∧
      ((∀ x : O, u x ≤ v x) → ∀ x, u x ≤ v x) := by
  let _ : Nonempty O := con.labels
  obtain ⟨⟨y,hy,he⟩,cmp⟩ := maximum (weight Φ h) (H.weight_nonneg hh)
    (H.degree_pos hh) hp (normalization_pos H d).le con.paths u v (by
      intro x hx
      rw [← operator_eq d H hh hp, ← operator_eq d H hh hp]
      exact order x hx)
  refine ⟨le_antisymm ?_ ?_, fun ord => cmp fun x hx => ord ⟨x,hx⟩⟩
  · obtain ⟨x,hx⟩ := max_hit (fun x => u x - v x)
    exact hx.le.trans ((he x).trans (le_hi (fun z : O => u z - v z) ⟨y,hy⟩))
  · obtain ⟨x,hx⟩ := max_hit (fun z : O => u z - v z)
    exact hx.le.trans (le_hi (fun z => u z - v z) x)

-- claim: G7-t4@1
/-- Theorem 4. There is a unique solution for any prescribed labels and
every solution satisfies the sample-independent bounds (29). Existence
uses monotone relaxation and a lattice fixed point. -/
theorem dirichlet (d : ℕ) (H : Profile Φ s) (hh : 0 < h) (hp : 2 ≤ p)
    (con : Connected Φ h O) (g : O → ℝ) :
    letI : Nonempty O := con.labels
    (∃! u : V → ℝ, Solves d Φ s h p g u) ∧
      ∀ u, Solves d Φ s h p g u → ∀ x, lo g ≤ u x ∧ u x ≤ hi g := by
  let _ : Nonempty O := con.labels
  let G : V → ℝ := fun x => if hx : x ∈ O then g ⟨x,hx⟩ else 0
  have onLabels (x : V) (hx : x ∈ O) : G x = g ⟨x,hx⟩ := dite_eq_left hx
  have bridge (u : V → ℝ) : Solves d Φ s h p g u ↔
      (game (weight Φ h) (H.weight_nonneg hh) (H.degree_pos hh)
        hp (normalization_pos H d).le).Solves O G u := by
    unfold Solves Rule.Solves
    simp_rw [operator_eq d H hh hp]
    refine and_congr_left' ⟨fun hu x hx => ?_, fun hu x => ?_⟩
    · exact (hu ⟨x,hx⟩).trans (onLabels x hx).symm
    · exact (hu x x.property).trans (onLabels x x.property)
  obtain ⟨u,hu,unique,i,hi',j,hj,bound⟩ := labeling (weight Φ h)
    (H.weight_nonneg hh) (H.degree_pos hh) hp (normalization_pos H d).le con.paths G
  refine ⟨⟨u,(bridge u).mpr hu,fun v hv => unique v ((bridge v).mp hv)⟩,?_⟩
  intro v hv x
  rw [unique v ((bridge v).mp hv)]
  have b := bound x
  rw [onLabels i hi',onLabels j hj] at b
  exact ⟨(lo_le g _).trans b.1,b.2.trans (le_hi g _)⟩

#print axioms maximumPrinciple
#print axioms dirichlet

end NonLocalLib.Application.G7.Calder
