module

public import NonLocalLib.Kernel.RadialSystem

/-!
# Commutation with a possibly partially defined linear operator

An input graph is written in order-one coordinates and an output graph
in order-zero coordinates. A graph need not be closed or have full domain.
Recording both graph memberships avoids applying any continuity argument
to an unbounded operator.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

namespace NonLocalLib.Kernel.RadialDerivative

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : ℝ → ℝ → ℝ}

/-- The graph of a linear transformation on its domain in weighted coordinates. -/
structure Graph (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] where
  pairs : Submodule ℂ (Data E × Data E)
  single : ∀ u v w, (u, v) ∈ pairs → (u, w) ∈ pairs → v = w

def Graph.holds (G : Graph E) (u v : Data E) := (u, v) ∈ G.pairs

def Graph.ofMap (T : Data E →L[ℂ] Data E) : Graph E where
  pairs := T.toLinearMap.graph
  single u v w h₁ h₂ := by
    change v = T u at h₁
    change w = T u at h₂
    exact h₁.trans h₂.symm

variable {R S : Graph E}

/-- Componentwise commutation on the chosen domain, with a common interval
of small radii. Order-one and order-zero coordinates can be different. -/
structure Commuting (K : ℝ → ℝ → ℝ) (R S : Graph E) : Prop where
  family : ∀ᶠ δ in 𝓝[>] 0, ∀ e : E, ‖e‖ = 1 → ∀ u v, R.holds u v →
    S.holds (component (K δ) e u) (component (K δ) e v)
  target : ∀ e : E, ‖e‖ = 1 → ∀ u v, R.holds u v →
    S.holds (localComponent e u) (localComponent e v)

/-- Every bounded measurable Fourier multiplier gives a concrete example. -/
theorem commuting_multiplier (h : Shrinking E K) {m : E → ℂ} {M : ℝ}
    (hm : L2Multiplier.Bound M m) :
    Commuting K (Graph.ofMap (L2Multiplier.op volume M m))
      (Graph.ofMap (L2Multiplier.op volume M m)) := by
  let T : Data E →L[ℂ] Data E := L2Multiplier.op volume M m
  constructor
  · filter_upwards [h] with δ hk
    intro e he u v huv
    change v = T u at huv
    subst v
    exact (L2Multiplier.commute hm (nonlocal_bound hk.1 he) u).symm
  · intro e he u v huv
    change v = T u at huv
    subst v
    exact (L2Multiplier.commute hm (local_bound he) u).symm

/-- Strong convergence of a field and its image, with the graph identity
at each small horizon and at the limit. -/
structure Tracked (S : Graph E) (u v : ℝ → Data E) (x y : Data E) : Prop where
  family : ∀ᶠ δ in 𝓝[>] 0, S.holds (u δ) (v δ)
  target : S.holds x y
  base : Tendsto u (𝓝[>] 0) (𝓝 x)
  image : Tendsto v (𝓝[>] 0) (𝓝 y)

namespace Tracked

variable {u v u' v' : ℝ → Data E} {x y x' y' : Data E}

theorem neg (h : Tracked S u v x y) :
    Tracked S (fun δ => -u δ) (fun δ => -v δ) (-x) (-y) :=
  ⟨h.family.mono fun _ hδ => S.pairs.neg_mem hδ,
    S.pairs.neg_mem h.target, h.base.neg, h.image.neg⟩

theorem add (h : Tracked S u v x y) (h' : Tracked S u' v' x' y') :
    Tracked S (fun δ => u δ + u' δ) (fun δ => v δ + v' δ) (x + x') (y + y') :=
  ⟨(h.family.and h'.family).mono fun _ hδ => S.pairs.add_mem hδ.1 hδ.2,
    S.pairs.add_mem h.target h'.target, h.base.add h'.base, h.image.add h'.image⟩

theorem sub (h : Tracked S u v x y) (h' : Tracked S u' v' x' y') :
    Tracked S (fun δ => u δ - u' δ) (fun δ => v δ - v' δ) (x - x') (y - y') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem sum {f g : ι → ℝ → Data E} {a b : ι → Data E}
    (s : Finset ι) (h : ∀ i, Tracked S (f i) (g i) (a i) (b i)) :
    Tracked S (fun δ => ∑ i ∈ s, f i δ) (fun δ => ∑ i ∈ s, g i δ)
      (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨Eventually.of_forall fun _ => S.pairs.zero_mem, S.pairs.zero_mem,
      tendsto_const_nhds, tendsto_const_nhds⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end Tracked

theorem Commuting.direction (hc : Commuting K R S) (h : Shrinking E K)
    {e : E} (he : ‖e‖ = 1) {u v : Data E} (hu : R.holds u v) :
    Tracked S (fun δ => component (K δ) e u) (fun δ => component (K δ) e v)
      (localComponent e u) (localComponent e v) :=
  ⟨hc.family.mono fun _ hp => hp e he _ _ hu, hc.target e he _ _ hu,
    moving_limit h he tendsto_const_nhds, moving_limit h he tendsto_const_nhds⟩

theorem Commuting.divergence [Fintype ι] (hc : Commuting K R S) (h : Shrinking E K)
    (b : OrthonormalBasis ι ℝ E) {u v : ι → Data E} (hu : ∀ i, R.holds (u i) (v i)) :
    Tracked S (fun δ => div (axes b (K δ)) u) (fun δ => div (axes b (K δ)) v)
      (div (tangent b) u) (div (tangent b) v) :=
  Tracked.sum Finset.univ fun i => hc.direction h (b.orthonormal.1 i) (hu i)

theorem Commuting.rotation (hc : Commuting K R S) (h : Shrinking E K)
    (b : OrthonormalBasis (Fin 3) ℝ E) {u v : Fin 3 → Data E}
    (hu : ∀ i, R.holds (u i) (v i)) (i : Fin 3) :
    Tracked S (fun δ => curl (axes b (K δ)) u i) (fun δ => curl (axes b (K δ)) v i)
      (curl (tangent b) u i) (curl (tangent b) v i) :=
  (hc.direction h (b.orthonormal.1 (i + 1)) (hu (i + 2))).sub
    (hc.direction h (b.orthonormal.1 (i + 2)) (hu (i + 1)))

end NonLocalLib.Kernel.RadialDerivative
