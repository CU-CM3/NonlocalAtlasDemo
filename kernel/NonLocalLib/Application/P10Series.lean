module

public import NonLocalLib.Application.P10

/-!
# P10 · Series for the two classical evolution formulas

Splitting the block exponential into even and odd terms identifies both
position blocks, including the operator applied to the time-dependent load.
-/

@[expose] public section

open NonLocalLib.Kernel NonLocalLib.Kernel.LinearEvolution NonLocalLib.Kernel.SecondOrder
open Set MeasureTheory
open scoped ENNReal

noncomputable section

namespace NonLocalLib.Application.P10.Series

section Blocks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem even_block (A : E →L[ℝ] E) (x y : E) (n : ℕ) :
    (block A ^ (2 * n)) (x, y) = ((A ^ n) x, (A ^ n) y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, pow_succ', pow_succ']
    change block A (block A ((block A ^ (2 * n)) (x, y))) = _
    rw [ih, pow_succ']
    rfl

theorem odd_position (A : E →L[ℝ] E) (x y : E) (n : ℕ) :
    ((block A ^ (2 * n + 1)) (x, y)).1 = (A ^ n) y := by
  rw [pow_succ']
  change ((block A ^ (2 * n)) (x, y)).2 = _
  rw [even_block]

variable [CompleteSpace E]

theorem exponential (A : E →L[ℝ] E) (t : ℝ) :
    HasSum (fun n : ℕ => (t ^ n / (n.factorial : ℝ)) • A ^ n) (prop A t) := by
  have h := NormedSpace.expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℝ) (t • A)
    ((NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _)
  simpa only [prop, smul_pow, smul_smul, div_eq_inv_mul] using h

def coeff (A : E →L[ℝ] E) (t : ℝ) (z : E × E) (n : ℕ) : E :=
  (t ^ n / (n.factorial : ℝ)) • ((block A ^ n) z).1

theorem block_series (A : E →L[ℝ] E) (t : ℝ) (z : E × E) :
    HasSum (coeff A t z) (prop (block A) t z).1 := by
  let F := (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.apply ℝ (E × E) z)
  exact (exponential (block A) t).mapL F

theorem cosine_series (A : E →L[ℝ] E) (t : ℝ) (x : E) :
    HasSum (fun n : ℕ => (t ^ (2*n) / ((2*n).factorial : ℝ)) • (A ^ n) x)
      (cosine A t x) := by
  let f := coeff A t (x, 0)
  have h : HasSum f (cosine A t x) := block_series A t (x, 0)
  have he : Summable (fun n : ℕ => f (2 * n)) :=
    h.summable.comp_injective (show Function.Injective (fun n : ℕ => 2 * n) by
      intro i j hij; dsimp at hij; omega)
  have ho : HasSum (fun n : ℕ => f (2 * n + 1)) 0 := by
    simp [f, coeff, odd_position]
  have eq := (he.hasSum.even_add_odd (f := f) ho).unique h
  rw [add_zero] at eq
  rw [← eq]
  simpa only [f, coeff, even_block] using he.hasSum

theorem sine_series (A : E →L[ℝ] E) (t : ℝ) (y : E) :
    HasSum (fun n : ℕ => (t ^ (2*n+1) / ((2*n+1).factorial : ℝ)) • (A ^ n) y)
      (sine A t y) := by
  let f := coeff A t (0, y)
  have h : HasSum f (sine A t y) := block_series A t (0, y)
  have he : HasSum (fun n : ℕ => f (2 * n)) 0 := by
    simp [f, coeff, even_block]
  have ho : Summable (fun n : ℕ => f (2 * n + 1)) :=
    h.summable.comp_injective (show Function.Injective (fun n : ℕ => 2 * n + 1) by
      intro i j hij; dsimp at hij; omega)
  have eq := (he.even_add_odd (f := f) ho.hasSum).unique h
  rw [zero_add] at eq
  rw [← eq]
  simpa only [f, coeff, odd_position] using ho.hasSum

end Blocks

variable {ι : Type*} {d k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set (V d)}
    {A : ι → Field k p Ω →L[ℝ] Field k p Ω} {x y : ι → Field k p Ω}
    {b : ι → ℝ → Field k p Ω} {T L B M : ℝ}

-- claim: P10-t2-1@1
/-- Theorem 2.1, pp. 1428–1429. Uniform bounds for a family of vector-Lp
generators, initial data and continuous forces give the exponential series,
a unique classical solution with formula (2.4), and a uniform bound for
the sum of state and derivative norms on the closed interval. -/
theorem firstOrderSeries (ha : ∀ i, ‖A i‖ ≤ L) (hx : ∀ i, ‖x i‖ ≤ M)
    (hb : ∀ i, ContinuousOn (b i) (Icc 0 T))
    (hf : ∀ i, ∀ t ∈ Icc 0 T, ‖b i t‖ ≤ B) :
    ∃ C : ℝ, ∀ i,
      (∀ r : ℝ, HasSum (fun n : ℕ => (r ^ n / (n.factorial : ℝ)) • A i ^ n)
        (prop (A i) r)) ∧
      ∃ u : ℝ → Field k p Ω,
      Solves (A i) (b i) (x i) T u ∧
      (∀ w, Solves (A i) (b i) (x i) T w → EqOn w u (Icc 0 T)) ∧
      ContinuousOn u (Icc 0 T) ∧
      ContinuousOn (fun t => A i (u t) + b i t) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, u t = prop (A i) t (x i) +
          (∫ s in (0 : ℝ)..t, prop (A i) (t-s) (b i s)) ∧
        ‖u t‖ + ‖A i (u t) + b i t‖ ≤ C := by
  obtain ⟨C, hC⟩ := firstOrder ha hx hb hf
  refine ⟨C, fun i => ⟨exponential (A i), ?_⟩⟩
  obtain ⟨u, hu, unique, hc, hbound⟩ := hC i
  exact ⟨u, hu, unique, fun t ht => (hu.2 t ht).continuousWithinAt, hc, hbound⟩

#print axioms firstOrderSeries

-- claim: P10-t2-2@1
/-- Theorem 2.2, p. 1429. The block generators are uniformly bounded.
The displacement and velocity solve (2.2) uniquely and continuously
through the second derivative. Both series below (2.5) converge to
the blocks in that formula on every input. The norm bound is uniform. -/
theorem secondOrderSeries (ha : ∀ i, ‖A i‖ ≤ L) (hx : ∀ i, ‖x i‖ ≤ M) (hy : ∀ i, ‖y i‖ ≤ M)
    (hb : ∀ i, ContinuousOn (b i) (Icc 0 T))
    (hf : ∀ i, ∀ t ∈ Icc 0 T, ‖b i t‖ ≤ B) :
    ∃ C : ℝ, ∀ i, ‖block (A i)‖ ≤ max 1 L ∧
      (∀ (r : ℝ) (z : Field k p Ω),
        HasSum (fun n : ℕ => (r ^ (2*n) / ((2*n).factorial : ℝ)) • (A i ^ n) z)
          (cosine (A i) r z) ∧
        HasSum (fun n : ℕ => (r ^ (2*n+1) / ((2*n+1).factorial : ℝ)) • (A i ^ n) z)
          (sine (A i) r z)) ∧
      ∃ u v : ℝ → Field k p Ω, System (A i) 0 (b i) (x i) (y i) T u v ∧
      (∀ z w, System (A i) 0 (b i) (x i) (y i) T z w →
        EqOn z u (Icc 0 T) ∧ EqOn w v (Icc 0 T)) ∧
      ContinuousOn u (Icc 0 T) ∧ ContinuousOn v (Icc 0 T) ∧
      ContinuousOn (fun t => A i (u t) + b i t) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T,
        u t = cosine (A i) t (x i) + sine (A i) t (y i) +
          (∫ s in (0 : ℝ)..t, sine (A i) (t-s) (b i s)) ∧
        ‖u t‖ + ‖v t‖ + ‖A i (u t) + b i t‖ ≤ C := by
  obtain ⟨C, hC⟩ := secondOrder ha hx hy hb hf
  refine ⟨C, fun i => ?_⟩
  obtain ⟨hn, u, v, hs, unique, hc, hbound⟩ := hC i
  exact ⟨hn, fun r z => ⟨cosine_series (A i) r z, sine_series (A i) r z⟩,
    u, v, hs, unique, hs.continuous_position, hs.continuous_velocity, hc, hbound⟩

#print axioms secondOrderSeries

end NonLocalLib.Application.P10.Series
