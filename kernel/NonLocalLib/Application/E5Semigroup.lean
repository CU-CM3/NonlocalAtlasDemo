module

public import NonLocalLib.Kernel.ResolventStability

/-!
# E5 · Completing the contraction semigroup on L¹

Use the bounded-data evolution as input in the approximation argument
on pp. 27–28. Here μ is boundary volume. The last result is the density
step between Proposition 7.1 and the semigroup argument on pp. 28–29.
-/

public section
namespace NonLocalLib.Application.E5
open NonLocalLib.Kernel.ContractiveExtension NonLocalLib.Kernel.ResolventStability
open MeasureTheory Filter Topology
open scoped NNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

-- archived version: E5-t2-5@2
/-- The inequality at every pair of times for trajectories identified
with the continuous extensions of a bounded-data contraction semigroup.
The PDE identification and bounded-data estimate are inputs. -/
theorem laterComparison (T : Flow (bounded μ)) {s t : ℝ≥0} (hst : s ≤ t)
    (u v : Lp ℝ 1 μ) :
    ‖Lp.posPart (T.evolve t u - T.evolve t v)‖ ≤ ‖Lp.posPart (T.evolve s u - T.evolve s v)‖ :=
  T.later hst u v

#print axioms laterComparison

-- claim: E5-t2-6@2
/-- A time-continuous, positive-part contractive semigroup on bounded
integrable data extends uniquely to an order-preserving, strongly
continuous contraction semigroup on L¹. This does not construct the initial
bounded-data flow or establish energy regularity, positivity or smoothing. -/
theorem completion (R : ℝ≥0 → bounded μ → bounded μ)
    (zero : ∀ u, R 0 u = u) (add : ∀ s t u, R (s+t) u = R s (R t u))
    (contract : ∀ t u v, directed (R t u).val (R t v).val ≤ directed u.val v.val)
    (time : ∀ u, Continuous (fun t => (R t u).val)) :
    ∃! S : ℝ≥0 → Lp ℝ 1 μ → Lp ℝ 1 μ,
      (∀ t (u : bounded μ), S t u.val = (R t u).val) ∧
      (∀ t, LipschitzWith 1 (S t)) ∧ (∀ t, Monotone (S t)) ∧
      (∀ u, S 0 u = u) ∧ (∀ s t u, S (s+t) u = S s (S t u)) ∧
      (∀ u, Continuous (fun t => S t u)) := by
  let T : Flow (bounded μ) := ⟨bounded_dense μ, R, zero, add, contract⟩
  refine ⟨T.evolve, ⟨T.agree, T.lipschitz, T.ordered_map, T.zero, T.add, T.time time⟩, ?_⟩
  intro S h
  funext t
  exact T.unique t (h.2.1 t).continuous (h.1 t)

#print axioms completion

-- claim: E5-t7-1@1
/-- Pass from resolvent convergence for each bounded integrable datum
to all L¹ data, even with moving right hand sides. Assumes the bounded
resolvent limit and order contraction. The nonlinear semigroup convergence
theorem and verification of its generator hypotheses remain separate. -/
theorem resolventLimit {R : ℕ → Lp ℝ 1 μ → Lp ℝ 1 μ} {S : Lp ℝ 1 μ → Lp ℝ 1 μ}
    (hr : ∀ n u v, directed (R n u) (R n v) ≤ directed u v)
    (hs : ∀ u v, directed (S u) (S v) ≤ directed u v)
    (h : ∀ g : Lp ℝ 1 μ, MemLp g ⊤ μ → Tendsto (fun n => R n g) atTop (𝓝 (S g)))
    {f : ℕ → Lp ℝ 1 μ} {g : Lp ℝ 1 μ} (hf : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n => R n (f n)) atTop (𝓝 (S g)) :=
  moving (bounded_dense μ) (fun n => directed_lip (hr n)) (directed_lip hs) h hf

#print axioms resolventLimit

end NonLocalLib.Application.E5
