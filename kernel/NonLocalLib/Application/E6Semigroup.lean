module

public import NonLocalLib.Kernel.ResolventStability

/-!
# E6 · Initial data approximation and the resolvent limit

In Theorem 8.4 (p. 28), convergence of the bounded-data trajectories is
uniform in time. For Theorem 10.1 (pp. 35–36), resolvent convergence for
bounded data suffices by contractivity. Use the measure of the base space.
-/

public section
namespace NonLocalLib.Application.E6
open NonLocalLib.Kernel.ContractiveExtension NonLocalLib.Kernel.ResolventStability
open MeasureTheory Filter Topology
open scoped NNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

-- claim: E6-t8-4@1
/-- Given the bounded-data flow and continuity of its trajectories, construct
a continuous L¹ path which every bounded-data approximation approaches
uniformly over all nonnegative times. The mild solution identification and
the very weak test identity require additional PDE arguments. -/
theorem pathLimit (T : Flow (bounded μ))
    (h : ∀ u, Continuous (fun t => (T.run t u).val)) (f : Lp ℝ 1 μ) :
    ∃! U : ℝ≥0 → Lp ℝ 1 μ, U 0 = f ∧ Continuous U ∧
      ∀ v : ℕ → bounded μ, Tendsto (fun n => (v n).val) atTop (𝓝 f) →
        TendstoUniformly (fun n t => (T.run t (v n)).val) U atTop := by
  refine ⟨fun t => T.evolve t f, ⟨T.zero f,T.time h f,fun v hv => T.uniform hv⟩,?_⟩
  intro U hU
  obtain ⟨a,ha,ta⟩ := mem_closure_iff_seq_limit.mp (bounded_dense μ f)
  let v : ℕ → bounded μ := fun n => ⟨a n,ha n⟩
  funext t
  exact tendsto_nhds_unique ((hU.2.2 v ta).tendsto_at t)
    ((T.uniform (v := v) ta).tendsto_at t)

#print axioms pathLimit

-- claim: E6-t10-1@1
/-- L¹ resolvents converging on bounded data as the parameters vary
also converge for arbitrary L¹ right hand sides. Contractivity and
the bounded-data limit are inputs. This does not prove resolvent
compactness or the passage to the nonlinear semigroup. -/
theorem allData {R : ℕ → Lp ℝ 1 μ → Lp ℝ 1 μ} {S : Lp ℝ 1 μ → Lp ℝ 1 μ}
    (hr : ∀ n, LipschitzWith 1 (R n)) (hs : LipschitzWith 1 S)
    (h : ∀ g : Lp ℝ 1 μ, MemLp g ⊤ μ → Tendsto (fun n => R n g) atTop (𝓝 (S g)))
    (g : Lp ℝ 1 μ) : Tendsto (fun n => R n g) atTop (𝓝 (S g)) :=
  moving (bounded_dense μ) hr hs h tendsto_const_nhds

#print axioms allData

end NonLocalLib.Application.E6
