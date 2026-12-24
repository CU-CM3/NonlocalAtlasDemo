module

public import NonLocalLib.Kernel.Convergence
public import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bounded weak limits and nonlinear graphs

A common passage from a priori bounds and convergence against regular
tests to weak-star convergence, and a strong/weak closedness argument.
-/

public section
namespace NonLocalLib.Kernel.WeakClosure
open Filter Topology

variable {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {l : Filter ι}

/-- Convergence against a dense family is sufficient on a bounded subset
of the dual. There is no countability or reflexivity requirement on X. -/
theorem denseTests (a : ι → StrongDual ℝ X) (b : StrongDual ℝ X)
    {C : ℝ} (hc : 0 ≤ C) (bound : ∀ᶠ i in l, ‖a i‖ ≤ C)
    {D : Set X} (dense : Dense D) (test : ∀ x ∈ D, Tendsto (fun i => a i x) l (𝓝 (b x))) :
    Tendsto (fun i => StrongDual.toWeakDual (a i)) l (𝓝 (StrongDual.toWeakDual b)) := by
  apply WeakDual.tendsto_iff_forall_eval_tendsto.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have pos : 0 < 2 * (C + ‖b‖ + 1) := by positivity
  obtain ⟨y, hy, mem⟩ := Metric.dense_iff.mp dense x _ (div_pos hε pos)
  have small := (lt_div_iff₀ pos).mp (Metric.mem_ball.mp hy)
  rw [dist_comm, dist_eq_norm] at small
  filter_upwards [bound, Metric.tendsto_nhds.mp (test y mem) (ε / 2) (half_pos hε)] with i hi near
  change dist (a i x) (b x) < ε
  have left : dist (a i x) (a i y) ≤ C * ‖x - y‖ := by
    rw [dist_eq_norm, ← map_sub]
    exact ((a i).le_opNorm _).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  have right : dist (b y) (b x) ≤ ‖b‖ * ‖x - y‖ := by
    rw [dist_comm, dist_eq_norm, ← map_sub]
    exact b.le_opNorm _
  linarith only [small, norm_nonneg (x - y), near, left, right,
    dist_triangle (a i x) (a i y) (b x), dist_triangle (a i y) (b y) (b x)]

/-- The graph is monotone and cannot be extended by any further
monotonically related point. This formulation works directly in X × X*. -/
structure MaximalGraph (G : X → StrongDual ℝ X → Prop) : Prop where
  mono : ∀ x a y b, G x a → G y b → 0 ≤ a (x - y) - b (x - y)
  maximal : ∀ x a, (∀ y b, G y b → 0 ≤ a (x - y) - b (x - y)) → G x a

/-- A strongly convergent argument and a bounded weak-star convergent
selection from a maximal monotone graph have a limit in the graph. -/
theorem graphLimit [l.NeBot] {G : X → StrongDual ℝ X → Prop} (hG : MaximalGraph G)
    (u : ι → X) (a : ι → StrongDual ℝ X) {v : X} {b : StrongDual ℝ X} {C : ℝ}
    (graph : ∀ᶠ i in l, G (u i) (a i)) (bound : ∀ᶠ i in l, ‖a i‖ ≤ C)
    (strong : Tendsto u l (𝓝 v))
    (weak : Tendsto (fun i => StrongDual.toWeakDual (a i)) l (𝓝 (StrongDual.toWeakDual b))) :
    G v b := by
  apply hG.maximal
  intro y p hp
  have fix : Tendsto (fun i => a i (v - y)) l (𝓝 (b (v - y))) :=
    WeakDual.tendsto_iff_forall_eval_tendsto.mp weak _
  have moved := strong.sub (tendsto_const_nhds (x := y))
  have first := tendsto_of_varying_loads a bound fix moved
  have second := (p.continuous.tendsto _).comp moved
  apply ge_of_tendsto (first.sub second)
  filter_upwards [graph] with i hi
  exact hG.mono _ _ _ _ hi hp

end NonLocalLib.Kernel.WeakClosure
