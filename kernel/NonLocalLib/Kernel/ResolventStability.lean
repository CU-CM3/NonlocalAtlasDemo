module

public import NonLocalLib.Kernel.ContractiveExtension
import Mathlib.Tactic.Linarith

/-!
# Stability of nonexpansive resolvents

A fixed-data convergence result on a dense class can be used with a varying right
hand side. The evolution equation and the identification of each resolvent are
independent of the argument.
-/

public section
namespace NonLocalLib.Kernel.ResolventStability
open Filter Topology MeasureTheory ContractiveExtension

variable {X : Type*} [MetricSpace X] {D : Set X}

/-- Convergence of a sequence of contractions on a dense class suffices
even when the data and the operator both vary. -/
theorem moving {R : ℕ → X → X} {S : X → X} (hD : Dense D)
    (c : ∀ n, LipschitzWith 1 (R n)) (d : LipschitzWith 1 S)
    (conv : ∀ x ∈ D, Tendsto (fun n => R n x) atTop (𝓝 (S x)))
    {f : ℕ → X} {g : X} (hf : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n => R n (f n)) atTop (𝓝 (S g)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨x,hx,e⟩ := Metric.dense_iff.mp hD g (ε/4) (by positivity)
  have a : dist x g < ε/4 := Metric.mem_ball.mp hx
  have b : dist (S x) (S g) ≤ dist x g := by
    simpa only [NNReal.coe_one, one_mul] using d.dist_le_mul x g
  filter_upwards [Metric.tendsto_nhds.mp hf (ε/4) (by positivity),
    Metric.tendsto_nhds.mp (conv x e) (ε/4) (by positivity)] with n k h
  have l : dist (R n (f n)) (R n x) ≤ dist (f n) x := by
    simpa only [NNReal.coe_one, one_mul] using (c n).dist_le_mul (f n) x
  linarith only [a,b,k,h,l,dist_comm g x,dist_triangle (f n) g x,
    dist_triangle (R n (f n)) (R n x) (S g),dist_triangle (R n x) (S x) (S g)]

/-- Positive-part contractivity in both orders gives the metric estimate
needed by the convergence principle on L¹. -/
theorem directed_lip {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {R : Lp ℝ 1 μ → Lp ℝ 1 μ}
    (h : ∀ u v, directed (R u) (R v) ≤ directed u v) : LipschitzWith 1 R := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, ContractiveExtension.split, ContractiveExtension.split]
  exact add_le_add (h x y) (h y x)

end NonLocalLib.Kernel.ResolventStability
